#!/usr/bin/env python3
"""
Telegram-бот: поиск музыки на YouTube (mp3), видео с YouTube, Shorts и TikTok (до 720p),
обработка присланных видео, аудио и фото, вопросы к ИИ.
Запуск: python main.py  (Python 3.10+). Библиотеки ставятся сами.
"""
import importlib.util
import os
import subprocess
import sys

# ───────────── автоустановка библиотек ─────────────
PACKAGES = {  # модуль: пакет pip
    "aiogram": "aiogram>=3.10",
    "aiohttp_socks": "aiohttp-socks",
    "yt_dlp": "yt-dlp[default]",
    "static_ffmpeg": "static-ffmpeg",
    "deno": "deno",  # нужен yt-dlp для YouTube
    "PIL": "pillow",  # редактирование фото
    "flyerapi": "flyerapi",  # обязательная подписка
}


def pip_install(*packages: str) -> None:
    subprocess.check_call([sys.executable, "-m", "pip", "install", "-U", *packages])


missing = [pkg for mod, pkg in PACKAGES.items() if importlib.util.find_spec(mod) is None]
if missing:
    print("Устанавливаю:", ", ".join(missing))
    pip_install(*missing)
    importlib.invalidate_caches()
try:  # YouTube и TikTok часто меняются, поэтому yt-dlp обновляем при старте
    pip_install("yt-dlp[default]", "-q")
except subprocess.CalledProcessError:
    print("Не удалось обновить yt-dlp, работаю с текущей версией")

# ───────────── импорты ─────────────
import asyncio
import base64
import hashlib
import html
import io
import json
import logging
import math
import re
import tempfile
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import quote, unquote, urljoin, urlparse

import aiohttp
import static_ffmpeg
import yt_dlp
from aiogram import Bot, Dispatcher, F
from aiogram.client.session.aiohttp import AiohttpSession
from aiogram.filters import CommandStart
from aiohttp_socks import ProxyConnector
from aiogram.types import (BufferedInputFile, CallbackQuery, ForceReply, FSInputFile,
                           InlineKeyboardButton, InlineKeyboardMarkup, InputMediaAudio, Message)
from deno import find_deno_bin
from flyerapi import Flyer
from PIL import Image, ImageEnhance, ImageFilter, ImageOps

# ───────────── настройки ─────────────
# Секреты берутся из переменных окружения хостинга или из файла .env рядом с main.py
_env = Path(__file__).with_name(".env")
if _env.exists():
    for _line in _env.read_text(encoding="utf-8").splitlines():
        _key, _sep, _value = _line.partition("=")
        if _sep and not _key.strip().startswith("#"):
            os.environ.setdefault(_key.strip(), _value.strip().strip('"\''))
BOT_TOKEN = os.getenv("BOT_TOKEN", "")
if not BOT_TOKEN:
    sys.exit("Не задан BOT_TOKEN: впиши его в переменные окружения или в файл .env")
YT_PROXY = os.getenv("YT_PROXY", "")  # прокси только для YouTube/TikTok
COOKIES_B64 = os.getenv("YT_COOKIES_B64", "")  # файл cookies.txt в base64
PROXY = os.getenv("PROXY", "")  # например socks5://user:pass@host:1080
GEMINI_KEY = os.getenv("GEMINI_API_KEY", "")  # ИИ: текст и фото
GEMINI_URL = ("https://generativelanguage.googleapis.com/v1beta/"
              "models/gemini-4-hydrogen:generateContent")
SITE = "https://web.ligaudio.ru"  # поиск по команде «найти вк»
ZVUK = "https://zvu4it.org"  # основной поиск по команде «найти»
# обложка для песен с ligaudio, если в iTunes ничего не нашлось
DEFAULT_COVER = Path(__file__).with_name("cover_default.jpg")
BROWSER = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) Chrome/140.0 Safari/537.36"
# ключ Flyer; если оставить пустым, обязательная подписка выключится
FLYER_KEY = os.getenv("FLYER_KEY", "")
# ваш Telegram ID: напишите боту «никитабот айди» и впишите число вместо "0"
ADMIN_ID = int(os.getenv("ADMIN_ID") or "0")
AI_PROMPT = ("ты - никита, тебе 21, ты фанат Снежаны, пишешь с ошибками, "
             "но даёшь верную информацию по запросу.")

MAX_SIZE = 49 * 1024 * 1024  # лимит отправки файлов ботом — 50 МБ
MAX_INPUT = 20 * 1024 * 1024  # боты могут скачивать из Telegram только до 20 МБ
URL_RE = re.compile(r"https?://\S+")
VIDEO_DOMAINS = ("youtube.com", "youtu.be", "tiktok.com")
# в группах бот реагирует только на сообщения, начинающиеся с «никитабот»
PREFIX_RE = re.compile(r"^никита\s*бот(?!\w)[\s,.:;!?—-]*", re.IGNORECASE)

logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")
log = logging.getLogger("bot")

dp = Dispatcher()
downloads = asyncio.Semaphore(3)  # не больше 3 загрузок одновременно
AI_RE = re.compile(r"^ии(?!\w)[\s,.:;!?—-]*", re.IGNORECASE)
VK_RE = re.compile(r"^(?:вк|vk)(?!\w)[\s,.:;!?—-]*", re.IGNORECASE)
searches: dict[str, dict] = {}  # результаты поиска: владелец и список треков
busy: set[str] = set()  # поиски, в которых сейчас загружается трек
menu_owners: dict[tuple[int, int], int] = {}  # кто вызвал меню: (чат, сообщение) -> ID
FIND_RE = re.compile(r"^найти(?!\w)[\s,.:;!?—-]*", re.IGNORECASE)  # поиск музыки
flyer: Flyer | None = None  # создаётся в main()
PROMPT_RE = re.compile(r"^промп?т(?!\w)[\s:]*(.*)$", re.IGNORECASE | re.DOTALL)
PROMPT_FILE = Path(__file__).with_name("prompt.txt")  # сюда сохраняется новый промт
ai_prompt = PROMPT_FILE.read_text(encoding="utf-8") if PROMPT_FILE.exists() else AI_PROMPT
EXC_RE = re.compile(r"^(убрать\s+)?исключени[яе](?!\w)[\s:]*(.*)$", re.IGNORECASE | re.DOTALL)
EXC_FILE = Path(__file__).with_name("exceptions.json")  # ID без обязательной подписки
exceptions: set[int] = set(json.loads(EXC_FILE.read_text())) if EXC_FILE.exists() else set()
waiting_speed: dict[tuple[int, int], tuple[Message, int]] = {}  # ждём свою скорость


def video_url(text: str) -> str | None:
    for url in URL_RE.findall(text):
        host = (urlparse(url).hostname or "").lower()
        if any(host == d or host.endswith("." + d) for d in VIDEO_DOMAINS):
            return url
    return None


def ydl_options(**extra) -> dict:
    options = {
        "noplaylist": True,
        "quiet": True,
        "js_runtimes": {"deno": {"path": find_deno_bin()}},
        **extra,
    }
    if YT_PROXY or PROXY:  # отдельный прокси только для скачивания видео
        options["proxy"] = YT_PROXY or PROXY
    if COOKIES_B64:  # куки YouTube в base64: хостинг не показывает их в репозитории
        cookies = Path(tempfile.gettempdir()) / "yt_cookies.txt"
        cookies.write_bytes(base64.b64decode(COOKIES_B64))  # yt-dlp дописывает файл, копия свежая
        options["cookiefile"] = str(cookies)
    return options


# ───────────── музыка ─────────────
def search_tracks(query: str) -> list[dict]:
    with yt_dlp.YoutubeDL(ydl_options(extract_flat=True)) as ydl:
        info = ydl.extract_info(f"ytsearch10:{query}", download=False)
    # отсекаем трансляции и длинные сборники
    return [e for e in info["entries"] if 0 < (e.get("duration") or 0) <= 900][:8]


def download_mp3(url: str, folder: str) -> tuple[Path, dict]:
    options = ydl_options(
        outtmpl=str(Path(folder) / "%(id)s.%(ext)s"),
        format="ba/b",
        postprocessors=[{"key": "FFmpegExtractAudio",
                         "preferredcodec": "mp3", "preferredquality": "192"}],
    )
    with yt_dlp.YoutubeDL(options) as ydl:
        info = ydl.extract_info(url, download=False)
        if info.get("is_live") or (info.get("duration") or 0) > 3600:
            raise ValueError("Трансляции и видео длиннее часа не скачиваю.")
        info = ydl.extract_info(url, download=True)
    return Path(folder) / f"{info['id']}.mp3", info


def single_video_url(text: str) -> str | None:
    """Ссылка на один ролик. Каналы и плейлисты сами не качаются."""
    url = video_url(text)
    if not url:
        return None
    parts = urlparse(url)
    host, path = (parts.hostname or "").lower(), parts.path
    if host == "youtu.be":
        ok = len(path) > 1
    elif host.endswith("youtube.com"):
        ok = path.startswith(("/shorts/", "/live/")) or (path == "/watch" and "v=" in parts.query)
    elif host in ("vm.tiktok.com", "vt.tiktok.com"):
        ok = len(path) > 1
    else:
        ok = "/video/" in path or path.startswith("/t/")
    return url if ok else None


# ───────────── обложки и отправка ─────────────
async def fetch_image(url: str, proxy: str = "") -> bytes | None:
    try:
        async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=20),
                                         headers={"User-Agent": BROWSER},
                                         connector=ProxyConnector.from_url(proxy) if proxy else None) as session:
            async with session.get(url) as response:
                response.raise_for_status()
                return await response.read()
    except Exception as e:
        log.warning("Обложка не скачалась: %s", type(e).__name__)
        return None


async def itunes_cover(query: str) -> bytes | None:
    """Ищет обложку в открытом каталоге iTunes."""
    try:
        async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=20)) as session:
            async with session.get("https://itunes.apple.com/search",
                                   params={"term": query, "media": "music", "limit": "1"}) as response:
                data = await response.json(content_type=None)
        url = data["results"][0]["artworkUrl100"].replace("100x100", "600x600")
    except Exception:
        return None
    return await fetch_image(url)


def embedded_cover(source: Path) -> bytes | None:
    """Достаёт обложку, уже вшитую в аудиофайл."""
    target = source.with_name("embedded.png")
    subprocess.run(["ffmpeg", "-y", "-loglevel", "quiet", "-i", str(source),
                    "-an", "-map", "0:v:0", "-frames:v", "1", str(target)], timeout=60)
    return target.read_bytes() if target.exists() else None


def square_jpeg(data: bytes, side: int, target: Path) -> Path | None:
    try:
        img = Image.open(io.BytesIO(data)).convert("RGB")
        ImageOps.fit(img, (side, side)).save(target, "JPEG", quality=85)
        return target
    except Exception:
        return None


def strip_cover(path: Path) -> Path:
    """Убирает картинку, которая уже была внутри mp3."""
    result = path.with_name("clean.mp3")
    done = subprocess.run(["ffmpeg", "-y", "-loglevel", "error", "-i", str(path),
                           "-map", "0:a", "-c", "copy", str(result)], timeout=300)
    return result if done.returncode == 0 else path


def embed_cover(path: Path, cover: Path, title: str, artist: str) -> Path:
    """Вшивает обложку внутрь mp3, чтобы она осталась и после скачивания."""
    result = path.with_name("covered.mp3")
    done = subprocess.run(
        ["ffmpeg", "-y", "-loglevel", "error", "-i", str(path), "-i", str(cover),
         "-map", "0:a", "-map", "1:v", "-c", "copy", "-id3v2_version", "3",
         "-metadata", f"title={title}", "-metadata", f"artist={artist}",
         "-metadata:s:v", "comment=Cover (front)", str(result)], timeout=300)
    return result if done.returncode == 0 else path


async def build_song(path: Path, title: str, artist: str, duration: int = 0,
                     cover_url: str | None = None, itunes_first: bool = False) -> dict:
    """Готовит файл песни: обложка, теги, имя. Возвращает всё нужное для отправки."""
    query = f"{artist} {title}".strip()
    if itunes_first:  # ligaudio: только iTunes или своя картинка
        image = await itunes_cover(query)
        if not image and DEFAULT_COVER.exists():
            image = DEFAULT_COVER.read_bytes()
    else:  # YouTube
        image = await fetch_image(cover_url, PROXY) if cover_url else None
        if not image:
            image = await asyncio.to_thread(embedded_cover, path)
        if not image:
            image = await itunes_cover(query)

    thumb = None
    if image:
        cover = square_jpeg(image, 600, path.with_name("cover.jpg"))
        thumb = square_jpeg(image, 320, path.with_name("thumb.jpg"))  # превью в Telegram
        if cover:
            path = await asyncio.to_thread(embed_cover, path, cover, title, artist)

    name = re.sub(r'[\\/:*?"<>|]', "", f"{artist} - {title}" if artist else title)[:100] or "track"
    path = path.rename(path.with_name(f"{name}.mp3"))
    if path.stat().st_size > MAX_SIZE:
        raise ValueError("Файл больше 50 МБ.")
    return {"path": path, "thumb": thumb, "title": title, "artist": artist, "duration": duration}


async def send_song(message: Message, path: Path, title: str, artist: str, duration: int = 0,
                    cover_url: str | None = None, itunes_first: bool = False):
    song = await build_song(path, title, artist, duration, cover_url, itunes_first)
    await message.answer_audio(
        FSInputFile(song["path"]),
        title=title,
        performer=artist or None,
        duration=duration or None,
        thumbnail=FSInputFile(song["thumb"]) if song["thumb"] else None,
        request_timeout=300,
    )


async def fetch_track(track: dict, folder: str) -> dict:
    """Скачивает трек из результатов поиска и готовит к отправке."""
    if track.get("id"):  # YouTube
        path, info = await asyncio.to_thread(
            download_mp3, f"https://www.youtube.com/watch?v={track['id']}", folder)
        return await build_song(path,
                                title=info.get("track") or info.get("title") or "Трек",
                                artist=info.get("artist") or info.get("uploader") or "",
                                duration=int(info.get("duration") or 0),
                                cover_url=info.get("thumbnail"))
    path = Path(folder) / "track.mp3"  # сайт
    await download_file(track["url"], path, track.get("referer", SITE))
    path = await asyncio.to_thread(strip_cover, path)
    return await build_song(path, track["title"], track["artist"], itunes_first=True)


def youtube_reason(error: Exception) -> str:
    text = str(error)
    if "confirm you" in text and "bot" in text:
        return ("❌ YouTube не отдаёт файл серверу бота (блокирует хостинг). "
                "Админу: нужен YT_PROXY или YT_COOKIES_B64.")
    if "Private video" in text or "unavailable" in text.lower():
        return "❌ Видео недоступно: закрыто, удалено или ограничено по региону."
    return ""


# ───────────── видео ─────────────
def download_video(url: str, folder: str, quality: int) -> tuple[Path, dict] | None:
    """Качает в выбранном качестве, а если файл больше лимита — в меньшем."""
    for res in [r for r in (720, 480, 360) if r <= quality]:
        target = Path(folder) / str(res)
        options = ydl_options(
            outtmpl=str(target / "%(id)s.%(ext)s"),
            format="bv*+ba/b",
            format_sort=[f"res:{res}", "vcodec:h264", "acodec:aac"],
            merge_output_format="mp4",
        )
        with yt_dlp.YoutubeDL(options) as ydl:
            info = ydl.extract_info(url, download=False)
            if info.get("is_live") or (info.get("duration") or 0) > 3600:
                raise ValueError("Трансляции и видео длиннее часа не скачиваю.")
            info = ydl.extract_info(url, download=True)
        files = [f for f in target.glob("*") if f.suffix != ".part"]
        if files and files[0].stat().st_size <= MAX_SIZE:
            return files[0], info
    return None


# ───────────── обработка файлов ─────────────
def atempo(speed: float) -> str:
    """Фильтр ffmpeg: меняет скорость без изменения тональности."""
    parts = []
    while speed < 0.5:
        parts.append("atempo=0.5")
        speed /= 0.5
    parts.append(f"atempo={speed:.4f}")
    return ",".join(parts)


H264 = ["-c:v", "libx264", "-preset", "veryfast", "-pix_fmt", "yuv420p", "-movflags", "+faststart"]
MP3 = ["-vn", "-c:a", "libmp3lame", "-q:a", "2"]
ACTIONS = {  # действие: (расширение, параметры ffmpeg)
    "gif": ("mp4", ["-t", "60", "-an", "-vf", "scale='trunc(min(480,iw)/2)*2':-2", *H264]),
    "circle": ("mp4", ["-t", "60", "-vf", "crop='min(iw,ih)':'min(iw,ih)',scale=384:384,setsar=1",
                       *H264, "-c:a", "aac", "-b:a", "96k"]),
    "mp3": ("mp3", MP3),
    "voice": ("ogg", ["-vn", "-c:a", "libopus", "-b:a", "48k", "-ac", "1"]),
    "reverse": ("mp3", ["-af", "areverse", *MP3]),
}


def convert(source: Path, action: str, speed: float = 1.0) -> Path:
    ext, args = ("mp3", ["-af", atempo(speed), *MP3]) if action == "speed" else ACTIONS[action]
    result = source.with_name(f"result.{ext}")
    subprocess.run(["ffmpeg", "-y", "-loglevel", "error", "-i", str(source), *args, str(result)],
                   check=True, timeout=600)
    return result


# ───────────── фото ─────────────
def load_image(data: bytes, max_side: int) -> Image.Image:
    img = ImageOps.exif_transpose(Image.open(io.BytesIO(data))).convert("RGBA")
    img.thumbnail((max_side, max_side))
    return img


def to_rgb(img: Image.Image) -> Image.Image:
    """Прозрачные места заливает белым (в JPEG прозрачности нет)."""
    white = Image.new("RGBA", img.size, "white")
    return Image.alpha_composite(white, img).convert("RGB")


def pixelate(img: Image.Image) -> Image.Image:
    small = img.resize((max(1, img.width * 64 // max(img.size)),
                        max(1, img.height * 64 // max(img.size))))
    return small.resize(img.size, Image.Resampling.NEAREST)


def warp(img: Image.Image, source_of, grid: int = 48) -> Image.Image:
    """Деформация по сетке. source_of(x, y) -> откуда брать пиксель; координаты от 0 до 1."""
    w, h = img.size
    mesh = []
    for gy in range(grid):
        for gx in range(grid):
            left, right = w * gx // grid, w * (gx + 1) // grid
            top, bottom = h * gy // grid, h * (gy + 1) // grid
            quad = []
            for px, py in ((left, top), (left, bottom), (right, bottom), (right, top)):
                x, y = source_of(px / w, py / h)
                quad += [min(max(x, 0), 1) * w, min(max(y, 0), 1) * h]
            mesh.append(((left, top, right, bottom), quad))
    return img.transform(img.size, Image.Transform.MESH, mesh, Image.Resampling.BILINEAR)


def radial(img: Image.Image, change) -> Image.Image:
    """change(r, угол) -> (r, угол) внутри круга в центре картинки (r от 0 до 1)."""
    w, h = img.size
    radius = min(w, h) / 2

    def source_of(x, y):
        dx, dy = (x - 0.5) * w / radius, (y - 0.5) * h / radius
        r = math.hypot(dx, dy)
        if r >= 1 or r == 0:
            return x, y
        r, angle = change(r, math.atan2(dy, dx))
        return 0.5 + r * math.cos(angle) * radius / w, 0.5 + r * math.sin(angle) * radius / h

    return warp(img, source_of)


def crush(img: Image.Image) -> Image.Image:
    """Сжать и растянуть обратно: картинка становится мыльной."""
    small = img.resize((max(1, img.width // 8), max(1, img.height // 8)))
    return small.resize(img.size, Image.Resampling.BICUBIC)


def shakal(img: Image.Image) -> Image.Image:
    """Многократное сильное сжатие JPEG."""
    result = img
    for _ in range(3):
        buffer = io.BytesIO()
        result.resize((max(1, img.width // 2), max(1, img.height // 2))).save(buffer, "JPEG", quality=4)
        result = Image.open(buffer).convert("RGB").resize(img.size)
    return result


WARPS = {  # название кнопки и сама деформация
    "crush": ("🗜 Сжать-растянуть", crush),
    "shakal": ("🧱 Шакалы", shakal),
    "wide": ("↔️ Растянуть вширь", lambda i: i.resize((int(i.width * 1.8), i.height))),
    "tall": ("↕️ Вытянуть вверх", lambda i: i.resize((i.width, int(i.height * 1.8)))),
    "bulge": ("🎈 Вздутие", lambda i: radial(i, lambda r, a: (r ** 1.8, a))),
    "pinch": ("🕳 Вмятина", lambda i: radial(i, lambda r, a: (r ** 0.55, a))),
    "swirl": ("🌀 Воронка", lambda i: radial(i, lambda r, a: (r, a + 4 * (1 - r) ** 2))),
    "ripple": ("💧 Круги", lambda i: radial(
        i, lambda r, a: (r + 0.04 * math.sin(r * 30) * (1 - r), a))),
    "fisheye": ("🐟 Рыбий глаз", lambda i: warp(i, lambda x, y: (
        0.5 + (x - 0.5) * (0.55 + 0.9 * ((x - 0.5) ** 2 + (y - 0.5) ** 2)),
        0.5 + (y - 0.5) * (0.55 + 0.9 * ((x - 0.5) ** 2 + (y - 0.5) ** 2))))),
    "wave": ("🌊 Волна", lambda i: warp(i, lambda x, y: (x, y + 0.04 * math.sin(x * 18)))),
    "zigzag": ("〰️ Дрожь", lambda i: warp(i, lambda x, y: (x + 0.03 * math.sin(y * 40), y))),
    "shear": ("📐 Скос", lambda i: warp(i, lambda x, y: (x + 0.3 * (y - 0.5), y))),
    "persp": ("🛣 Перспектива", lambda i: warp(i, lambda x, y: (
        0.5 + (x - 0.5) / (0.5 + 0.5 * y), y))),
    "face": ("🤡 Широкий центр", lambda i: warp(i, lambda x, y: (
        x + 0.12 * math.sin(2 * math.pi * x) * math.sin(math.pi * y), y))),
}


PHOTO_ACTIONS = {
    "bw": lambda i: ImageOps.grayscale(i),
    "sepia": lambda i: ImageOps.colorize(ImageOps.grayscale(i), "#2b1a0b", "#fff0d4"),
    "invert": ImageOps.invert,
    "blur": lambda i: i.filter(ImageFilter.GaussianBlur(max(i.size) / 150)),
    "sharp": lambda i: ImageEnhance.Sharpness(i).enhance(3),
    "bright": lambda i: ImageEnhance.Brightness(i).enhance(1.35),
    "contrast": lambda i: ImageEnhance.Contrast(i).enhance(1.4),
    "rotate": lambda i: i.transpose(Image.Transpose.ROTATE_270),  # по часовой стрелке
    "mirror": ImageOps.mirror,
    "pixel": pixelate,
    **{key: func for key, (_, func) in WARPS.items()},
}


def edit_photo(data: bytes, action: str) -> bytes:
    result = io.BytesIO()
    if action == "sticker":
        img = load_image(data, 4096)
        img = ImageOps.contain(img, (512, 512))  # одна сторона стикера ровно 512
        img.save(result, "WEBP")
    else:
        img = PHOTO_ACTIONS[action](to_rgb(load_image(data, 4096)))
        img.thumbnail((5000, 5000))  # Telegram: ширина + высота фото не больше 10000
        img.save(result, "JPEG", quality=92)
    return result.getvalue()


def photo_for_ai(data: bytes) -> bytes:
    result = io.BytesIO()
    to_rgb(load_image(data, 1568)).save(result, "JPEG", quality=85)
    return result.getvalue()


async def download_bytes(message: Message) -> bytes:
    media, _ = media_of(message)
    buffer = io.BytesIO()
    await message.bot.download(media, destination=buffer, timeout=300)
    return buffer.getvalue()


async def process_photo(source_msg: Message, action: str):
    status = await source_msg.answer("⏳ Обрабатываю...")
    try:
        async with downloads:
            data = await download_bytes(source_msg)
            result = await asyncio.to_thread(edit_photo, data, action)
            if action == "sticker":
                await source_msg.reply_sticker(BufferedInputFile(result, "sticker.webp"))
            else:
                await source_msg.reply_photo(BufferedInputFile(result, "photo.jpg"))
        await status.delete()
    except Exception:
        log.exception("Ошибка фото")
        await status.edit_text("❌ Не получилось обработать фото.")


def media_of(message: Message | None):
    """Возвращает (файл, "video" | "audio" | "photo") или None."""
    if not message:
        return None
    found = _own_media(message)
    # ответ на сообщение из другого чата или канала приходит отдельным полем
    external = getattr(message, "external_reply", None)
    return found or (_own_media(external) if external else None)


def _own_media(message):
    if message.photo:
        return message.photo[-1], "photo"  # последний вариант — самый большой
    if message.video or message.animation or message.video_note:
        return message.video or message.animation or message.video_note, "video"
    if message.audio:
        return message.audio, "audio"
    doc = message.document
    if doc and (doc.mime_type or "").startswith(("video/", "audio/", "image/")):
        kind = doc.mime_type.split("/")[0]
        return doc, "photo" if kind == "image" else kind
    return None


def replied_voice(message: Message):
    """Голосовое, на которое ответили (в том числе из другого чата)."""
    reply = message.reply_to_message
    external = getattr(message, "external_reply", None)
    return (reply and reply.voice) or (external and external.voice) or None


def keyboard(rows: list[list[tuple[str, str]]]) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text=text, callback_data=data) for text, data in row]
        for row in rows
    ])


async def show_media_menu(message: Message, requester_id: int | None = None):
    """Меню отправляется ответом на файл — так бот помнит, что обрабатывать."""
    media, kind = media_of(message)
    if (media.file_size or 0) > MAX_INPUT:
        await message.reply("😕 Файл больше 20 МБ — Telegram не даёт боту его скачать.")
        return
    if kind == "photo":
        rows = [[("⚫ Ч/Б", "p:bw"), ("🟤 Сепия", "p:sepia"), ("🔄 Негатив", "p:invert")],
                [("🌫 Размытие", "p:blur"), ("🔪 Резкость", "p:sharp")],
                [("☀️ Ярче", "p:bright"), ("🌗 Контраст", "p:contrast")],
                [("↩️ Повернуть", "p:rotate"), ("🪞 Отзеркалить", "p:mirror")],
                [("👾 Пиксели", "p:pixel"), ("🏷 Стикер", "p:sticker")],
                [("🌀 Деформации ➡️", "p:warps")]]
    elif kind == "video":
        rows = [[("🎞 GIF", "m:gif"), ("⭕ Кружок", "m:circle")],
                [("🎵 MP3", "m:mp3"), ("🎤 Голосовое", "m:voice")]]
    else:
        rows = [[("⏪ Реверс", "m:reverse"), ("🎤 Голосовое", "m:voice")],
                [("🐢 x0.5", "s:0.5"), ("x0.75", "s:0.75")],
                [("x1.25", "s:1.25"), ("x1.5", "s:1.5"), ("🐇 x2", "s:2")],
                [("✏️ Своя скорость", "s:custom")]]
    sent = await message.reply("Что сделать?", reply_markup=keyboard(rows))
    remember_owner(sent, requester_id)


async def process_media(source_msg: Message, action: str, speed: float = 1.0):
    media, _ = media_of(source_msg)
    status = await source_msg.answer("⏳ Обрабатываю...")
    try:
        async with downloads:
            with tempfile.TemporaryDirectory() as folder:
                source = Path(folder) / "source"
                await source_msg.bot.download(media, destination=source, timeout=300)
                path = await asyncio.to_thread(convert, source, action, speed)
                if path.stat().st_size > MAX_SIZE:
                    await status.edit_text("😕 Результат обработки больше 50 МБ.")
                    return
                name = Path(getattr(media, "file_name", None) or "track").stem
                if action == "gif":
                    await source_msg.reply_animation(FSInputFile(path, filename="gif.mp4"),
                                                     request_timeout=300)
                elif action == "circle":
                    await source_msg.reply_video_note(FSInputFile(path), length=384,
                                                      request_timeout=300)
                elif action == "voice":
                    await source_msg.reply_voice(FSInputFile(path), request_timeout=300)
                else:
                    suffix = {"reverse": " (реверс)", "speed": f" (x{speed:g})"}.get(action, "")
                    title = (getattr(media, "title", None) or name) + suffix
                    image = await asyncio.to_thread(embedded_cover, source)
                    thumb = square_jpeg(image, 320, Path(folder) / "thumb.jpg") if image else None
                    await source_msg.reply_audio(
                        FSInputFile(path, filename=f"{name}{suffix}.mp3"),
                        thumbnail=FSInputFile(thumb) if thumb else None,
                        title=title,
                        performer=getattr(media, "performer", None),
                        request_timeout=300,
                    )
        await status.delete()
    except Exception:
        log.exception("Ошибка обработки")
        await status.edit_text("❌ Не получилось. Возможно, в видео нет звука, файл повреждён "
                               "или у тебя запрещены голосовые и кружки.")


async def send_from_link(source_msg: Message, url: str, choice: str):
    status = await source_msg.answer("⏳ Скачиваю...")
    try:
        async with downloads:
            with tempfile.TemporaryDirectory() as folder:
                if choice == "mp3":
                    await send_mp3(source_msg, url, folder)
                else:
                    result = await asyncio.to_thread(download_video, url, folder, int(choice))
                    if not result:
                        await status.edit_text("😕 Видео больше 50 МБ даже в 360p.")
                        return
                    path, info = result
                    caption = (info.get("title") or "")[:1000]
                    duration = int(info.get("duration") or 0)
                    await source_msg.reply_video(
                        FSInputFile(path),
                        caption=caption,
                        duration=duration,
                        width=info.get("width"),
                        height=info.get("height"),
                        supports_streaming=True,
                        request_timeout=300,
                    )
        await status.delete()
    except ValueError as e:
        await status.edit_text(str(e))
    except Exception as e:
        log.exception("Ошибка загрузки")
        await status.edit_text(youtube_reason(e)
                               or "❌ Не получилось скачать. Возможно, видео закрыто или удалено.")


async def send_mp3(message: Message, url: str, folder: str):
    path, info = await asyncio.to_thread(download_mp3, url, folder)
    await send_song(message, path,
                    title=info.get("track") or info.get("title") or "Трек",
                    artist=info.get("artist") or info.get("uploader") or "",
                    duration=int(info.get("duration") or 0),
                    cover_url=info.get("thumbnail"))


async def close_menu(call: CallbackQuery) -> bool:
    """Убирает плашку с кнопками. False — если она уже убрана (двойное нажатие)."""
    try:
        await call.message.delete()
        return True
    except Exception:
        await call.answer()
        return False


def parse_speed(text: str) -> float | None:
    try:
        speed = float(text.lower().strip().lstrip("xх").replace(",", "."))
    except ValueError:
        return None
    return speed if 0.25 <= speed <= 4 else None


# ───────────── ИИ ─────────────
async def ask_ai(question: str, image: bytes | None = None) -> str:
    """Один вопрос — один ответ: история переписки не хранится и не отправляется."""
    parts = [{"text": question}]
    if image:
        parts.append({"inlineData": {"mimeType": "image/jpeg",
                                     "data": base64.b64encode(image).decode()}})
    answer = await gemini(parts, ai_prompt + " Пиши без Markdown-разметки.")
    return answer or "хз чё сказать("


AI_ATTEMPTS = 10  # сколько раз пробовать запрос к ИИ


async def gemini(parts: list[dict], system: str = "") -> str:
    """Запрос к Gemini: возвращает текст ответа (может быть пустым)."""
    payload = {
        "contents": [{"role": "user", "parts": parts}],
        # в лимит входят и размышления модели, поэтому он с запасом
        "generationConfig": {"maxOutputTokens": 8192,
                             "thinkingConfig": {"thinkingLevel": "low"}},
    }
    if system:
        payload["systemInstruction"] = {"parts": [{"text": system}]}
    async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=120),
                                     connector=ProxyConnector.from_url(PROXY) if PROXY else None) as session:
        for attempt in range(1, AI_ATTEMPTS + 1):
            status = 0  # 0 — ошибка сети или таймаут
            try:
                async with session.post(GEMINI_URL, json=payload,
                                        headers={"x-goog-api-key": GEMINI_KEY}) as response:
                    status = response.status
                    if status != 200:
                        raise RuntimeError(f"Gemini {status}: {await response.text()}")
                    data = await response.json()
                break
            except Exception as e:
                # неверный ключ или запрос повтором не исправить
                if status in (400, 401, 403, 404) or attempt == AI_ATTEMPTS:
                    raise
                log.warning("Gemini: попытка %s из %s не удалась (%s)",
                            attempt, AI_ATTEMPTS, status or type(e).__name__)
                await asyncio.sleep(min(2 ** (attempt - 1), 10))  # 1, 2, 4, 8, дальше по 10 с
    candidates = data.get("candidates") or [{}]  # пусто, если запрос заблокирован фильтром
    return "".join(p.get("text", "") for p in candidates[0].get("content", {}).get("parts", [])
                   if not p.get("thought")).strip()


async def answer_ai(message: Message, question: str, photo_msg: Message | None = None):
    if not question and not photo_msg:
        await message.reply("Напиши вопрос после «никитабот ии» 🤔")
        return
    await message.bot.send_chat_action(message.chat.id, "typing",
                                       message_thread_id=message.message_thread_id
                                       if message.is_topic_message else None)
    try:
        image = None
        if photo_msg:
            if (media_of(photo_msg)[0].file_size or 0) > MAX_INPUT:
                await message.reply("😕 Фото больше 20 МБ, не могу его открыть.")
                return
            image = await asyncio.to_thread(photo_for_ai, await download_bytes(photo_msg))
            question = (f"Прокомментируй изображение и ответь на сообщение: {question}"
                        if question else "Проанализируй эту фотографию и прокомментируй её.")
        answer = await ask_ai(question, image)
    except Exception as e:
        log.exception("Ошибка ИИ")
        reason = str(e)[:10] if str(e).startswith("Gemini ") else type(e).__name__
        await message.reply(f"❌ ИИ щас не отвечает, попробуй позже. ({reason.strip(' :')})")
        return
    # в одном сообщении Telegram помещается не больше 4096 символов
    for i in range(0, len(answer), 4000):
        await message.reply(answer[i:i + 4000])


# ───────────── музыка с ligaudio ─────────────
class TrackParser(HTMLParser):
    """Ищет на странице ссылки на mp3, а рядом с ними исполнителя и название."""

    def __init__(self):
        super().__init__()
        self.tracks, self.seen = [], set()
        self.field, self.depth = None, 0
        self.artist, self.title = "", ""

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        classes = (attrs.get("class") or "").lower().split()
        if self.field:
            if tag not in ("br", "img", "input", "meta", "link"):
                self.depth += 1
        elif set(classes) & {"autor", "author", "artist"}:
            self.field, self.depth, self.artist = "artist", 1, ""
        elif "title" in classes:
            self.field, self.depth, self.title = "title", 1, ""

        for name in ("href", "data-url", "data-mp3", "data-src"):
            link = attrs.get(name) or ""
            if ".mp3" in urlparse(link).path.lower():
                self.add(urljoin(SITE, link))

    def handle_endtag(self, tag):
        if self.field:
            self.depth -= 1
            if self.depth <= 0:
                self.field = None

    def handle_data(self, data):
        if self.field == "artist":
            self.artist += data
        elif self.field == "title":
            self.title += data

    def add(self, url: str):
        if url in self.seen:
            return
        self.seen.add(url)
        artist = " ".join(self.artist.split())
        title = " ".join(self.title.split())
        if not title:  # запасной вариант: имя файла из ссылки
            title = unquote(Path(urlparse(url).path).stem).replace("_", " ")
        self.tracks.append({"url": url, "artist": artist, "title": title})
        self.artist, self.title = "", ""


def parse_tracks(page: str) -> list[dict]:
    parser = TrackParser()
    parser.feed(page)
    return parser.tracks[:8]


def site_session(referer: str = SITE, yt_proxy: bool = True) -> aiohttp.ClientSession:
    proxy = (YT_PROXY if yt_proxy else "") or PROXY
    return aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=180),
                                 headers={"User-Agent": BROWSER, "Referer": referer + "/"},
                                 connector=ProxyConnector.from_url(proxy) if proxy else None)


async def search_site(message: Message, query: str):
    if not query:
        await message.reply("Напиши название после «найти вк» 🎵")
        return
    try:
        async with site_session() as session:
            async with session.get(f"{SITE}/mp3/{quote(query[:100], safe='')}") as response:
                page = await response.text(errors="replace")
                if response.status != 200:
                    log.error("ligaudio: HTTP %s, начало ответа: %r", response.status, page[:300])
                    hint = (" Сайт не пускает сервер бота (нужен прокси: переменная YT_PROXY)."
                            if response.status in (403, 429, 503) else "")
                    await message.reply(f"❌ Сайт ответил ошибкой {response.status}.{hint}")
                    return
    except Exception as e:
        log.exception("Ошибка поиска на ligaudio")
        await message.reply(f"❌ Не получилось связаться с сайтом ({type(e).__name__}).")
        return

    tracks = parse_tracks(page)
    if not tracks:
        # страница пригодится, чтобы поправить разбор, если сайт устроен иначе
        Path(__file__).with_name("ligaudio_page.html").write_text(page, encoding="utf-8")
        await message.reply("Ничего не нашёл 😕 Страницу сайта сохранил в ligaudio_page.html.")
        return

    await show_found(message, tracks)


def track_label(track: dict) -> str:
    return f"{track['artist']} — {track['title']}" if track.get("artist") else track["title"]


def remember_owner(sent: Message, user_id: int | None):
    if user_id:
        menu_owners[(sent.chat.id, sent.message_id)] = user_id
        while len(menu_owners) > 1000:  # старые меню забываем
            del menu_owners[next(iter(menu_owners))]


def pager_markup(sid: str, index: int):
    count = len(searches[sid]["tracks"])
    return keyboard([[("⬅️", f"n:{sid}:{(index - 1) % count}"),
                      ("📋", f"a:{sid}:{index}"),
                      ("➡️", f"n:{sid}:{(index + 1) % count}")]])


def pager_caption(sid: str, index: int) -> str:
    return f"{index + 1} из {len(searches[sid]['tracks'])}"


async def show_found(message: Message, tracks: list[dict]):
    """Сразу присылает первый трек с кнопками; листать может только тот, кто искал."""
    sid = hashlib.md5(f"{message.chat.id}{message.message_id}".encode()).hexdigest()[:10]
    searches[sid] = {"owner": message.from_user.id if message.from_user else 0, "tracks": tracks}
    while len(searches) > 300:  # старые результаты забываем
        del searches[next(iter(searches))]
    status = await message.reply("⏳ Загружаю трек...")
    error = None
    for index in range(min(3, len(tracks))):  # если первый не скачался, пробуем следующие
        try:
            async with downloads:
                with tempfile.TemporaryDirectory() as folder:
                    song = await fetch_track(tracks[index], folder)
                    await message.reply_audio(
                        FSInputFile(song["path"]),
                        title=song["title"],
                        performer=song["artist"] or None,
                        duration=song["duration"] or None,
                        thumbnail=FSInputFile(song["thumb"]) if song["thumb"] else None,
                        caption=pager_caption(sid, index),
                        reply_markup=pager_markup(sid, index),
                        request_timeout=300,
                    )
            await status.delete()
            return
        except Exception as e:
            log.exception("Ошибка трека")
            error = e
    await status.edit_text(youtube_reason(error)
                           or "❌ Не получилось скачать трек. Попробуй другой запрос.")


def parse_zvuk(page: str) -> list[dict]:
    """Ссылки на mp3 вида .../mp3-download/<id>/<hash>/Исполнитель - Название.mp3"""
    tracks, seen = [], set()
    for link in re.findall(r'href=["\']([^"\']*mp3-download/[^"\']+?\.mp3)["\']', page):
        url = urljoin(ZVUK, html.unescape(link))
        if url in seen:
            continue
        seen.add(url)
        name = unquote(Path(urlparse(url).path).stem)
        artist, sep, title = name.partition(" - ")
        if not sep:
            artist, title = "", name
        tracks.append({"url": url, "artist": artist.strip(), "title": title.strip() or name,
                       "referer": ZVUK})
    return tracks[:8]


async def search_zvuk(message: Message, query: str):
    if not query:
        await message.reply("Напиши название после «найти» 🎵")
        return
    try:
        async with site_session(ZVUK, yt_proxy=False) as session:
            async with session.get(f"{ZVUK}/tracks/{quote(query[:100], safe='')}") as response:
                page = await response.text(errors="replace")
                if response.status != 200:
                    log.error("zvu4it: HTTP %s, начало ответа: %r", response.status, page[:300])
                    await message.reply(f"❌ Сайт с музыкой ответил ошибкой {response.status}.")
                    return
    except Exception as e:
        log.exception("Ошибка поиска на zvu4it")
        await message.reply(f"❌ Не получилось связаться с сайтом ({type(e).__name__}).")
        return
    tracks = parse_zvuk(page)
    if not tracks:
        log.warning("zvu4it: треков не найдено, начало страницы: %r", page[:300])
        await message.reply("Ничего не нашёл 😕 Попробуй другую строчку или добавь артиста.")
        return
    await show_found(message, tracks)


async def download_file(url: str, path: Path, referer: str = SITE):
    async with site_session(referer, yt_proxy=referer == SITE) as session:
        async with session.get(url) as response:
            response.raise_for_status()
            if "text/html" in response.headers.get("Content-Type", ""):
                raise ValueError("Сайт вместо песни отдал страницу. Попробуй другой вариант.")
            size = 0
            with path.open("wb") as file:
                async for chunk in response.content.iter_chunked(65536):
                    size += len(chunk)
                    if size > MAX_SIZE:
                        raise ValueError("Файл больше 50 МБ.")
                    file.write(chunk)


# ───────────── расшифровка голосовых ─────────────
def wants_transcript(text: str, has_prefix: bool) -> bool:
    """«текст», «никитабот» или «никитабот текст» в ответ на голосовое."""
    word = text.strip(" .,!?").lower()
    return word == "текст" or (has_prefix and not word)


async def transcribe(audio: bytes) -> str:
    return await gemini([
        {"text": "Расшифруй это аудио дословно. Верни только текст, без комментариев. "
                 "Если речи нет, верни пустой ответ."},
        {"inlineData": {"mimeType": "audio/ogg", "data": base64.b64encode(audio).decode()}},
    ])


async def send_transcript(message: Message):
    voice = replied_voice(message)
    if (voice.file_size or 0) > 14 * 1024 * 1024:
        await message.reply("😕 Голосовое больше 14 МБ, не могу его открыть.")
        return
    status = await message.reply("⏳ Расшифровываю...")
    try:
        async with downloads:
            buffer = io.BytesIO()
            await message.bot.download(voice, destination=buffer, timeout=300)
            text = await transcribe(buffer.getvalue())
    except Exception as e:
        log.exception("Ошибка расшифровки")
        reason = str(e)[:10].strip(" :") if str(e).startswith("Gemini ") else type(e).__name__
        await status.edit_text(f"❌ Не получилось расшифровать. ({reason})")
        return
    if not text:
        await status.edit_text("Не расслышал ни слова 🤷")
        return
    # длинный текст делим на части; длинную цитату Telegram сворачивает
    parts = [text[i:i + 4000] for i in range(0, len(text), 4000)]
    quotes = [f"<blockquote{' expandable' if len(p) > 500 else ''}>{html.escape(p)}</blockquote>"
              for p in parts]
    await status.edit_text(quotes[0], parse_mode="HTML")
    for quote_part in quotes[1:]:
        await message.reply(quote_part, parse_mode="HTML")


# ───────────── поиск по команде «найти» ─────────────
async def search_youtube(message: Message, query: str):
    try:
        tracks = await asyncio.to_thread(search_tracks, query[:200])
    except Exception:
        log.exception("Ошибка поиска")
        await message.answer("❌ Поиск не отвечает, попробуй позже.")
        return
    if not tracks:
        await message.answer("Ничего не нашёл 😕 Попробуй другую строчку или добавь артиста.")
        return
    await show_found(message, [{"id": t["id"], "artist": "", "title": t["title"]} for t in tracks])


# ───────────── обязательная подписка (Flyer) ─────────────
OWN_BUTTONS = ("n:", "a:", "b:", "q:", "m:", "s:", "p:")  # всё остальное — кнопки Flyer


def is_exempt(user_id: int, chat_id: int | None) -> bool:
    return user_id == ADMIN_ID or user_id in exceptions or chat_id in exceptions


def wants_id(message: Message) -> bool:
    text = (message.text or "").strip()
    prefix = PREFIX_RE.match(text)
    return bool(prefix) and text[prefix.end():].strip(" ?!.").lower() == "айди"


async def manage_exceptions(message: Message, command: re.Match):
    remove, rest = bool(command[1]), command[2].strip()
    ids = {int(x) for x in re.findall(r"-?\d{5,}", rest)}
    if "групп" in rest.lower() and message.chat.type != "private":
        ids.add(message.chat.id)  # «исключения: эта группа»
    if not ids:
        if rest or remove:
            await message.reply("Не понял ID. Пример: никитабот исключения: 123456789, -1001234567890")
        else:
            listed = "\n".join(str(i) for i in sorted(exceptions)) or "пока пусто"
            await message.reply(f"Без обязательной подписки:\n{listed}"[:4000])
        return
    if remove:
        exceptions.difference_update(ids)
    else:
        exceptions.update(ids)
    EXC_FILE.write_text(json.dumps(sorted(exceptions)))
    done = "Убрал из исключений" if remove else "Добавил в исключения"
    await message.reply(f"✅ {done}: {', '.join(str(i) for i in sorted(ids))}"[:4000])


async def manage_prompt(message: Message, new: str):
    global ai_prompt
    if not new:
        await message.reply(f"Сейчас промт такой:\n{ai_prompt}"[:4000])
        return
    if new.lower() == "сброс":
        ai_prompt = AI_PROMPT
        PROMPT_FILE.unlink(missing_ok=True)
        await message.reply("✅ Вернул стандартный промт.")
        return
    ai_prompt = new
    PROMPT_FILE.write_text(new, encoding="utf-8")
    await message.reply("✅ Промт изменён.")


def addressed(message: Message) -> bool:
    """Обращаются ли к боту. Обычную переписку в группе не проверяем."""
    if message.chat.type == "private":
        return True
    if not message.text:
        return bool(media_of(message) and PREFIX_RE.match((message.caption or "").strip()))
    text = message.text.strip()
    if PREFIX_RE.match(text) or FIND_RE.match(text) or single_video_url(text):
        return True
    if replied_voice(message) and wants_transcript(text, False):
        return True
    reply = message.reply_to_message
    if not reply:
        return False
    pending = waiting_speed.get((message.chat.id, message.from_user.id))
    return bool(pending and reply.message_id == pending[1])  # ответ со своей скоростью


async def subscribed(user) -> bool:
    if not flyer or user.is_bot:
        return True
    try:  # Flyer сам отправит пользователю сообщение с кнопками подписки
        return bool(await asyncio.wait_for(
            flyer.check(user.id, language_code=user.language_code), timeout=10))
    except Exception:
        log.exception("Flyer не ответил")
        return True  # если сервис лежит, бот продолжает работать


@dp.message.outer_middleware()
async def gate_message(handler, message: Message, data):
    user = message.from_user
    if (user and addressed(message) and not wants_id(message)
            and not is_exempt(user.id, message.chat.id) and not await subscribed(user)):
        if message.chat.type != "private":
            await message.reply("Чтобы пользоваться ботом, напиши мне в личку /start и подпишись 🙏")
        return
    return await handler(message, data)


@dp.callback_query.outer_middleware()
async def gate_callback(handler, call: CallbackQuery, data):
    chat_id = call.message.chat.id if call.message else None
    if not is_exempt(call.from_user.id, chat_id) and not await subscribed(call.from_user):
        await call.answer("Сначала подпишись: напиши мне в личку /start", show_alert=True)
        return
    if not (call.data or "").startswith(OWN_BUTTONS):  # «проверить подписку»
        await call.answer("✅ Готово, пользуйся!")
        return
    return await handler(call, data)


# ───────────── обработчики ─────────────
@dp.message(CommandStart(), F.chat.type == "private")
async def start(message: Message):
    await message.answer(
        "Привет! 🎵\n"
        "• «найти название, артиста или строчку» — пришлю mp3.\n"
        "• Отправь ссылку на YouTube, Shorts или TikTok — пришлю видео.\n"
        "• «никитабот ссылка» — выбор качества или mp3.\n"
        "• Видео с подписью «никитабот» — GIF, кружок, mp3 или голосовое.\n"
        "• MP3 с подписью «никитабот» — реверс, скорость или голосовое.\n"
        "• Ответь на голосовое «текст» или «никитабот» — расшифрую.\n"
        "Можно и ответить словом «никитабот» на уже отправленный файл.\n"
        "• Фото с подписью «никитабот» — фильтры и стикер.\n"
        "• Фото с подписью «никитабот ии» — комментарий от Никиты.\n"
        "• «найти вк название» — поиск песен на ligaudio.\n"
        "• «никитабот ии вопрос» — спросить Никиту (ИИ).\n"
        "В группах остальные команды начинаются с «никитабот»."
    )


@dp.message(F.photo | F.video | F.animation | F.video_note | F.audio | F.document)
async def on_media(message: Message):
    caption = (message.caption or "").strip()
    media, prefix = media_of(message), PREFIX_RE.match(caption)
    if not media or not prefix:
        return
    text = caption[prefix.end():]
    ai = AI_RE.match(text)
    if ai and media[1] == "photo":
        await answer_ai(message, text[ai.end():], photo_msg=message)
    else:
        await show_media_menu(message, message.from_user.id if message.from_user else None)


@dp.message(F.text)
async def on_text(message: Message):
    text = message.text.strip()
    prefix = PREFIX_RE.match(text)
    if prefix:
        text = text[prefix.end():]

    if wants_id(message):
        group = "" if message.chat.type == "private" else f"\nID этой группы: {message.chat.id}"
        await message.reply(f"Твой ID: {message.from_user.id}{group}")
        return
    command = EXC_RE.match(text) if prefix else None
    if command:
        if message.from_user and message.from_user.id == ADMIN_ID:  # остальным молчим
            await manage_exceptions(message, command)
        return

    command = PROMPT_RE.match(text) if prefix else None
    if command:
        if message.from_user and message.from_user.id == ADMIN_ID:
            await manage_prompt(message, command[1].strip())
        else:
            await message.reply("Менять промт может только админ.")
        return

    if replied_voice(message) and wants_transcript(text, bool(prefix)):
        await send_transcript(message)
        return

    # ждём число после кнопки «Своя скорость»
    key = (message.chat.id, message.from_user.id if message.from_user else 0)
    if key in waiting_speed:
        source_msg, question_id = waiting_speed[key]
        replied = message.reply_to_message and message.reply_to_message.message_id == question_id
        speed = parse_speed(text)
        if replied or (message.chat.type == "private" and speed):
            if not speed:
                await message.reply("Нужно число от 0.25 до 4, например 1.3. Ответь на мой вопрос ещё раз.")
                return
            del waiting_speed[key]
            await process_media(source_msg, "speed", speed)
            return

    # ссылка без «никитабот» — сразу присылаем видео
    link = None if prefix else single_video_url(text)
    if link:
        await send_from_link(message, link, "720")
        return

    find = FIND_RE.match(text) if not prefix else None
    if find:
        query = text[find.end():]
        vk = VK_RE.match(query)
        if vk:
            await search_site(message, query[vk.end():])
        elif query:
            await search_zvuk(message, query)
        else:
            await message.answer("Напиши после «найти» название песни, артиста или строчку 🎵")
        return

    if message.chat.type != "private" and not prefix:
        return  # обычный разговор в группе — молчим

    ai = AI_RE.match(text) if prefix else None
    if ai:
        replied = message.reply_to_message
        photo_msg = None
        for candidate in (replied, message):  # сообщение целиком — если ответ из другого чата
            found = media_of(candidate)
            if found and found[1] == "photo":
                photo_msg = candidate
                break
        await answer_ai(message, text[ai.end():], photo_msg=photo_msg)
        return

    if not text:
        target = next((m for m in (message.reply_to_message, message) if media_of(m)), None)
        if target:
            await show_media_menu(target, message.from_user.id if message.from_user else None)
        elif message.reply_to_message or getattr(message, "external_reply", None):
            log.warning("Ответ без файла: тип сообщения %s",
                        message.reply_to_message.content_type if message.reply_to_message
                        else "из другого чата")
            await message.reply("Не вижу в этом сообщении видео, аудио или фото. "
                                "Ответь на сообщение с файлом.")
        else:
            await message.answer("Напиши после «никитабот» ссылку или «ии» и вопрос. "
                                 "Музыку ищи словом «найти».")
        return

    if video_url(text):
        sent = await message.reply("Что скачать?", reply_markup=keyboard([
            [("720p", "q:720"), ("480p", "q:480"), ("360p", "q:360")],
            [("🎵 Только MP3", "q:mp3")],
        ]))
        remember_owner(sent, message.from_user.id if message.from_user else None)
        return

    if URL_RE.match(text):
        await message.answer("Я принимаю ссылки только на YouTube и TikTok.")
        return

    if prefix:
        await message.answer("Музыку теперь ищи так: «найти название» или «найти вк название».")
        return

    await search_zvuk(message, text)  # в личке можно и без «найти»


@dp.callback_query(F.data.startswith(("n:", "a:", "b:")))
async def on_pager(call: CallbackQuery):
    action, sid, *rest = call.data.split(":")
    search = searches.get(sid)
    if not search:
        await call.answer("Список устарел, повтори поиск.", show_alert=True)
        return
    if call.from_user.id != search["owner"]:
        await call.answer()  # чужое нажатие молча игнорируем
        return
    tracks = search["tracks"]
    index = min(int(rest[0]) if rest else 0, len(tracks) - 1)

    if action == "a":  # «весь список»: трек остаётся, меняются только кнопки
        rows = [[(track_label(t)[:60], f"n:{sid}:{i}")] for i, t in enumerate(tracks)]
        rows.append([("↩️ Назад", f"b:{sid}:{index}")])
        await call.message.edit_reply_markup(reply_markup=keyboard(rows))
        await call.answer()
        return
    if action == "b":
        await call.message.edit_reply_markup(reply_markup=pager_markup(sid, index))
        await call.answer()
        return

    # «назад»/«вперёд»/выбор из списка: подменяем песню в том же сообщении
    if sid in busy:
        await call.answer("Подожди, трек ещё загружается 🙂")
        return
    busy.add(sid)
    try:
        await call.answer("⏳ Загружаю трек...")
        async with downloads:
            with tempfile.TemporaryDirectory() as folder:
                song = await fetch_track(tracks[index], folder)
                await call.message.edit_media(
                    InputMediaAudio(
                        media=FSInputFile(song["path"]),
                        thumbnail=FSInputFile(song["thumb"]) if song["thumb"] else None,
                        title=song["title"],
                        performer=song["artist"] or None,
                        duration=song["duration"] or None,
                        caption=pager_caption(sid, index),
                    ),
                    reply_markup=pager_markup(sid, index),
                )
    except ValueError as e:
        await call.message.answer(str(e))
    except Exception as e:
        log.exception("Ошибка трека")
        await call.message.answer(youtube_reason(e) or "❌ Не получилось загрузить этот трек.")
    finally:
        busy.discard(sid)


@dp.callback_query(F.data.startswith(("q:", "m:", "s:", "p:")))
async def on_menu(call: CallbackQuery):
    kind, value = call.data.split(":", 1)
    owner = menu_owners.get((call.message.chat.id, call.message.message_id))
    if owner and call.from_user.id != owner:
        await call.answer()  # чужое нажатие молча игнорируем
        return
    source_msg = getattr(call.message, "reply_to_message", None)
    url = video_url((source_msg.text or "") if source_msg else "")
    if not (url if kind == "q" else media_of(source_msg)):
        await call.answer("Исходное сообщение не найдено, отправь ещё раз.", show_alert=True)
        return
    if call.data == "p:warps":  # открываем второе меню в той же плашке
        buttons = [(label, f"p:{key}") for key, (label, _) in WARPS.items()]
        await call.message.edit_reply_markup(
            reply_markup=keyboard([buttons[i:i + 2] for i in range(0, len(buttons), 2)]))
        await call.answer()
        return
    if not await close_menu(call):
        return
    await call.answer()

    if kind == "q":
        await send_from_link(source_msg, url, value)
    elif kind == "p":
        await process_photo(source_msg, value)
    elif kind == "m":
        await process_media(source_msg, value)
    elif value == "custom":
        question = await call.message.answer(
            f"{call.from_user.mention_html()}, ответь на это сообщение числом от 0.25 до 4 "
            "(меньше 1 — медленнее, больше 1 — быстрее).",
            parse_mode="HTML",
            reply_markup=ForceReply(selective=True),
        )
        waiting_speed[(question.chat.id, call.from_user.id)] = (source_msg, question.message_id)
    else:
        await process_media(source_msg, "speed", float(value))


async def main():
    global flyer
    static_ffmpeg.add_paths()  # при первом запуске скачает ffmpeg
    if FLYER_KEY:
        flyer = Flyer(FLYER_KEY)
    else:
        log.warning("Нет FLYER_KEY: обязательная подписка выключена")
    bot = Bot(BOT_TOKEN, session=AiohttpSession(proxy=PROXY) if PROXY else None)
    await dp.start_polling(bot)


if __name__ == "__main__":
    asyncio.run(main())
