#!/usr/bin/env python3
"""Автоматический парсер школьного расписания с stime78.ru для виджета KWGT."""

from __future__ import annotations

import argparse
import hashlib
import html
import json
import logging
import mimetypes
import os
import re
import sys
from dataclasses import dataclass
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any
from urllib.parse import urljoin, urlsplit, urlunsplit

import requests
from bs4 import BeautifulSoup
from google import genai
from google.genai import types
from requests.adapters import HTTPAdapter
from urllib3.util.retry import Retry

DEFAULT_SITE_URL = "https://stime78.ru"
DEFAULT_TARGET_CLASS = "9Б"
DEFAULT_OUTPUT_PATH = "schedule.json"
DEFAULT_GEMINI_MODEL = "gemini-3.5-flash-lite"

KRASNOYARSK_TZ = timezone(timedelta(hours=7))
HTTP_TIMEOUT = (10, 30)  # (connect_timeout, read_timeout) в секундах
GEMINI_TIMEOUT_MS = 120_000  # 120 секунд (google-genai принимает миллисекунды)

IMAGE_EXTENSIONS = (".jpg", ".jpeg", ".png", ".webp", ".bmp")
SKIP_IMAGE_EXTENSIONS = (".svg", ".gif", ".ico")
WP_THUMBNAIL_RE = re.compile(r"-\d+x\d+(?=\.[a-zA-Z0-9]+$)")
EMPTY_ROOM_VALUES = {"", "-", "—", "–", "нет", "none", "null", "n/a"}

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s [%(levelname)s] %(message)s",
    datefmt="%Y-%m-%d %H:%M:%S",
)
logger = logging.getLogger("schedule_parser")


@dataclass(frozen=True)
class SchedulePost:
    title: str
    url: str
    html_content: str


@dataclass(frozen=True)
class ImageCandidate:
    preferred_url: str
    fallback_url: str


@dataclass(frozen=True)
class DownloadedImage:
    url: str
    data: bytes
    mime_type: str


def create_http_session() -> requests.Session:
    """Создаёт HTTP-сессию с ретраями и браузерным User-Agent."""
    session = requests.Session()
    retry = Retry(
        total=3,
        backoff_factor=1.5,
        status_forcelist=(429, 500, 502, 503, 504),
        allowed_methods=("GET", "HEAD"),
    )
    adapter = HTTPAdapter(max_retries=retry)
    session.mount("http://", adapter)
    session.mount("https://", adapter)
    session.headers.update(
        {
            "User-Agent": (
                "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
                "AppleWebKit/537.36 (KHTML, like Gecko) "
                "Chrome/131.0.0.0 Safari/537.36"
            ),
            "Accept-Language": "ru-RU,ru;q=0.9,en;q=0.5",
        }
    )
    return session


def clean_text(raw_html: str) -> str:
    """Убирает HTML-теги, декодирует сущности и нормализует пробелы."""
    text = BeautifulSoup(raw_html, "html.parser").get_text(" ", strip=True)
    text = html.unescape(text)
    return re.sub(r"\s+", " ", text).strip()


def is_schedule_title(title: str) -> bool:
    """Проверяет, относится ли заголовок поста к расписанию."""
    return "расписание" in title.lower()


def strip_wp_thumbnail_suffix(url: str) -> str:
    """Удаляет WordPress-суффикс миниатюры вида -1024x768 из пути URL."""
    parts = urlsplit(url)
    cleaned_path = WP_THUMBNAIL_RE.sub("", parts.path)
    return urlunsplit((parts.scheme, parts.netloc, cleaned_path, parts.query, parts.fragment))


def is_valid_image_url(url: str) -> bool:
    """Отсеивает data-URI, эмодзи, иконки и служебные файлы."""
    lower = url.lower()
    if not lower.startswith(("http://", "https://")):
        return False
    if "s.w.org/images/core/emoji" in lower or "gravatar.com" in lower:
        return False
    path_lower = urlsplit(lower).path
    if path_lower.endswith(SKIP_IMAGE_EXTENSIONS):
        return False
    return True


def has_image_extension(url: str) -> bool:
    """Проверяет, заканчивается ли путь URL на расширение растрового изображения."""
    return urlsplit(url.lower()).path.endswith(IMAGE_EXTENSIONS)


def find_post_via_rest_api(session: requests.Session, site_url: str) -> SchedulePost | None:
    """Ищет самый свежий пост с расписанием через WordPress REST API."""
    base_url = site_url.rstrip("/")
    endpoints: list[tuple[str, dict[str, Any]]] = [
        (f"{base_url}/wp-json/wp/v2/posts", {"per_page": 5}),
        (f"{base_url}/wp-json/wp/v2/posts", {"search": "расписание", "per_page": 5}),
    ]

    for api_url, params in endpoints:
        logger.info("Запрос к WordPress REST API: %s (params=%s)", api_url, params)
        try:
            response = session.get(api_url, params=params, timeout=HTTP_TIMEOUT)
            response.raise_for_status()
            posts = response.json()
        except (requests.RequestException, ValueError) as exc:
            logger.warning("REST API недоступен или вернул ошибку (%s): %s", api_url, exc)
            return None

        if not isinstance(posts, list):
            logger.warning("Неожиданный формат ответа REST API (ожидался список).")
            return None

        for post in posts:
            if not isinstance(post, dict):
                continue
            raw_title = (post.get("title") or {}).get("rendered", "")
            title = clean_text(raw_title)
            if not is_schedule_title(title):
                continue

            post_url = str(post.get("link") or "").strip()
            html_content = str((post.get("content") or {}).get("rendered") or "")
            if post_url and html_content:
                logger.info("Найден пост через REST API: %s (%s)", title, post_url)
                return SchedulePost(title=title, url=post_url, html_content=html_content)

        logger.info("В выборке %s постов со словом «расписание» не найдено.", api_url)

    return None


def find_post_via_html_fallback(session: requests.Session, site_url: str) -> SchedulePost | None:
    """Фоллбек: ищет свежий пост с расписанием на главной странице через BeautifulSoup."""
    home_url = site_url.rstrip("/") + "/"
    site_host = urlsplit(home_url).netloc.lower()
    logger.info("Фоллбек: загружаем главную страницу %s", home_url)

    try:
        home_resp = session.get(home_url, timeout=HTTP_TIMEOUT)
        home_resp.raise_for_status()
    except requests.RequestException as exc:
        logger.error("Не удалось загрузить главную страницу %s: %s", home_url, exc)
        return None

    soup = BeautifulSoup(home_resp.text, "html.parser")

    # Сначала ищем ссылки в заголовках и статьях, затем по всей странице
    candidate_links = soup.select(
        "article a[href], h1 a[href], h2 a[href], h3 a[href], .entry-title a[href], .post-title a[href]"
    )
    if not candidate_links:
        candidate_links = soup.find_all("a", href=True)
    else:
        candidate_links.extend(soup.find_all("a", href=True))

    post_url = ""
    fallback_title = ""
    seen_hrefs: set[str] = set()

    for link in candidate_links:
        href = str(link.get("href") or "").strip()
        if not href or href.startswith("#"):
            continue
        full_url = urljoin(home_url, href)
        parsed = urlsplit(full_url)
        if parsed.netloc.lower() != site_host:
            continue
        if any(seg in parsed.path.lower() for seg in ("/category/", "/tag/", "/feed/", "/author/")):
            continue
        if full_url in seen_hrefs:
            continue
        seen_hrefs.add(full_url)

        link_text = clean_text(link.get_text(" ", strip=True))
        if is_schedule_title(link_text):
            post_url = full_url
            fallback_title = link_text
            break

    if not post_url:
        logger.error("На главной странице не найдена ссылка на пост с расписанием.")
        return None

    logger.info("Загружаем страницу поста: %s", post_url)
    try:
        post_resp = session.get(post_url, timeout=HTTP_TIMEOUT)
        post_resp.raise_for_status()
    except requests.RequestException as exc:
        logger.error("Не удалось загрузить страницу поста %s: %s", post_url, exc)
        return None

    post_soup = BeautifulSoup(post_resp.text, "html.parser")

    title_el = (
        post_soup.select_one("h1.entry-title")
        or post_soup.select_one("h1.post-title")
        or post_soup.select_one("article h1")
        or post_soup.find("h1")
    )
    title = clean_text(title_el.get_text(" ", strip=True)) if title_el else fallback_title

    content_el = (
        post_soup.select_one(".entry-content")
        or post_soup.select_one(".post-content")
        or post_soup.select_one(".wp-block-post-content")
        or post_soup.find("article")
        or post_soup.find("main")
        or post_soup.body
    )
    if content_el is None:
        logger.error("Не удалось извлечь контент поста %s.", post_url)
        return None

    logger.info("Найден пост через HTML-фоллбек: %s (%s)", title, post_url)
    return SchedulePost(title=title, url=post_url, html_content=str(content_el))


def fetch_latest_schedule_post(session: requests.Session, site_url: str) -> SchedulePost:
    """Возвращает самый свежий пост с расписанием (REST API -> HTML fallback)."""
    post = find_post_via_rest_api(session, site_url)
    if post is not None:
        return post

    post = find_post_via_html_fallback(session, site_url)
    if post is not None:
        return post

    raise RuntimeError("Не удалось найти свежий пост с расписанием ни через REST API, ни через HTML.")


def extract_image_candidates(post: SchedulePost) -> list[ImageCandidate]:
    """Извлекает URL изображений из контента поста, заменяя миниатюры на оригиналы."""
    soup = BeautifulSoup(post.html_content, "html.parser")
    candidates: list[ImageCandidate] = []
    seen_preferred: set[str] = set()

    for img in soup.find_all("img"):
        fallback_url = ""
        for attr in ("data-orig-file", "data-large-file", "data-src", "data-lazy-src", "src"):
            raw_val = img.get(attr)
            if not raw_val:
                continue
            candidate_url = urljoin(post.url, str(raw_val).strip())
            if is_valid_image_url(candidate_url):
                fallback_url = candidate_url
                break

        if not fallback_url:
            continue

        # Если картинка обёрнута в ссылку на оригинал — отдаём ей приоритет
        preferred_url = strip_wp_thumbnail_suffix(fallback_url)
        parent_link = img.find_parent("a", href=True)
        if parent_link is not None:
            parent_href = urljoin(post.url, str(parent_link["href"]).strip())
            if is_valid_image_url(parent_href) and has_image_extension(parent_href):
                preferred_url = strip_wp_thumbnail_suffix(parent_href)

        if preferred_url in seen_preferred:
            continue
        seen_preferred.add(preferred_url)
        candidates.append(ImageCandidate(preferred_url=preferred_url, fallback_url=fallback_url))

    return candidates


def detect_mime_type(url: str, content_type_header: str) -> str:
    """Определяет корректный MIME-тип изображения."""
    header_mime = content_type_header.split(";", 1)[0].strip().lower()
    if header_mime.startswith("image/"):
        return header_mime
    guessed, _ = mimetypes.guess_type(urlsplit(url).path)
    if guessed and guessed.startswith("image/"):
        return guessed
    return "image/jpeg"


def download_images(
    session: requests.Session,
    candidates: list[ImageCandidate],
) -> list[DownloadedImage]:
    """Скачивает изображения (с откатом на URL миниатюры, если оригинал недоступен)."""
    downloaded: list[DownloadedImage] = []

    for idx, candidate in enumerate(candidates, start=1):
        urls_to_try = [candidate.preferred_url]
        if candidate.fallback_url != candidate.preferred_url:
            urls_to_try.append(candidate.fallback_url)

        image_obj: DownloadedImage | None = None
        for attempt_url in urls_to_try:
            try:
                resp = session.get(attempt_url, timeout=HTTP_TIMEOUT)
                resp.raise_for_status()
            except requests.RequestException as exc:
                logger.warning("Не удалось скачать %s: %s", attempt_url, exc)
                continue

            content_type = resp.headers.get("Content-Type", "")
            if content_type and "text/html" in content_type.lower():
                logger.warning("По адресу %s вернулся HTML вместо изображения, пробуем фоллбек.", attempt_url)
                continue

            if not resp.content:
                logger.warning("Пустой ответ при загрузке %s.", attempt_url)
                continue

            mime_type = detect_mime_type(attempt_url, content_type)
            image_obj = DownloadedImage(url=attempt_url, data=resp.content, mime_type=mime_type)
            logger.info(
                "Изображение %d/%d загружено (%d КБ, %s): %s",
                idx,
                len(candidates),
                len(resp.content) // 1024,
                mime_type,
                attempt_url,
            )
            break

        if image_obj is not None:
            downloaded.append(image_obj)
        else:
            logger.warning("Пропускаем недоступное изображение #%d: %s", idx, candidate.preferred_url)

    return downloaded


def compute_image_signature(images: list[DownloadedImage]) -> str:
    """Вычисляет детерминированный SHA-256 хэш по содержимому всех изображений."""
    hasher = hashlib.sha256()
    for img in images:
        hasher.update(f"{len(img.data)}:".encode("ascii"))
        hasher.update(img.data)
        hasher.update(b"\n")
    return hasher.hexdigest()


def load_existing_schedule(output_path: Path) -> dict[str, Any] | None:
    """Читает текущий schedule.json для проверки кэша."""
    if not output_path.exists():
        return None
    try:
        with output_path.open("r", encoding="utf-8") as fh:
            data = json.load(fh)
        if isinstance(data, dict):
            return data
    except (OSError, ValueError) as exc:
        logger.warning("Не удалось прочитать существующий %s (%s), кэш будет проигнорирован.", output_path, exc)
    return None


def parse_schedule_with_gemini(
    images: list[DownloadedImage],
    target_class: str,
    api_key: str,
    model_name: str,
) -> list[dict[str, Any]]:
    """Распознаёт расписание нужного класса со всех изображений через Gemini API."""
    response_schema = types.Schema(
        type=types.Type.OBJECT,
        properties={
            "found": types.Schema(
                type=types.Type.BOOLEAN,
                description="True, если столбец или блок для указанного класса найден на изображениях.",
            ),
            "lessons": types.Schema(
                type=types.Type.ARRAY,
                description="Уроки указанного класса в порядке возрастания номера урока.",
                items=types.Schema(
                    type=types.Type.OBJECT,
                    properties={
                        "num": types.Schema(
                            type=types.Type.INTEGER,
                            description="Порядковый номер урока (1, 2, 3...).",
                        ),
                        "subject": types.Schema(
                            type=types.Type.STRING,
                            description="Название предмета точно как в таблице (без выдумывания).",
                        ),
                        "room": types.Schema(
                            type=types.Type.STRING,
                            description="Номер кабинета или кабинетов подгрупп (например '204' или '204/305'). Если кабинет не указан — пустая строка ''.",
                        ),
                    },
                    required=["num", "subject", "room"],
                ),
            ),
        },
        required=["found", "lessons"],
    )

    prompt = (
        f"Перед тобой изображения таблиц школьного расписания.\n"
        f"Найди расписание строго для класса «{target_class}».\n\n"
        "Правила извлечения:\n"
        f"1. Внимательно проверяй букву и цифру класса — нужен только «{target_class}», "
        "не перепутай с соседними столбцами и классами.\n"
        "2. Извлеки все уроки этого класса с их реальными номерами (если класс приходит ко 2-му уроку, "
        "начинай с num=2).\n"
        "3. Если в ячейке указан кабинет — запиши его в поле room. "
        "Если кабинет не указан (пустая ячейка, спортзал без номера, прочерк) — оставь room пустой строкой \"\". "
        "Никогда не придумывай и не подставляй кабинеты из соседних строк или столбцов.\n"
        "4. Если урок разделён на две подгруппы:\n"
        "   - один предмет в двух кабинетах -> укажи предмет в subject, а оба кабинета через слэш в room (например \"204/305\");\n"
        "   - разные предметы у подгрупп на одном уроке -> запиши оба предмета через слэш в subject "
        "(например \"Англ. яз. / Информатика\") и соответствующие кабинеты через слэш в room "
        "(например \"210/305\", если у одной подгруппы кабинета нет — оставь прочерк \"210/—\").\n"
        "5. Не добавляй комментарии, пояснения или лишние символы. "
        f"Если класс «{target_class}» вообще отсутствует на всех переданных изображениях, верни found=false и пустой список lessons."
    )

    contents: list[Any] = [prompt]
    for img in images:
        contents.append(types.Part.from_bytes(data=img.data, mime_type=img.mime_type))

    logger.info(
        "Отправляем %d изображений в Gemini API (модель=%s, класс=%s)...",
        len(images),
        model_name,
        target_class,
    )

    client = genai.Client(
        api_key=api_key,
        http_options=types.HttpOptions(timeout=GEMINI_TIMEOUT_MS),
    )

    response = client.models.generate_content(
        model=model_name,
        contents=contents,
        config=types.GenerateContentConfig(
            response_mime_type="application/json",
            response_schema=response_schema,
            temperature=0.0,
        ),
    )

    raw_text = (response.text or "").strip()
    if not raw_text:
        raise RuntimeError("Gemini API вернул пустой ответ.")

    try:
        parsed = json.loads(raw_text)
    except ValueError as exc:
        raise RuntimeError(f"Gemini API вернул невалидный JSON: {raw_text[:300]}") from exc

    if not isinstance(parsed, dict) or not parsed.get("found"):
        raise RuntimeError(
            f"Класс «{target_class}» не найден на изображениях расписания. "
            "Существующий schedule.json не будет перезаписан."
        )

    raw_lessons = parsed.get("lessons")
    if not isinstance(raw_lessons, list):
        raise RuntimeError("Поле 'lessons' в ответе Gemini API не является списком.")

    normalized_lessons: list[dict[str, Any]] = []
    for item in raw_lessons:
        if not isinstance(item, dict):
            continue
        try:
            num = int(item["num"])
        except (KeyError, TypeError, ValueError):
            continue

        subject = re.sub(r"\s+", " ", str(item.get("subject") or "")).strip()
        if not subject:
            continue

        room = re.sub(r"\s+", " ", str(item.get("room") or "")).strip()
        if room.lower() in EMPTY_ROOM_VALUES:
            room = ""

        normalized_lessons.append({"num": num, "subject": subject, "room": room})

    normalized_lessons.sort(key=lambda lesson: lesson["num"])
    logger.info("Успешно распознано уроков для %s: %d", target_class, len(normalized_lessons))
    return normalized_lessons


def build_widget_text(lessons: list[dict[str, Any]]) -> str:
    """Формирует готовый многострочный текст расписания для KWGT."""
    if not lessons:
        return "Уроков нет"

    lines: list[str] = []
    for lesson in lessons:
        num = lesson["num"]
        subject = lesson["subject"]
        room = lesson["room"]
        if room:
            lines.append(f"{num}. {subject} ({room})")
        else:
            lines.append(f"{num}. {subject}")
    return "\n".join(lines)


def save_schedule_atomically(output_path: Path, payload: dict[str, Any]) -> None:
    """Атомарно записывает schedule.json, чтобы избежать повреждения файла при сбое."""
    output_path.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = output_path.with_suffix(output_path.suffix + ".tmp")
    serialized = json.dumps(payload, ensure_ascii=False, indent=2) + "\n"
    tmp_path.write_text(serialized, encoding="utf-8")
    os.replace(tmp_path, output_path)


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Парсер школьного расписания с stime78.ru для виджета KWGT."
    )
    parser.add_argument(
        "--force",
        action="store_true",
        help="Игнорировать кэш и принудительно распознать расписание через Gemini API.",
    )
    parser.add_argument(
        "--class",
        dest="target_class",
        default=os.getenv("TARGET_CLASS", DEFAULT_TARGET_CLASS),
        help=f"Целевой класс (по умолчанию из TARGET_CLASS или '{DEFAULT_TARGET_CLASS}').",
    )
    parser.add_argument(
        "--output",
        default=os.getenv("OUTPUT_PATH", DEFAULT_OUTPUT_PATH),
        help=f"Путь к выходному JSON-файлу (по умолчанию '{DEFAULT_OUTPUT_PATH}').",
    )
    parser.add_argument(
        "--site-url",
        default=os.getenv("SITE_URL", DEFAULT_SITE_URL),
        help=f"Адрес сайта школы (по умолчанию '{DEFAULT_SITE_URL}').",
    )
    return parser.parse_args()


def main() -> int:
    args = parse_args()
    target_class = (args.target_class or "").strip() or DEFAULT_TARGET_CLASS
    output_path = Path(args.output)
    model_name = os.getenv("GEMINI_MODEL", DEFAULT_GEMINI_MODEL).strip() or DEFAULT_GEMINI_MODEL

    logger.info("Запуск парсера: класс=%s, сайт=%s, force=%s", target_class, args.site_url, args.force)

    session = create_http_session()

    try:
        post = fetch_latest_schedule_post(session, args.site_url)
        candidates = extract_image_candidates(post)
        if not candidates:
            raise RuntimeError(f"В посте «{post.title}» ({post.url}) не найдено ни одного изображения.")

        logger.info("Найдено изображений в посте: %d", len(candidates))
        images = download_images(session, candidates)
        if not images:
            raise RuntimeError("Не удалось скачать ни одного изображения из поста.")

        image_signature = compute_image_signature(images)
        existing = load_existing_schedule(output_path)

        if (
            not args.force
            and existing is not None
            and existing.get("source_url") == post.url
            and existing.get("image_signature") == image_signature
            and existing.get("class") == target_class
        ):
            logger.info(
                "Расписание актуально (пост, хэш изображений и класс не изменились). "
                "Вызов Gemini API пропущен."
            )
            return 0

        api_key = os.getenv("GEMINI_API_KEY", "").strip()
        if not api_key:
            raise RuntimeError("Не задана переменная окружения GEMINI_API_KEY.")

        lessons = parse_schedule_with_gemini(
            images=images,
            target_class=target_class,
            api_key=api_key,
            model_name=model_name,
        )

        payload = {
            "title": post.title,
            "source_url": post.url,
            "updated_at": datetime.now(KRASNOYARSK_TZ).isoformat(timespec="seconds"),
            "image_signature": image_signature,
            "class": target_class,
            "lessons": lessons,
            "widget_text": build_widget_text(lessons),
        }

        save_schedule_atomically(output_path, payload)
        logger.info("Файл %s успешно обновлён.", output_path)
        logger.info("Текст для виджета:\n%s", payload["widget_text"])
        return 0

    except Exception as exc:  # noqa: BLE001
        logger.error("Ошибка выполнения: %s", exc)
        logger.info("Существующий %s оставлен без изменений.", output_path)
        return 1


if __name__ == "__main__":
    sys.exit(main())
