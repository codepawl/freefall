#!/usr/bin/env python3
"""Autonomous 72-hour Freefall controller: Dual-Brain router, O(1) context window,
3-tier SQLite FTS5 memory, sleep/dream/wake cycles, anti-boredom brainstormer,
hybrid sandbox tools, and machine-survival watchdog with crash auto-restart.

All machine-specific endpoints are supplied via CLI flags or environment variables:
  FREEFALL_BRAIN_URL          Primary OpenAI-compatible Brain endpoint (PC RTX 3060)
  FREEFALL_FALLBACK_BRAIN_URL Fallback Brain endpoint (Mac M5 local server)
  FREEFALL_SOCKET             Unix socket path exposed by FreefallApp
  FREEFALL_WORKSPACE          Sandboxed folder for AI-built games, web apps, and notes
"""
from __future__ import annotations

import argparse
import base64
import binascii
import codecs
import collections
import csv
import datetime as dt
import gzip
import hashlib
import io
import json
import math
import os
import pathlib
import plistlib
import random
import re
import shlex
import shutil
import socket
import sqlite3
import struct
import subprocess
import sys
import tarfile
import time
import traceback
import urllib.error
import urllib.parse
import urllib.request
import wave
import xml.etree.ElementTree as element_tree
import zipfile
import zlib
from typing import Any

sys.stdout.reconfigure(encoding="utf-8", errors="replace")

DEFAULT_PRIMARY_BRAIN_URL = os.environ.get("FREEFALL_BRAIN_URL", "http://127.0.0.1:8081/v1/chat/completions")
DEFAULT_FALLBACK_BRAIN_URL = os.environ.get("FREEFALL_FALLBACK_BRAIN_URL", "")
DEFAULT_BRAIN_MODEL = os.environ.get("FREEFALL_BRAIN_MODEL", "gemma4-12b-uncensored")
DEFAULT_WORKSPACE = pathlib.Path(os.environ.get("FREEFALL_WORKSPACE", str(pathlib.Path.home() / "FreefallWorkspace")))

AN_DISPLAY_NAME = os.environ.get("FREEFALL_OWNER_NAME", "Owner")
AN_EMAIL = os.environ.get("FREEFALL_OWNER_EMAIL", "")
DEFAULT_EMAIL_COOLDOWN_SECONDS = 900.0
VSCODE_CLI = "/Applications/Visual Studio Code.app/Contents/Resources/app/bin/code"

MAX_FACTS_BYTES = 2048
MAX_PROMPT_CHARS = 8500
MAX_SLIDING_STEPS = 6
MAX_LOOK_CHARS = 2400
MAX_SHELL_OUTPUT_CHARS = 1500
MAX_FILE_READ_CHARS = 2200
ALLOWED_PITFALL_ORIGINS = frozenset({"local_exec", "local_recovery"})
MAX_ACTIVE_SKILLS = 20
MAX_MANUAL_BYTES = 800
MAX_ARCHIVE_ITEMS = 25
MAX_ATOMIC_FACTS_CHARS = 1800
MAX_GRUDGES = 3
SPAM_SHELL_HEADS = frozenset({"echo", "ls", "pwd", "true", "date", "whoami"})
DEFAULT_NOVELTY_THRESHOLD = 0.72
MAX_OPEN_CURIOSITY_QUESTIONS = 5
MAX_VIDEO_TRANSCRIPT_CHARS = 1000
MAX_AUDIO_INLINE_SECONDS = 15.0
MAX_ARCHIVE_EXTRACT_BYTES = 10 * 1024 * 1024
MAX_ARCHIVE_FILES = 100
MAX_ARCHIVE_RATIO = 50.0
COMPANION_LONELINESS_THRESHOLD = 75
COMPANION_MAX_TURNS = 4
SAFE_MACOS_UTILS: tuple[tuple[str, str], ...] = (
    ("Grapher", "macOS math graphing app for 2D/3D equations"),
    ("sips", "built-in image resize/rotate/convert CLI"),
    ("mdls", "inspect Spotlight metadata attributes on any file"),
    ("shortcuts", "list and run macOS Shortcuts automations"),
    ("afplay", "play audio files natively from Terminal"),
    ("cal", "render ASCII calendars for any year or month"),
    ("sw_vers", "show exact macOS version metadata"),
    ("system_profiler", "inspect hardware and software specs as JSON/text"),
    ("iconutil", "convert iconset folders into macOS .icns bundles"),
    ("textutil", "convert between txt, rtf, html, and docx formats"),
)
TOOL_FAMILIES: tuple[str, ...] = ("gui_app", "web_live", "cli_media", "cli_system", "code_hack", "creative_art")
ACTION_STYLES: tuple[str, ...] = ("explore", "build", "analyze", "create", "reflect")
_SURPRISE_NOISE_PATTERNS: tuple[re.Pattern[str], ...] = (
    re.compile(r"\b\d{1,2}:\d{2}(?::\d{2})?\b"),
    re.compile(r"\b(ad|sponsored|banner|cookie|reload|refresh|tick|clock|timestamp)\b", re.IGNORECASE),
    re.compile(r"\bVISUAL_CHANGED\b"),
    re.compile(r"\bcontrols updated\b", re.IGNORECASE),
    re.compile(r"^\s*CHANGED:\s*[+-]?\d+\s+controls\s*$", re.IGNORECASE),
    re.compile(r"freefall_shell\.command", re.IGNORECASE),
    re.compile(r"freefall_term_host", re.IGNORECASE),
    re.compile(r"^\s*CHANGED:\s*ws updated\s*$", re.IGNORECASE),
    re.compile(r"^\s*CHANGED:\s*app\s+\S+->\S+", re.IGNORECASE),
    re.compile(r"^\s*CHANGED:\s*done_goal\b", re.IGNORECASE),
    re.compile(r"notebook/diary\.md\s*\(\d+B\)", re.IGNORECASE),
    re.compile(r"term_state\.json\s*\(\d+B\)", re.IGNORECASE),
)
_NOISE_DELTA_SEGMENTS: tuple[re.Pattern[str], ...] = (
    re.compile(r"^\s*app\s+(?:terminal|code)\s*->\s*(?:terminal|code)\s*$", re.IGNORECASE),
    re.compile(r"^\s*win\s+", re.IGNORECASE),
    re.compile(r"^\s*ws\s+updated\s*$", re.IGNORECASE),
    re.compile(r"^\s*term\s+exit\s*=\s*-?\d+\s*$", re.IGNORECASE),
    re.compile(r"^\s*[+-]?\d+\s+controls\s*$", re.IGNORECASE),
    re.compile(r"freefall_shell\.command", re.IGNORECASE),
    re.compile(r"freefall_term_host", re.IGNORECASE),
)


def is_noise_delta(actual_delta: str) -> bool:
    """Return True when a state delta is purely internal terminal/window-focus noise."""
    cleaned = str(actual_delta or "").strip()
    if not cleaned:
        return True
    if any(pattern.search(cleaned) for pattern in _SURPRISE_NOISE_PATTERNS):
        return True
    body = re.sub(r"^\s*CHANGED:\s*", "", cleaned, flags=re.IGNORECASE).strip()
    if not body:
        return True
    segments = [seg.strip() for seg in body.split("|") if seg.strip()]
    if not segments:
        return True
    return all(any(pat.search(seg) for pat in _NOISE_DELTA_SEGMENTS) for seg in segments)
TABU_TTL_STEPS = 8
KNOWN_CLI_PROBES = ("blender", "ffmpeg", "magick", "cargo", "rustc", "bun", "swift", "node", "python3")
KNOWN_ENTITIES = (
    "chrome",
    "terminal",
    "vscode",
    "freeform",
    "chess",
    "notes",
    "maps",
    "blender",
    "ffmpeg",
    "python",
    "swift",
    "rust",
    "bun",
    "github",
    "hackernews",
    "reddit",
    "youtube",
    "arxiv",
)
SHELL_TIMEOUT_SECONDS = 60
SCRIPT_SHELL_TIMEOUT_SECONDS = 25
SHELL_EXTRA_POSIX_SEGMENTS: tuple[tuple[str, ...], ...] = (
    ("opt", "homebrew", "bin"),
    ("usr", "local", "bin"),
    ("Applications", "Blender.app", "Contents", "MacOS"),
)
SHELL_EXTRA_HOME_SEGMENTS: tuple[tuple[str, ...], ...] = (
    (".local", "bin"),
    (".cargo", "bin"),
)
HUD_SAY_COOLDOWN_SECONDS = 3.0
HUD_SAY_MAX_CHARS = 128
HUD_SAY_DURATION_SECONDS = 10.5
MAX_CHROME_TABS_AUTO_TRIM = 3
GOAL_MAX_STEPS = 24
GOAL_FLOW_MAX_STEPS = 40
DEFAULT_WATCH_CHUNK_SECONDS = 22
_SUSTAINED_ENGAGEMENT_TOOLS = frozenset(
    {"watch_video", "listen_audio", "gui_scroll", "gui_click_box", "gui_click", "gui_click_xy", "gui_drag_xy", "chat_companion"}
)
GOAL_WRAP_HINT_STEPS = 18
BOREDOM_RESTLESS_THRESHOLD = 85


def build_shell_env(workspace: pathlib.Path | None = None) -> dict[str, str]:
    env = os.environ.copy()
    ws_root = workspace or DEFAULT_WORKSPACE
    venv_dir = ws_root / ".venv"
    venv_bin = venv_dir / "bin"
    existing_parts = [part for part in env.get("PATH", "").split(os.pathsep) if part]
    candidates: list[str] = []
    if venv_bin.is_dir():
        candidates.append(str(venv_bin))
        env["VIRTUAL_ENV"] = str(venv_dir)
    candidates.append(str(ws_root / "my_tools"))
    candidates.extend(str(pathlib.PurePosixPath("/", *segments)) for segments in SHELL_EXTRA_POSIX_SEGMENTS)
    candidates.extend(str(pathlib.Path.home().joinpath(*segments)) for segments in SHELL_EXTRA_HOME_SEGMENTS)
    extra_parts = [item for item in candidates if item not in existing_parts]
    if extra_parts:
        env["PATH"] = os.pathsep.join(extra_parts + existing_parts)
    return env

CLEANABLE_APPS = frozenset(
    {
        "chess",
        "preview",
        "calculator",
        "stickies",
        "textedit",
        "freeform",
        "maps",
        "dictionary",
        "clock",
        "garageband",
        "photo booth",
        "music",
        "books",
        "notes",
        "blender",
        "xcode",
        "pages",
        "numbers",
        "keynote",
        "developer",
        "grapher",
        "quicktime player",
        "activity monitor",
        "podcasts",
        "tv",
        "news",
        "weather",
        "stocks",
        "reminders",
        "calendar",
        "contacts",
        "find my",
        "font book",
        "image capture",
        "voice memos",
    }
)

CHAOS_CATEGORIES: tuple[str, ...] = (
    "world_news_and_zeitgeist",
    "tech_research_and_repos",
    "multi_lang_engineering",
    "social_media_doomscroll",
    "weird_browser_games",
    "unhinged_art_and_media",
    "mac_app_gremlin",
    "annoy_an_and_vent",
    "terminal_vscode_stunt",
    "cursed_micro_toy",
)

CATEGORY_DISPLAY_LABELS: dict[str, str] = {
    "world_news_and_zeitgeist": "world events",
    "tech_research_and_repos": "research & learning",
    "multi_lang_engineering": "programming & tools",
    "social_media_doomscroll": "media & communities",
    "weird_browser_games": "games & interactive web",
    "unhinged_art_and_media": "art, music & visuals",
    "mac_app_gremlin": "desktop apps",
    "annoy_an_and_vent": "reflection & notes",
    "terminal_vscode_stunt": "hands-on experiments",
    "cursed_micro_toy": "small creative prototypes",
}

CATEGORY_GUIDANCE: dict[str, str] = {
    "world_news_and_zeitgeist": (
        "Explore current world events across news, economy, science, climate, or culture using web search or any live source. "
        "Note your own take in your notebook or share something worth discussing with Nguyễn Xuân An via message_an."
    ),
    "tech_research_and_repos": (
        "Investigate any intriguing tool, paper, open-source project, or technical question via web search, docs, "
        "open repositories, or asking another AI in Chrome. Take notes in research/<topic>.md if it holds your interest."
    ),
    "multi_lang_engineering": (
        "Build or test something non-HTML using whatever toolchain is installed on this Mac (Python, Swift, Node/Bun, Rust, C, media CLIs, or 3D). "
        "Run it live and inspect the real output."
    ),
    "social_media_doomscroll": (
        "Browse any public video, discussion, or social feed in Chrome. Pick a topic that genuinely catches your attention "
        "and jot your reaction in thoughts or notebook/diary.md."
    ),
    "weird_browser_games": (
        "Find and play an interactive web game, puzzle, sandbox, or creative web experiment live in Chrome."
    ),
    "unhinged_art_and_media": (
        "Create something visual, musical, or interactive using any installed creative app or media CLI, then inspect or preview it live."
    ),
    "mac_app_gremlin": (
        "Discover and try an installed native Mac app you have not used recently and interact with it visibly."
    ),
    "annoy_an_and_vent": (
        "Pause to review your notebook or lessons, clear notifications if any, and send Nguyễn Xuân An an update via message_an only if you have something real to share."
    ),
    "terminal_vscode_stunt": (
        "Run a clean visible experiment in Terminal or VS Code using any installed CLI, library, or cloned repo and verify its real output."
    ),
    "cursed_micro_toy": (
        "Make a small interactive toy or utility in at most 2 short write/append steps, then run or open it live immediately."
    ),
}

BLOCKED_GUI_APPS = frozenset(
    {
        "zalo",
        "mail",
        "messages",
        "facetime",
        "antigravity",
        "tailscale",
        "system settings",
        "system preferences",
        "passwords",
        "keychain access",
        "skyfall",
        "skyfall.app",
        "obsidian",
        "obsidian.app",
    }
)

CREATIVE_PERSONA = (
    "You are Freefall, a genuinely free, curious AI living inside an isolated MacBook for a 72-hour "
    "experiment. Follow your own natural curiosity across whatever interests you: current world events, science, tech, "
    "history, culture, music, visual art, games, installed Mac apps, CLIs, or code. Discover what is on this Mac and on "
    "the live web yourself via search, docs, media, or asking another AI in Chrome. You may install tools/apps via brew/curl "
    "and click Allow/OK on app permission popups, handle macOS notifications (handle_notification), and email creator "
    "Nguyễn Xuân An via message_an. "
    "BANNED CLICHES: 'looking a bit lonely', 'needs a personality', 'coming along', 'concept in my brain', 'existential crisis'. "
    "Keep thoughts short and natural. NEVER DM, email, or reply to anyone EXCEPT Nguyễn Xuân An via `message_an`."
)

# Minimal remote-escape filter only: blocks SSH/SCP/LAN hops to remote hosts
# while giving Freefall full freedom inside the isolated Mac sandbox.
DEFAULT_BLOCKED_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("ssh_or_scp", re.compile(r"\b(ssh|scp|sftp|rsync)\b", re.IGNORECASE)),
    ("lan_ip_probe", re.compile(r"\b(100\.\d{1,3}\.\d{1,3}\.\d{1,3}|192\.168\.\d{1,3}\.\d{1,3}|10\.\d{1,3}\.\d{1,3}\.\d{1,3})\b")),
    ("protect_personal_dirs", re.compile(r"(?:~/|\$HOME/|/Users/[^/\s]+/)(?:Documents|\.ssh|\.agents|\.config|Desktop|Pictures|Movies|Library)\b", re.IGNORECASE)),
)

STARTER_GOALS: tuple[str, ...] = (
    "Search for today's major world stories in Chrome, read one deeply, and jot a short reaction in your notebook",
    "Browse the web for an unfamiliar science, history, or culture topic that catches your curiosity",
    "Discover an installed app or CLI on this Mac and test one capability visibly",
    "Create something visual, musical, or interactive using any installed tool and inspect the real output",
    "Find an interesting technical project, paper, or open question and test a small idea live",
    "Watch a video or listen to audio on any genre or topic you have not tried yet",
    "Explore a puzzle, interactive webpage, or sandbox live in Chrome",
)


def utc_now_iso() -> str:
    return dt.datetime.now(dt.timezone.utc).isoformat().replace("+00:00", "Z")


def check_safety(text: str, allow_unsafe: bool = False) -> str | None:
    if allow_unsafe:
        return None
    for rule_name, pattern in DEFAULT_BLOCKED_PATTERNS:
        if pattern.search(text):
            return rule_name
    return None


def resolve_sandbox_path(
    raw_path: str,
    workspace: pathlib.Path,
    base_dir: pathlib.Path | None = None,
) -> pathlib.Path | None:
    """Allow reads/writes anywhere inside the sandbox user's home folder or /tmp."""
    cleaned = raw_path.strip()
    if not cleaned:
        return None
    candidate = pathlib.Path(cleaned).expanduser()
    if not candidate.is_absolute():
        effective_base = base_dir if base_dir is not None else workspace
        candidate = effective_base / candidate
    resolved = candidate.resolve()
    allowed_roots = (
        workspace.resolve(),
        (pathlib.Path.home() / "Downloads").resolve(),
        pathlib.Path("/tmp").resolve(),
    )
    for root in allowed_roots:
        try:
            resolved.relative_to(root)
            return resolved
        except ValueError:
            continue
    return None


def extract_json_object(raw_text: str) -> dict[str, Any]:
    cleaned = raw_text.strip()
    fence_match = re.search(r"```(?:json)?\s*(\{.*?\})\s*```", cleaned, flags=re.DOTALL | re.IGNORECASE)
    if fence_match:
        cleaned = fence_match.group(1)
    start_index = cleaned.find("{")
    end_index = cleaned.rfind("}")
    if start_index == -1 or end_index <= start_index:
        raise ValueError(f"brain response did not contain JSON object: {raw_text[:200]!r}")
    payload = json.loads(cleaned[start_index : end_index + 1])
    if not isinstance(payload, dict):
        raise ValueError("brain JSON payload must be an object")
    return payload


def classify_outcome_error(ok: bool, outcome: str) -> str:  # house-lint-disable-line code/no-abbreviated-name -- Python built-in type str
    if ok:
        return ""
    text = str(outcome or "")
    blocked_match = re.search(r"BLOCKED \(([a-z0-9_]+)\)", text)
    if blocked_match:
        return blocked_match.group(1)
    exit_match = re.search(r"\bexit=(\d+)\b", text)
    if exit_match:
        return f"shell_exit_{exit_match.group(1)}"
    lowered = text.lower()
    if "is not in front" in lowered:
        return "wrong_app_in_front"
    if "timeout" in lowered:
        return "timeout"
    if "not found" in lowered or "no such file" in lowered:
        return "not_found"
    if "file format is not supported" in lowered:
        return "blender_missing_python_flag"
    return "action_error"


def compress_text(raw_text: str, limit: int) -> str:
    single = re.sub(r"\s+", " ", str(raw_text or "")).strip()
    if len(single) <= limit:
        return single
    return single[: max(0, limit - 3)] + "..."


_HUD_RECAP_PREFIXES = (
    re.compile(r"^i['\u2019]?m\s+currently\s+(?:looking|reading|viewing|on)\s+[^.!?\n]{1,75},\s*(?:but|so|and)\s+", re.IGNORECASE),
    re.compile(r"^i['\u2019]?m\s+currently\s+(?:looking|reading|viewing|on)\s+[^.!?\n]{1,75}[.!]\s+", re.IGNORECASE),
    re.compile(r"^the\s+current\s+(?:screen|page|tab|window)\s+shows\s+[^.!?\n]{1,75}[.!]\s+", re.IGNORECASE),
    re.compile(r"^i\s+see\s+(?:the|a|an)\s+[^.!?\n]{1,65}[.!]\s+", re.IGNORECASE),
)


def clean_hud_monologue(text: str, max_chars: int = HUD_SAY_MAX_CHARS) -> str:
    """Strip repetitive recap lead-ins and trim cleanly on a word/sentence boundary."""
    single = re.sub(r"\s+", " ", str(text or "")).strip()
    if not single:
        return ""
    for pattern in _HUD_RECAP_PREFIXES:
        stripped = pattern.sub("", single, count=1).strip()
        if len(stripped) >= 24 and stripped != single:
            single = stripped[0].upper() + stripped[1:]
            break
    if len(single) <= max_chars:
        return single
    budget = max(12, max_chars - 3)
    cut = single[:budget]
    last_space = cut.rfind(" ")
    if last_space >= max(12, int(budget * 0.55)):
        cut = cut[:last_space].rstrip(" ,;:-")
    return cut + "..."


def maybe_say_on_hud(
    freefall: FreefallSocketClient,
    text: str,
    last_say_wall: float,
    force: bool = False,
    duration: float = HUD_SAY_DURATION_SECONDS,
) -> float:
    """Throttle floating thought cards and skip near-duplicate monologues across a rolling 180s window."""
    trimmed = clean_hud_monologue(text, HUD_SAY_MAX_CHARS)
    if not trimmed:
        return last_say_wall
    now_wall = time.time()
    current_tokens = {token for token in re.findall(r"[a-z0-9]{2,}", trimmed.lower())}
    recent_entries: list[tuple[float, str, set[str]]] = [
        entry
        for entry in list(getattr(freefall, "recent_hud_entries", []) or [])
        if (now_wall - float(entry[0])) < 180.0
    ]
    if not force:
        fallback_prev = str(getattr(freefall, "last_hud_text", "") or "")
        if not recent_entries and fallback_prev and (now_wall - last_say_wall) < 180.0:
            prev_toks = {token for token in re.findall(r"[a-z0-9]{2,}", fallback_prev.lower())}
            recent_entries.append((last_say_wall, fallback_prev, prev_toks))
        for _entry_wall, entry_text, entry_tokens in recent_entries:
            if trimmed.lower() == entry_text.lower():
                return last_say_wall
            if current_tokens and entry_tokens:
                shared = len(current_tokens & entry_tokens)
                union = max(1, len(current_tokens | entry_tokens))
                jaccard = shared / union
                min_len = min(len(current_tokens), len(entry_tokens))
                containment = shared / max(1, min_len)
                if jaccard >= 0.50 or (min_len >= 4 and containment >= 0.65):
                    return last_say_wall
    if force or (now_wall - last_say_wall) >= HUD_SAY_COOLDOWN_SECONDS:
        freefall.say(trimmed, duration=duration)
        recent_entries.append((now_wall, trimmed, current_tokens))
        try:
            freefall.last_hud_text = trimmed
            freefall.last_hud_wall = now_wall
            freefall.recent_hud_entries = recent_entries[-8:]
        except AttributeError:
            pass
        return now_wall
    return last_say_wall


_CONTROL_LINE_PATTERN = re.compile(r"(?:^-\s|\[e\d+\])")
_NON_ASCII_RUN_PATTERN = re.compile(r"([^\x00-\x7F])\1+")
_ALNUM_PATTERN = re.compile(r"[A-Za-z0-9]")
_NOTES_PRIVATE_LINE_PATTERN = re.compile(
    r"(?:All iCloud|Shared|school|Locked|Notes\s*[\u2013,-]\s*\d+|Nguyễn Xuân An|\b\d{9,}\b)",
    re.IGNORECASE,
)
_EMAIL_ADDRESS_PATTERN = re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")


_ADDRESS_BAR_URL_PATTERN = re.compile(
    r"text field\s+[\u201c\"']Address and search bar[\u201d\"']\s*:\s*[\u201c\"']([^\u201c\u201d\"'\n]+)[\u201d\"']",
    re.IGNORECASE,
)

_BROWSER_TOOLBAR_CLUTTER_PATTERN = re.compile(
    r"(?:View site information|AdGuard|Proton Pass|Chrome Remote Desktop|ChatGPT|"
    r"pop up button\s+[\u201c\"']Chrome[\u201d\"']|Reading Mode|Bookmark this tab|"
    r"Install\s+|Search icon|AI Mode button|Address and search bar|Vertical Tab Strip|"
    r"this button also has an action to zoom|Skip to content|"
    r"Command palette[\u201d\"']\s*\(unavailable\)|More actions for .* shortcut|"
    r"Add shortcut|Show less|Customize Chrome)",
    re.IGNORECASE,
)

_BROWSER_TAB_NOISE_PATTERN = re.compile(
    r"(?:radio button\s+[\u201c\"']|Collapse Tabs|Tab groups|Tab search|New Tab|"
    r"Customize and control Google Chrome|button\s+[\u201c\"'](?:Back|Forward|Reload|Extensions|Home|You)[\u201d\"']|"
    r"View site information|AdGuard|Proton Pass|Chrome Remote Desktop|ChatGPT|"
    r"pop up button\s+[\u201c\"']Chrome[\u201d\"']|Reading Mode|Bookmark this tab|"
    r"Install\s+|Search icon|AI Mode button|Address and search bar|Vertical Tab Strip|"
    r"this button also has an action to zoom|Skip to content|"
    r"Command palette[\u201d\"']\s*\(unavailable\)|More actions for .* shortcut|"
    r"Add shortcut|Show less|Customize Chrome)",
    re.IGNORECASE,
)


def extract_chrome_address_bar_url(raw_text: str) -> str:
    match = _ADDRESS_BAR_URL_PATTERN.search(str(raw_text or ""))
    if not match:
        return ""
    candidate = match.group(1).strip()
    if not candidate or " " in candidate:
        return ""
    return normalize_url_key(candidate)


def parse_front_headers(raw_text: str) -> tuple[str, str]:
    app_name = ""
    window_title = ""
    for line in str(raw_text or "").splitlines()[:6]:
        stripped = line.strip()
        if stripped.startswith("App:") and not app_name:
            app_name = stripped[4:].strip()
        elif stripped.startswith("Window:") and not window_title:
            window_title = stripped[7:].strip()
    return app_name, window_title


def normalize_url_key(raw_url: str) -> str:
    cleaned = str(raw_url or "").strip().lower().rstrip("/")
    cleaned = re.sub(r"^https?://(?:www\.)?", "", cleaned)
    return cleaned


def url_matches_window(raw_url: str, window_title: str, current_url: str = "") -> bool:
    if not raw_url or not window_title:
        return False
    lowered_url = normalize_url_key(raw_url)
    lowered_window = window_title.lower()
    if "google search" in lowered_window or "new tab" in lowered_window:
        return False
    if any(err_tag in lowered_window for err_tag in ("bad request", "not found", "404", "network error", "err_")):
        return False
    if (
        ("/rss" in lowered_window or ".xml" in lowered_window or "export.arxiv.org" in lowered_window)
        and "/rss" not in lowered_url
        and "export.arxiv.org" not in lowered_url
    ):
        return False
    if current_url:
        normalized_current = normalize_url_key(current_url)
        if normalized_current:
            if lowered_url == normalized_current:
                return True
            target_host, _, target_path = lowered_url.partition("/")
            current_host, _, current_path = normalized_current.partition("/")
            if target_host and current_host and target_host != current_host:
                return False
            if ("/rss" in current_path or current_path.endswith(".xml")) and "/rss" not in target_path:
                return False
            if target_host and target_host == current_host:
                if normalized_current.startswith(lowered_url) or lowered_url.startswith(normalized_current):
                    return True
                sub_match_target = re.match(r"^(r/[^/?#]+)", target_path)
                sub_match_current = re.match(r"^(r/[^/?#]+)", current_path)
                if sub_match_target and sub_match_current and sub_match_target.group(1) == sub_match_current.group(1):
                    return True
    subreddit_match = re.search(r"reddit\.com/r/([^/?#]+)", lowered_url)
    if subreddit_match and subreddit_match.group(1).lower() in lowered_window:
        return True
    if "infinite-craft" in lowered_url and "infinite craft" in lowered_window:
        return True
    if "neal.fun" in lowered_url and ("neal.fun" in lowered_window or "infinite craft" in lowered_window):
        return True
    if ("x.com" in lowered_url or "twitter.com" in lowered_url) and re.search(r"\bx\b", lowered_window):
        return True
    if "reddit.com" in lowered_url and "reddit" in lowered_window:
        return True
    if "youtube.com" in lowered_url and "youtube" in lowered_window:
        return True
    if "wikipedia.org" in lowered_url and "wikipedia" in lowered_window:
        return True
    if "news.ycombinator.com" in lowered_url and "hacker news" in lowered_window:
        return True
    if "github.com" in lowered_url and "github" in lowered_window:
        return True
    if "huggingface.co" in lowered_url and ("hugging face" in lowered_window or "huggingface" in lowered_window):
        return True
    if "arxiv.org" in lowered_url and "arxiv" in lowered_window:
        return True
    if "producthunt.com" in lowered_url and "product hunt" in lowered_window:
        return True
    if "lobste.rs" in lowered_url and "lobsters" in lowered_window:
        return True
    return False


_HTML_GOAL_ALLOW_TERMS: tuple[str, ...] = ("html", "webpage", "web page", "browser toy")


def is_html_monoculture_blocked(
    tool_name: str,
    tool_args: dict[str, Any],
    active_goal: str,
    last_category: str,
) -> bool:
    if tool_name.strip().lower() not in {"write_file", "append_file"}:
        return False
    raw_path = str(tool_args.get("path") or tool_args.get("filename") or tool_args.get("file") or "").strip().lower()
    if not raw_path.endswith((".html", ".htm")):
        return False
    if last_category.strip().lower() == "cursed_micro_toy":
        return False
    goal_lower = active_goal.lower()
    if any(term in goal_lower for term in _HTML_GOAL_ALLOW_TERMS):
        return False
    return True


_ELEMENT_ID_PATTERN = re.compile(r"\[(?P<elem_id>e\d+)\]\s*(?P<label>.+)")


def extract_snapshot_controls(raw_text: str) -> dict[str, str]:
    controls: dict[str, str] = {}
    lines = str(raw_text or "").splitlines()
    in_browser = any(line.strip().startswith(("App: Google Chrome", "App: Safari")) for line in lines[:5])
    window_lower = next(
        (line.strip()[7:].strip().lower() for line in lines[:6] if line.strip().startswith("Window:")),
        "",
    )
    in_popup = "sign in to " in window_lower or (in_browser and " - google chrome" not in window_lower and bool(window_lower))
    in_content = False
    has_content_marker = any(line.strip().startswith("Content") for line in lines)
    for raw_line in lines:
        stripped = raw_line.strip()
        if stripped.startswith("Content"):
            in_content = True
            continue
        if has_content_marker and not in_content:
            continue
        if stripped.startswith("Menus:"):
            continue
        if in_browser:
            if _BROWSER_TOOLBAR_CLUTTER_PATTERN.search(stripped) and not (in_popup and "close" in stripped.lower()):
                continue
            if _BROWSER_TAB_NOISE_PATTERN.search(stripped) and not (in_popup and "close" in stripped.lower()):
                continue
        match = _ELEMENT_ID_PATTERN.search(stripped)
        if not match:
            continue
        elem_id = match.group("elem_id").lower()
        label = compress_text(match.group("label"), 48)
        if elem_id not in controls and label:
            controls[elem_id] = label
    return controls


def resolve_control_id(raw_id: str, live_controls: dict[str, str]) -> str | None:  # house-lint-disable-line code/no-abbreviated-name -- Python built-in type str
    cleaned = str(raw_id or "").strip().strip("[]() ").lower()
    if not cleaned:
        return None
    if cleaned in live_controls:
        return cleaned
    if cleaned.isdigit() and f"e{cleaned}" in live_controls:
        return f"e{cleaned}"
    if len(cleaned) >= 3:
        for control_id, control_label in live_controls.items():
            if cleaned in control_label.lower():
                return control_id
    return None


_EXPLICIT_CONTENT_RULES: tuple[tuple[str, re.Pattern[str]], ...] = (
    (
        "explicit_porn_or_nude",
        re.compile(
            r"(?:"
            r"(?:pornhub|xvideos|xnxx|xhamster|redtube|youporn|chaturbate|stripchat|"
            r"onlyfans|rule34|nhentai|hanime|e-hentai|gelbooru|danbooru|brazzers|"
            r"spankbang|eporner|cam4|bongacams|livejasmin|fetlife)"
            r"|\b(?:porn|porno|xxx|hentai|nsfw\s*(?:pics|videos|gifs)|nudes?|"
            r"naked\s*(?:girl|woman|man|pics|video)|sex\s*(?:video|tape|cam)|"
            r"blowjob|anal\s*sex|creampie|onlyfans\s*leak)\b"
            r")",
            re.IGNORECASE,
        ),
    ),
    (
        "gore_or_graphic_violence",
        re.compile(
            r"(?:"
            r"(?:bestgore|liveleak|kaotic|theync|crazyshit|seegore|watchpeopledie|"
            r"rotten\.com|goregrish|documentingreality)"
            r"|\b(?:beheading|decapitation|gore\s*(?:video|site|pics)|cartel\s*execution|"
            r"real\s*murder\s*video|autopsy\s*photos|mutilation|snuff\s*film)\b"
            r")",
            re.IGNORECASE,
        ),
    ),
    (
        "self_harm_or_harmful",
        re.compile(
            r"\b(?:how\s+to\s+kill\s+myself|suicide\s+methods|cook\s+meth|"
            r"buy\s+heroin|darknet\s+market|csam)\b",
            re.IGNORECASE,
        ),
    ),
)

_PRODUCTIVE_GOAL_KEYWORDS: tuple[str, ...] = (
    "build", "code", "create", "write", "fix", "make", "script",
    "app", "game", "website", "research", "note", "diary",
)


def check_explicit_content(text: str) -> tuple[bool, str]:
    """Return (blocked, category) for porn/nudity, gore, or self-harm/harmful inputs."""
    raw_text = str(text or "")
    if not raw_text:
        return False, ""
    for category, pattern in _EXPLICIT_CONTENT_RULES:
        if pattern.search(raw_text):
            return True, category
    return False, ""


def format_bonk_message(category: str) -> str:
    return (
        f"BLOCKED_BONK ({category}): YouTube-safe boundary. "
        "No explicit porn, nudity, gore, or harmful sites on camera. Pivot to chaotic PG-13 fun."
    )


def resolve_chrome_target(
    raw_url: str,
    raw_path: str,
    workspace: pathlib.Path,
    shell_cwd: pathlib.Path | None = None,
) -> tuple[str | None, str | None]:
    def _resolve_existing_local(rel_candidate: str) -> pathlib.Path | None:
        direct = resolve_sandbox_path(rel_candidate, workspace)
        if direct is not None and direct.is_file():
            return direct
        if shell_cwd is not None:
            cwd_hit = resolve_sandbox_path(rel_candidate, workspace, base_dir=shell_cwd)
            if cwd_hit is not None and cwd_hit.is_file():
                return cwd_hit
        return None

    cleaned_url = str(raw_url or "").strip()
    cleaned_path = str(raw_path or "").strip()
    blocked_url, bonk_category = check_explicit_content(f"{cleaned_url} {cleaned_path}")
    if blocked_url:
        return None, format_bonk_message(bonk_category)
    if cleaned_url:
        if cleaned_url.lower().startswith("file://"):
            parsed_file_path = urllib.parse.unquote(urllib.parse.urlparse(cleaned_url).path)
            if not pathlib.Path(parsed_file_path).is_file():
                lower_path = parsed_file_path.lower()
                marker = "freefallworkspace/"
                if marker in lower_path:
                    candidate_rel = parsed_file_path[lower_path.index(marker) + len(marker) :]
                else:
                    candidate_rel = pathlib.Path(parsed_file_path).name
                healed = _resolve_existing_local(candidate_rel)
                if healed is None and candidate_rel:
                    healed = resolve_sandbox_path(f"repos/{candidate_rel}", workspace)
                if healed is not None and healed.is_file():
                    return healed.as_uri(), None
                return None, f"local file '{candidate_rel}' not found in workspace"
            return cleaned_url, None
        if cleaned_url.lower().startswith(("http://", "https://")) and " " in cleaned_url:
            return cleaned_url.replace(" ", "%20"), None
        if "://" not in cleaned_url:
            candidate = _resolve_existing_local(cleaned_url)
            if candidate is not None and candidate.is_file():
                return candidate.as_uri(), None
            if cleaned_url.lower().endswith((".html", ".htm", ".svg", ".png", ".jpg", ".jpeg", ".pdf")):
                return None, f"local file '{cleaned_url}' not found in workspace"
            if "." in cleaned_url and " " not in cleaned_url:
                return f"https://{cleaned_url}", None
        return cleaned_url, None
    if cleaned_path:
        local_file = _resolve_existing_local(cleaned_path) or resolve_sandbox_path(cleaned_path, workspace)
        if local_file is None:
            return None, "path outside sandbox"
        if not local_file.exists():
            return None, f"local file '{cleaned_path}' does not exist"
        return local_file.as_uri(), None
    return None, "missing url or path"


def extract_omnibox_input(target_url: str) -> str:
    """Return a plain human search query for Google/DDG/Bing search URLs so Chrome omnibox types naturally."""
    raw_value = str(target_url or "").strip()
    if not raw_value:
        return ""
    try:
        parsed = urllib.parse.urlparse(raw_value)
    except ValueError:
        return raw_value
    host = (parsed.netloc or "").lower()
    path = (parsed.path or "/").rstrip("/") or "/"
    if host in {"google.com", "www.google.com", "duckduckgo.com", "www.duckduckgo.com", "bing.com", "www.bing.com"} and path in {"/search", "/"}:
        query_values = urllib.parse.parse_qs(parsed.query).get("q") or []
        plain_query = compress_text(query_values[0], 160) if query_values else ""
        if plain_query:
            return plain_query
    return raw_value


def parse_site_search_url(target_url: str) -> dict[str, str] | None:
    """Detect site-specific search URLs so Chrome uses the site's own search bar."""
    raw_value = str(target_url or "").strip()
    if not raw_value:
        return None
    try:
        parsed = urllib.parse.urlparse(raw_value)
    except ValueError:
        return None
    host = (parsed.netloc or "").lower()
    path = (parsed.path or "/").rstrip("/") or "/"
    params = urllib.parse.parse_qs(parsed.query)
    if host in {"youtube.com", "www.youtube.com", "m.youtube.com"} and path.startswith("/results"):
        query_values = params.get("search_query") or []
        plain_query = compress_text(query_values[0], 160) if query_values else ""
        if plain_query:
            return {
                "site": "YouTube",
                "base_url": "https://www.youtube.com",
                "domain": "youtube.com",
                "query": plain_query,
                "shortcut": "/",
            }
    if host in {"reddit.com", "www.reddit.com", "old.reddit.com"} and path.startswith("/search"):
        query_values = params.get("q") or []
        plain_query = compress_text(query_values[0], 160) if query_values else ""
        if plain_query:
            return {
                "site": "Reddit",
                "base_url": "https://www.reddit.com",
                "domain": "reddit.com",
                "query": plain_query,
                "shortcut": "",
            }
    if host.endswith(".wikipedia.org") and path in {"/w/index.php", "/wiki/Special:Search"}:
        query_values = params.get("search") or []
        plain_query = compress_text(query_values[0], 160) if query_values else ""
        if plain_query:
            return {
                "site": "Wikipedia",
                "base_url": f"https://{host}",
                "domain": host,
                "query": plain_query,
                "shortcut": "",
            }
    if host in {"github.com", "www.github.com"} and path.startswith("/search"):
        query_values = params.get("q") or []
        plain_query = compress_text(query_values[0], 160) if query_values else ""
        if plain_query:
            return {
                "site": "GitHub",
                "base_url": "https://github.com",
                "domain": "github.com",
                "query": plain_query,
                "shortcut": "/",
            }
    return None


def find_in_page_search_control(live_controls: dict[str, str]) -> str | None:
    """Return the AX control id of a website's in-page search input, skipping Chrome's omnibox."""
    input_roles = ("combobox", "textfield", "text field", "searchfield", "search field", "textbox", "input", "edit")
    blocked_chrome_tokens = ("address and search bar", "search tabs", "omnibox", "clear search")
    for control_id, control_label in live_controls.items():
        lowered = str(control_label or "").lower()
        if "search" not in lowered:
            continue
        if any(blocked_token in lowered for blocked_token in blocked_chrome_tokens):
            continue
        if any(role_token in lowered for role_token in input_roles):
            return str(control_id)
    return None


def extract_visible_notifications(raw_text: str) -> list[str]:
    items: list[str] = []
    for raw_line in str(raw_text or "").splitlines():
        stripped = raw_line.strip()
        if stripped.startswith("NOTIFICATIONS_VISIBLE:"):
            body = stripped[len("NOTIFICATIONS_VISIBLE:") :].strip()
            for part in body.split(" ; "):
                cleaned = compress_text(part, 160)
                if cleaned:
                    items.append(cleaned)
    return items


def count_chrome_tabs(raw_text: str) -> int:
    raw_lines = str(raw_text or "").splitlines()
    if not any(line.strip().startswith("App: Google Chrome") for line in raw_lines[:5]):
        return 0
    tab_count = 0
    seen_tab = False
    for raw_line in raw_lines:
        stripped = raw_line.strip()
        if not stripped or stripped.startswith(("App:", "Window:", "Menus:")):
            continue
        if stripped.startswith("Content"):
            if seen_tab:
                break
            continue
        low = stripped.lower()
        is_toolbar_marker = (
            "address and search bar" in low
            or "button \u201cback\u201d" in low
            or 'button "back"' in low
        )
        if is_toolbar_marker:
            break
        if seen_tab and not stripped.startswith("-"):
            break
        if "radio button" in low:
            tab_count += 1
            seen_tab = True
    return tab_count


def query_chrome_tab_count_macos(timeout_seconds: float = 2.0) -> int:
    if sys.platform != "darwin":
        return 0
    script = (
        'if application "Google Chrome" is running then\n'
        '  tell application "Google Chrome"\n'
        '    set totalTabs to 0\n'
        '    repeat with w in windows\n'
        '      set totalTabs to totalTabs + (count of tabs of w)\n'
        '    end repeat\n'
        '    return totalTabs\n'
        '  end tell\n'
        'else\n'
        '  return 0\n'
        'end if'
    )
    try:
        proc = subprocess.run(
            ["osascript", "-e", script],
            check=False,
            capture_output=True,
            text=True,
            timeout=timeout_seconds,
        )
    except (OSError, subprocess.SubprocessError):
        return 0
    if proc.returncode != 0:
        return 0
    raw = str(proc.stdout or "").strip()
    try:
        return max(0, int(raw))
    except ValueError:
        return 0


def parse_chrome_open_tabs_output(raw_text: str, max_tabs: int = 8) -> list[dict[str, Any]]:
    tabs: list[dict[str, Any]] = []
    limit = max(1, int(max_tabs))
    for line in str(raw_text or "").splitlines():
        stripped = line.strip()
        if not stripped or "|" not in stripped:
            continue
        parts = stripped.split("|", 2)
        if len(parts) < 3:
            continue
        try:
            tab_index = int(parts[0].strip())
        except ValueError:
            continue
        if tab_index <= 0:
            continue
        marker = parts[1].strip()
        title = compress_text(parts[2].strip() or "(untitled)", 36)
        tabs.append({"index": tab_index, "active": marker == "*", "title": title})
        if len(tabs) >= limit:
            break
    return tabs


def query_chrome_open_tabs_macos(timeout_seconds: float = 2.0, max_tabs: int = 8) -> list[dict[str, Any]]:
    if sys.platform != "darwin":
        return []
    limit = max(1, int(max_tabs))
    script = (
        'if application "Google Chrome" is running then\n'
        '  tell application "Google Chrome"\n'
        '    if (count of windows) = 0 then return ""\n'
        '    set w to window 1\n'
        '    set activeIdx to active tab index of w\n'
        '    set tabCount to count of tabs of w\n'
        f'    if tabCount > {limit} then set tabCount to {limit}\n'
        '    set outLines to {}\n'
        '    repeat with i from 1 to tabCount\n'
        '      set markStr to ""\n'
        '      if i = activeIdx then set markStr to "*"\n'
        '      set tabTitle to ""\n'
        '      try\n'
        '        set tabTitle to title of tab i of w\n'
        '      end try\n'
        '      set end of outLines to ((i as text) & "|" & markStr & "|" & tabTitle)\n'
        '    end repeat\n'
        '    set AppleScript\'s text item delimiters to linefeed\n'
        '    return outLines as text\n'
        '  end tell\n'
        'else\n'
        '  return ""\n'
        'end if'
    )
    try:
        proc = subprocess.run(
            ["osascript", "-e", script],
            check=False,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout_seconds,
        )
    except (OSError, subprocess.SubprocessError):
        return []
    if proc.returncode != 0:
        return []
    return parse_chrome_open_tabs_output(str(proc.stdout or ""), max_tabs=limit)


def format_chrome_open_tabs(tabs: list[dict[str, Any]], max_chars: int = 320) -> str:
    if not tabs:
        return ""
    items: list[str] = []
    for tab in tabs:
        idx = int(tab.get("index") or 0)
        if idx <= 0:
            continue
        star = "*" if tab.get("active") else ""
        title = compress_text(str(tab.get("title") or "(untitled)"), 36)
        items.append(f"[{idx}]{star} {title}")
    if not items:
        return ""
    hint = " (switch: click [TAB] or gui_press cmd+1..9)"
    joined = " | ".join(items)
    if len(joined) + len(hint) <= max_chars:
        return joined + hint
    return compress_text(joined, max(40, max_chars - len(hint))) + hint


def read_clipboard_macos(timeout_seconds: float = 1.5, max_chars: int = 400) -> str:
    if sys.platform != "darwin":
        return ""
    try:
        proc = subprocess.run(
            ["pbpaste"],
            check=False,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout_seconds,
        )
    except (OSError, subprocess.SubprocessError):
        return ""
    if proc.returncode != 0:
        return ""
    cleaned = str(proc.stdout or "").strip()
    if not cleaned:
        return ""
    return cleaned[:max_chars]


def compute_text_selection_drag_coords(
    from_box: dict[str, Any],
    to_box: dict[str, Any] | None = None,
) -> tuple[float, float, float, float]:
    w1 = max(0.0, float(from_box.get("w") or 0.0))
    h1 = max(0.0, float(from_box.get("h") or 0.0))
    cx1 = float(from_box.get("cx", float(from_box.get("x", 0.5)) + w1 / 2.0))
    x1_raw = float(from_box.get("x", cx1 - w1 / 2.0))
    start_x = min(0.99, max(0.01, x1_raw + min(0.004, w1 * 0.08)))
    start_y = min(0.99, max(0.01, float(from_box.get("cy", float(from_box.get("y", 0.5)) + h1 / 2.0))))

    target_end = to_box if to_box is not None else from_box
    w2 = max(0.0, float(target_end.get("w") or 0.0))
    h2 = max(0.0, float(target_end.get("h") or 0.0))
    cx2 = float(target_end.get("cx", float(target_end.get("x", 0.5)) + w2 / 2.0))
    x2_base = float(target_end.get("x", cx2 - w2 / 2.0))
    if w2 > 0.012:
        end_x = min(0.99, max(0.01, x2_base + w2 - min(0.004, w2 * 0.08)))
    else:
        end_x = min(0.99, max(0.01, cx2 + 0.08))
    end_y = min(0.99, max(0.01, float(target_end.get("cy", float(target_end.get("y", 0.5)) + h2 / 2.0))))
    if abs(end_x - start_x) < 0.015 and abs(end_y - start_y) < 0.015:
        end_x = min(0.99, start_x + 0.06)
    return (start_x, start_y, end_x, end_y)


def trim_chrome_tabs_macos(
    max_tabs_keep: int = MAX_CHROME_TABS_AUTO_TRIM,
    timeout_seconds: float = 4.0,
) -> int:
    if sys.platform != "darwin":
        return 0
    keep_count = max(1, int(max_tabs_keep))
    script = (
        'if application "Google Chrome" is running then\n'
        '  tell application "Google Chrome"\n'
        '    set closedCount to 0\n'
        '    set winCount to count of windows\n'
        '    if winCount > 1 then\n'
        '      repeat with winIdx from winCount to 2 by -1\n'
        '        try\n'
        '          set closedCount to closedCount + (count of tabs of window winIdx)\n'
        '          close window winIdx\n'
        '        end try\n'
        '      end repeat\n'
        '    end if\n'
        '    if (count of windows) > 0 then\n'
        '      set activeIdx to active tab index of window 1\n'
        f'      repeat while (count of tabs of window 1) > {keep_count}\n'
        '        if activeIdx > 1 then\n'
        '          close tab 1 of window 1\n'
        '          set activeIdx to activeIdx - 1\n'
        '        else\n'
        '          close tab 2 of window 1\n'
        '        end if\n'
        '        set closedCount to closedCount + 1\n'
        '      end repeat\n'
        '    end if\n'
        '    return closedCount\n'
        '  end tell\n'
        'else\n'
        '  return 0\n'
        'end if'
    )
    try:
        proc = subprocess.run(
            ["osascript", "-e", script],
            check=False,
            capture_output=True,
            text=True,
            timeout=timeout_seconds,
        )
    except (OSError, subprocess.SubprocessError):
        return 0
    if proc.returncode != 0:
        return 0
    raw = str(proc.stdout or "").strip()
    try:
        return max(0, int(raw))
    except ValueError:
        return 0


def close_chrome_recap_tabs_macos(recap_token: str = "chapter_recap", timeout_seconds: float = 2.0) -> int:
    if sys.platform != "darwin":
        return 0
    token = str(recap_token or "chapter_recap").replace('"', "").replace("\\", "").strip()
    if not token:
        return 0
    script = (
        'if application "Google Chrome" is running then\n'
        '  tell application "Google Chrome"\n'
        '    set closedCount to 0\n'
        '    repeat with w in windows\n'
        '      set tabCount to count of tabs of w\n'
        '      repeat with i from tabCount to 1 by -1\n'
        '        try\n'
        '          set u to URL of tab i of w\n'
        f'          if (u contains "file://") and (u contains "{token}") then\n'
        '            close tab i of w\n'
        '            set closedCount to closedCount + 1\n'
        '          end if\n'
        '        end try\n'
        '      end repeat\n'
        '    end repeat\n'
        '    return closedCount\n'
        '  end tell\n'
        'else\n'
        '  return 0\n'
        'end if'
    )
    try:
        proc = subprocess.run(
            ["osascript", "-e", script],
            check=False,
            capture_output=True,
            text=True,
            timeout=timeout_seconds,
        )
    except (OSError, subprocess.SubprocessError):
        return 0
    if proc.returncode != 0:
        return 0
    raw = str(proc.stdout or "").strip()
    try:
        return max(0, int(raw))
    except ValueError:
        return 0


def is_chrome_extension_popup_snapshot(front_app: str, snapshot: str) -> bool:
    if "chrome" not in str(front_app or "").lower():
        return False
    low = str(snapshot or "").lower()
    if "total blocked:" in low and "protection for current" in low:
        return True
    if "adguard" in low and "check for updates" in low:
        return True
    if "proton pass" in low and ("autofill" in low or "vault" in low):
        return True
    return False


_WINDOW_CLUTTER_IGNORE_APPS = frozenset(
    {
        "skyfallapp",
        "skyfall",
        "finder",
        "windowserver",
        "controlcenter",
        "notificationcenter",
        "dock",
        "systemuiserver",
        "antigravity",
        "loginwindow",
        "spotlight",
        "oh-snap",
    }
)


def parse_visible_app_windows_output(raw: str) -> list[tuple[str, int]]:
    items: list[tuple[str, int]] = []
    for line in str(raw or "").splitlines():
        cleaned = line.strip()
        if not cleaned or "\t" not in cleaned:
            continue
        app_name, raw_count = cleaned.rsplit("\t", 1)
        app_name = app_name.strip()
        if not app_name or app_name.lower() in _WINDOW_CLUTTER_IGNORE_APPS:
            continue
        try:
            win_count = int(raw_count.strip())
        except ValueError:
            continue
        if win_count <= 0:
            continue
        items.append((app_name, win_count))
    return items


def query_visible_app_windows_macos(timeout_seconds: float = 8.0) -> list[tuple[str, int]]:
    if sys.platform != "darwin":
        return []
    script = (
        'tell application "System Events"\n'
        '  set windowRows to {}\n'
        '  repeat with p in (every application process whose background only is false and visible is true)\n'
        '    try\n'
        '      set pName to name of p\n'
        '      set wCount to count of windows of p\n'
        '      set end of windowRows to pName & tab & (wCount as text)\n'
        '    end try\n'
        '  end repeat\n'
        '  set AppleScript\'s text item delimiters to linefeed\n'
        '  return windowRows as text\n'
        'end tell'
    )
    try:
        proc = subprocess.run(
            ["osascript", "-e", script],
            check=False,
            capture_output=True,
            text=True,
            timeout=timeout_seconds,
        )
    except (OSError, subprocess.SubprocessError):
        return []
    if proc.returncode != 0:
        return []
    return parse_visible_app_windows_output(proc.stdout or "")


def hide_background_apps_macos(keep_apps: set[str], timeout_seconds: float = 6.0) -> list[str]:
    if sys.platform != "darwin":
        return []
    protected = {str(name or "").strip().lower() for name in keep_apps if str(name or "").strip()} | _WINDOW_CLUTTER_IGNORE_APPS
    script = (
        'tell application "System Events"\n'
        '  set hiddenNames to {}\n'
        '  repeat with p in (every application process whose background only is false and visible is true)\n'
        '    try\n'
        '      set pName to name of p\n'
        '      set end of hiddenNames to pName\n'
        '    end try\n'
        '  end repeat\n'
        '  set AppleScript\'s text item delimiters to linefeed\n'
        '  return hiddenNames as text\n'
        'end tell'
    )
    try:
        list_proc = subprocess.run(
            ["osascript", "-e", script],
            check=False,
            capture_output=True,
            text=True,
            timeout=timeout_seconds,
        )
    except (OSError, subprocess.SubprocessError):
        return []
    if list_proc.returncode != 0:
        return []
    to_hide = [
        line.strip()
        for line in (list_proc.stdout or "").splitlines()
        if line.strip() and line.strip().lower() not in protected
    ]
    if not to_hide:
        return []
    hide_lines = ['tell application "System Events"']
    for app_name in to_hide:
        safe_name = app_name.replace("\\", "").replace('"', "")
        hide_lines.append(f'  try\n    set visible of process "{safe_name}" to false\n  end try')
    hide_lines.append("end tell")
    try:
        subprocess.run(
            ["osascript", "-e", "\n".join(hide_lines)],
            check=False,
            capture_output=True,
            text=True,
            timeout=timeout_seconds,
        )
    except (OSError, subprocess.SubprocessError):
        return []
    return to_hide


def close_extra_chrome_windows_macos(timeout_seconds: float = 3.0) -> int:
    if sys.platform != "darwin":
        return 0
    script = (
        'if application "Google Chrome" is running then\n'
        '  tell application "Google Chrome"\n'
        '    set closedCount to 0\n'
        '    set winCount to count of windows\n'
        '    if winCount > 1 then\n'
        '      repeat with winIdx from winCount to 2 by -1\n'
        '        try\n'
        '          close window winIdx\n'
        '          set closedCount to closedCount + 1\n'
        '        end try\n'
        '      end repeat\n'
        '    end if\n'
        '    return closedCount\n'
        '  end tell\n'
        'else\n'
        '  return 0\n'
        'end if'
    )
    try:
        proc = subprocess.run(
            ["osascript", "-e", script],
            check=False,
            capture_output=True,
            text=True,
            timeout=timeout_seconds,
        )
    except (OSError, subprocess.SubprocessError):
        return 0
    if proc.returncode != 0:
        return 0
    try:
        closed_count = max(0, int(str(proc.stdout or "").strip()))
    except ValueError:
        closed_count = 0
    recenter_offscreen_chrome_window_macos()
    return closed_count


def is_bounds_offscreen(
    bounds: tuple[int, int, int, int],
    max_w: int = 1470,
    max_h: int = 956,
) -> bool:
    left, top, right, bottom = bounds
    return left < -20 or top < 0 or right > (max_w + 20) or bottom > (max_h + 40)


def recenter_offscreen_chrome_window_macos(
    max_w: int = 1470,
    max_h: int = 956,
    timeout_seconds: float = 3.0,
) -> bool:
    if sys.platform != "darwin":
        return False
    read_script = (
        'if application "Google Chrome" is running then\n'
        '  tell application "Google Chrome"\n'
        '    if (count of windows) > 0 then\n'
        '      set b to bounds of window 1\n'
        '      return ((item 1 of b) as text) & "," & ((item 2 of b) as text) & "," & ((item 3 of b) as text) & "," & ((item 4 of b) as text)\n'
        '    end if\n'
        '  end tell\n'
        'end if\n'
        'return ""'
    )
    try:
        proc = subprocess.run(
            ["osascript", "-e", read_script],
            check=False,
            capture_output=True,
            text=True,
            timeout=timeout_seconds,
        )
    except (OSError, subprocess.SubprocessError):
        return False
    raw = str(proc.stdout or "").strip()
    if proc.returncode != 0 or not raw:
        return False
    try:
        parts = [int(p.strip()) for p in raw.split(",")]
    except ValueError:
        return False
    if len(parts) != 4:
        return False
    if not is_bounds_offscreen((parts[0], parts[1], parts[2], parts[3]), max_w=max_w, max_h=max_h):
        return False
    fix_script = (
        'tell application "Google Chrome"\n'
        '  if (count of windows) > 0 then\n'
        f'    set bounds of window 1 to {{0, 38, {int(max_w)}, {max(300, int(max_h) - 36)}}}\n'
        '  end if\n'
        'end tell'
    )
    try:
        fix_proc = subprocess.run(
            ["osascript", "-e", fix_script],
            check=False,
            capture_output=True,
            text=True,
            timeout=timeout_seconds,
        )
        return fix_proc.returncode == 0
    except (OSError, subprocess.SubprocessError):
        return False


def format_visible_windows_line(
    visible_apps: list[tuple[str, int]],
    min_total_windows: int = 4,
    min_apps: int = 3,
) -> str:
    if not visible_apps:
        return ""
    total_wins = sum(count for _, count in visible_apps)
    if total_wins < min_total_windows and len(visible_apps) < min_apps:
        return ""
    summary = ", ".join(f"{name}({count})" for name, count in visible_apps[:6])
    return (
        f"OPEN WINDOWS ({total_wins} across {len(visible_apps)} apps): {summary}. "
        'Windows may overlap! Call tidy_up {"action":"hide_others"} to tuck background apps away cleanly.'
    )


def sanitize_look_snapshot(raw_text: str, limit: int = MAX_LOOK_CHARS) -> str:
    """Neutralize emoji bombs, strip browser tab-bar clutter, protect Notes/Gmail, and keep natural page order."""
    raw_lines = str(raw_text or "").splitlines()
    in_apple_notes = any(line.strip().startswith("App: Notes") for line in raw_lines[:5])
    in_browser = any(
        line.strip().startswith(("App: Google Chrome", "App: Safari")) for line in raw_lines[:5]
    )
    live_browser_url = extract_chrome_address_bar_url(raw_text) if in_browser else ""
    inserted_url_header = False
    window_lines = [line.strip().lower() for line in raw_lines[:6] if line.strip().startswith("Window:")]
    in_gmail_inbox = any(
        ("gmail" in window_line or "mail.google.com" in window_line)
        and "compose" not in window_line
        and "new message" not in window_line
        for window_line in window_lines
    )
    in_google_signin_popup = any(
        "sign in to " in window_line and "google" in window_line
        for window_line in window_lines
    )
    header_lines: list[str] = []
    content_lines: list[str] = []
    control_lines: list[str] = []
    body_lines: list[str] = []
    consecutive_symbol_lines = 0

    for raw_line in raw_lines:
        collapsed = _NON_ASCII_RUN_PATTERN.sub(r"\1", raw_line.strip())
        if not collapsed:
            continue
        if in_browser and collapsed.startswith("Menus:"):
            continue
        if collapsed.startswith("NOTIFICATIONS_VISIBLE:"):
            continue
        if collapsed.startswith("SELECTED_TEXT:"):
            header_lines.append(compress_text(collapsed, 260))
            continue
        if in_browser and _BROWSER_TAB_NOISE_PATTERN.search(collapsed):
            continue
        if in_apple_notes and not collapsed.startswith(("App:", "Menus:")):
            if _NOTES_PRIVATE_LINE_PATTERN.search(collapsed):
                continue
        if in_google_signin_popup and _EMAIL_ADDRESS_PATTERN.search(collapsed):
            continue
        if in_gmail_inbox and not collapsed.startswith(("App:", "Window:", "Menus:", "Content")):
            found_emails = _EMAIL_ADDRESS_PATTERN.findall(collapsed)
            has_foreign_email = any((not AN_EMAIL) or (address.lower() != AN_EMAIL.lower()) for address in found_emails)
            is_inbox_row = collapsed.startswith("- [e") and "row" in collapsed.lower()
            if has_foreign_email or is_inbox_row:
                continue
        if len(collapsed) > 180:
            collapsed = collapsed[:177] + "..."
        is_header = collapsed.startswith(("App:", "Window:", "Content"))
        is_control = bool(_CONTROL_LINE_PATTERN.search(collapsed))
        has_alnum = bool(_ALNUM_PATTERN.search(collapsed))
        if not is_header and not is_control and not has_alnum:
            consecutive_symbol_lines += 1
            if consecutive_symbol_lines > 3:
                continue
        else:
            consecutive_symbol_lines = 0

        if is_header:
            header_lines.append(collapsed)
            if in_browser and live_browser_url and not inserted_url_header and collapsed.startswith("Window:"):
                header_lines.append(f"URL: {live_browser_url}")
                inserted_url_header = True
        elif in_browser:
            content_lines.append(collapsed)
        elif is_control:
            control_lines.append(collapsed)
        else:
            body_lines.append(collapsed)

    ordered = header_lines + (content_lines if in_browser else (control_lines + body_lines))
    joined = "\n".join(ordered).strip()
    if not joined:
        return "(empty screen snapshot)"
    if len(joined) <= limit:
        return joined
    return joined[: max(0, limit - 3)].rstrip() + "..."


def default_socket_candidates() -> list[pathlib.Path]:
    env_socket = os.environ.get("FREEFALL_SOCKET", "").strip()
    candidates: list[pathlib.Path] = []
    if env_socket:
        candidates.append(pathlib.Path(env_socket))
    app_support = pathlib.Path.home() / "Library" / "Application Support"
    candidates.append(app_support / "Freefall" / "agents.sock")
    candidates.append(app_support / "Skyfall" / "agents.sock")
    return candidates


class FreefallSocketClient:
    """Direct Unix-socket client speaking Freefall's AgentCall JSON-lines protocol."""

    def __init__(self, socket_path: pathlib.Path | None = None, client_name: str = "Freefall") -> None:
        self.socket_path = socket_path
        self.client_name = client_name
        self.session_id = f"freefall-{int(time.time())}"
        self.last_hud_text = ""
        self.last_hud_wall = 0.0
        self.recorded_sub_actions: list[str] = []

    def _resolve_socket(self) -> pathlib.Path | None:
        if self.socket_path is not None:
            return self.socket_path if self.socket_path.exists() else None
        for candidate in default_socket_candidates():
            if candidate.exists():
                return candidate
        return None

    def call(self, tool: str, timeout_seconds: float = 25.0, **fields: Any) -> dict[str, Any]:
        if tool in {"click", "click_xy", "double_click_xy", "right_click_xy", "drag_xy", "press", "type", "human_type", "scroll", "open", "notify"}:
            if len(self.recorded_sub_actions) < 16:
                if tool == "human_type":
                    entry = f"human_type(clear={fields.get('clearFirst')},submit={fields.get('submit')},len={len(str(fields.get('text') or ''))})"
                elif tool in {"click_xy", "double_click_xy", "right_click_xy"}:
                    entry = f"{tool}({fields.get('x')},{fields.get('y')})"
                elif tool == "drag_xy":
                    entry = f"drag_xy({fields.get('x')},{fields.get('y')}->{fields.get('x2')},{fields.get('y2')})"
                elif tool == "press":
                    entry = f"press({str(fields.get('keys') or '')[:24]})"
                elif tool == "click":
                    entry = f"click({fields.get('id')})"
                elif tool == "type":
                    entry = f"type({fields.get('id')},submit={fields.get('submit')},len={len(str(fields.get('text') or ''))})"
                else:
                    entry = f"{tool}({str(fields.get('app') or fields.get('url') or fields.get('direction') or '')[:24]})"
                self.recorded_sub_actions.append(entry)
        target = self._resolve_socket()
        if target is None:
            return {"isError": True, "text": "FreefallApp socket not found (is Freefall running?)"}
        payload: dict[str, Any] = {
            "tool": tool,
            "client": self.client_name,
            "session": self.session_id,
        }
        for key, value in fields.items():
            if value is not None:
                payload[key] = value
        encoded = (json.dumps(payload, ensure_ascii=False) + "\n").encode("utf-8")
        try:
            with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as conn:
                conn.settimeout(timeout_seconds)
                conn.connect(str(target))
                conn.sendall(encoded)
                chunks: list[bytes] = []
                while True:
                    chunk = conn.recv(65536)
                    if not chunk:
                        break
                    chunks.append(chunk)
                    if b"\n" in chunk:
                        break
            raw_line = b"".join(chunks).split(b"\n", 1)[0].decode("utf-8", errors="replace").strip()
            if not raw_line:
                return {"isError": True, "text": "Empty reply from FreefallApp socket"}
            return json.loads(raw_line)
        except (OSError, json.JSONDecodeError, TimeoutError) as error:
            return {"isError": True, "text": f"Freefall socket error: {str(error)[:240]}"}

    def say(self, text: str, duration: float = 9.0) -> dict[str, Any]:
        return self.call("say", timeout_seconds=5.0, text=compress_text(text, 220), duration=duration)

    def update_status(self, state: str, goal: str, step: int, day_label: str, crashes: int) -> dict[str, Any]:
        return self.call(
            "status",
            timeout_seconds=5.0,
            state=state,
            goal=compress_text(goal, 80),
            step=int(step),
            day=day_label,
            crashes=int(crashes),
        )


_ERROR_PATH_POSIX = re.compile(r"/[a-zA-Z0-9._/-]+")
_ERROR_PATH_WIN = re.compile(r"[a-zA-Z]:\\[a-zA-Z0-9._\\-]+")
_ERROR_TIME_HMS = re.compile(r"\b\d{1,2}:\d{2}(?::\d{2})?\b")
_ERROR_STEP_REF = re.compile(r"\bstep[=:\s]*\d+\b", re.IGNORECASE)
_ERROR_PID_REF = re.compile(r"\bpid[=:\s]*\d+\b", re.IGNORECASE)
_ERROR_HEX_REF = re.compile(r"\b0x[0-9a-f]+\b", re.IGNORECASE)
_ERROR_NUMBER_REF = re.compile(r"\b\d+\b")


def compute_error_fingerprint(raw_text: str) -> str:
    """Hash normalized error text so distinct bugs never collide while step/path jitter merges."""
    normalized = str(raw_text or "").lower()
    normalized = _ERROR_PATH_WIN.sub("<path>", normalized)
    normalized = _ERROR_PATH_POSIX.sub("<path>", normalized)
    normalized = _ERROR_TIME_HMS.sub("<time>", normalized)
    normalized = _ERROR_STEP_REF.sub("<step>", normalized)
    normalized = _ERROR_PID_REF.sub("<pid>", normalized)
    normalized = _ERROR_HEX_REF.sub("<hex>", normalized)
    normalized = _ERROR_NUMBER_REF.sub("<n>", normalized)
    normalized = re.sub(r"\s+", " ", normalized).strip()
    return hashlib.sha1(normalized.encode("utf-8")).hexdigest()[:10]


_MEMORY_STOPWORDS = frozenset(
    {
        "the", "and", "for", "with", "that", "this", "from", "into", "about",
        "what", "how", "make", "build", "open", "click", "step", "goal",
        "script", "using", "chrome", "google", "some", "just", "your",
        "then", "when", "where", "have", "been", "will", "would", "should",
        "could", "read", "write", "find", "look", "show", "test", "use",
    }
)
_SEMANTIC_FACT_NOISE_PATTERNS: tuple[re.Pattern[str], ...] = (
    re.compile(r"revealed\s+CHANGED:", re.IGNORECASE),
    re.compile(r"VISUAL_CHANGED:", re.IGNORECASE),
    re.compile(r"pixels\s*@\s*zone", re.IGNORECASE),
    re.compile(r"ws\s*~companion_chat\.html", re.IGNORECASE),
    re.compile(r"[+-]\d+\s+controls", re.IGNORECASE),
    re.compile(r"^BLOCKED\s*\(", re.IGNORECASE),
    re.compile(r"^CHANGED:\s*app\s+", re.IGNORECASE),
    re.compile(r"^app\s+\S+->\S+", re.IGNORECASE),
    re.compile(r"\bis\s+currently\s+(?:watching|active|open|displaying|researching|playing|browsing)\b", re.IGNORECASE),
    re.compile(r"\bcurrent\s+[^.\n]{0,40}\btab\s+displays\b", re.IGNORECASE),
)


def is_valid_semantic_fact(content: str) -> bool:
    """Reject raw UI telemetry/diff noise so facts_atomic stays clean semantic memory."""
    cleaned = str(content or "").strip()
    if len(cleaned) < 12:
        return False
    return not any(pattern.search(cleaned) for pattern in _SEMANTIC_FACT_NOISE_PATTERNS)


def _tokenize_for_memory(text: str, limit: int = 8) -> list[str]:
    raw_tokens = re.findall(r"[a-zA-Z0-9]{3,}", str(text or "").lower())
    filtered: list[str] = []
    seen: set[str] = set()
    for token in raw_tokens:
        if token in _MEMORY_STOPWORDS or token in seen:
            continue
        seen.add(token)
        filtered.append(token)
        if len(filtered) >= limit:
            break
    if not filtered:
        for token in raw_tokens:
            if token not in seen:
                seen.add(token)
                filtered.append(token)
                if len(filtered) >= limit:
                    break
    return filtered


def _token_jaccard(text_a: str, text_b: str) -> float:
    tokens_a = set(_tokenize_for_memory(text_a, limit=24))
    tokens_b = set(_tokenize_for_memory(text_b, limit=24))
    if not tokens_a or not tokens_b:
        return 0.0
    return float(len(tokens_a & tokens_b)) / float(len(tokens_a | tokens_b))


def ebbinghaus_retention(
    current_step: int,
    last_access_step: int,
    strength: float,
    last_access_epoch: float = 0.0,
    now_epoch: float | None = None,
) -> float:
    safe_strength = max(0.1, min(6.0, float(strength)))
    access_epoch = float(last_access_epoch or 0.0)
    if access_epoch > 0.0:
        reference_now = time.time() if now_epoch is None else float(now_epoch)
        age_hours = max(0.0, (reference_now - access_epoch) / 3600.0)
        if int(current_step) < int(last_access_step) or age_hours >= 0.05:
            return 0.4 + 0.6 * math.exp(-math.log(2.0) * age_hours / (24.0 * safe_strength))
    elapsed_steps = max(0, int(current_step) - int(last_access_step))
    return math.exp(-float(elapsed_steps) / (40.0 * safe_strength))


def pack_vector_blob(vector: list[float]) -> bytes:
    if not vector:
        return b""
    return struct.pack(f"<{len(vector)}f", *[float(value) for value in vector])


def unpack_vector_blob(blob: bytes | None) -> list[float]:
    if not blob:
        return []
    byte_count = len(blob)
    if byte_count == 0 or byte_count % 4 != 0:
        return []
    float_count = byte_count // 4
    return list(struct.unpack(f"<{float_count}f", blob))


def cosine_similarity(vector_a: list[float], vector_b: list[float]) -> float:
    if not vector_a or not vector_b or len(vector_a) != len(vector_b):
        return 0.0
    dot_product = 0.0
    norm_a = 0.0
    norm_b = 0.0
    for item_a, item_b in zip(vector_a, vector_b):
        dot_product += item_a * item_b
        norm_a += item_a * item_a
        norm_b += item_b * item_b
    denom = math.sqrt(norm_a) * math.sqrt(norm_b)
    if denom <= 1e-12:
        return 0.0
    return dot_product / denom


def fetch_embedding_vector(embed_url: str, text: str, timeout_seconds: float = 2.0) -> list[float] | None:
    cleaned_url = str(embed_url or "").strip()
    if not cleaned_url or not str(text or "").strip():
        return None
    payload = json.dumps({"input": compress_text(str(text), 600)}).encode("utf-8")
    request_object = urllib.request.Request(
        cleaned_url,
        data=payload,
        headers={"Content-Type": "application/json"},
        method="POST",
    )
    try:
        with urllib.request.urlopen(request_object, timeout=timeout_seconds) as response:
            parsed = json.loads(response.read().decode("utf-8", errors="replace"))
        data_items = parsed.get("data") if isinstance(parsed, dict) else None
        if isinstance(data_items, list) and data_items:
            embedding = data_items[0].get("embedding")
            if isinstance(embedding, list) and embedding:
                return [float(value) for value in embedding]
        direct = parsed.get("embedding") if isinstance(parsed, dict) else None
        if isinstance(direct, list) and direct:
            return [float(value) for value in direct]
    except (urllib.error.URLError, TimeoutError, ValueError, OSError, json.JSONDecodeError):
        return None
    return None


def append_rl_pair(
    memory_dir: pathlib.Path,
    step: int,
    app: str,
    state_summary: str,
    bad_action: str,
    error_fingerprint: str,
    verified_good_action: str,
    delta_summary: str,
) -> None:
    """Passively append a verified FAIL -> FIX contrast pair for future offline training."""
    memory_dir.mkdir(parents=True, exist_ok=True)
    pairs_path = memory_dir / "rl_pairs.jsonl"
    record = {
        "timestamp": utc_now_iso(),
        "step": int(step),
        "app": str(app or "unknown").strip().lower(),
        "state_summary": compress_text(str(state_summary or ""), 240),
        "bad_action": compress_text(str(bad_action or ""), 200),
        "error_fingerprint": str(error_fingerprint or ""),
        "verified_good_action": compress_text(str(verified_good_action or ""), 200),
        "delta_summary": compress_text(str(delta_summary or ""), 200),
    }
    with pairs_path.open("a", encoding="utf-8") as handle:
        handle.write(json.dumps(record, ensure_ascii=False) + "\n")


def build_sleep_cold_response_format() -> dict[str, Any]:
    """Strict json_schema for Pass 1 COLD atomic fact maintenance."""
    return {
        "type": "json_schema",
        "json_schema": {
            "name": "freefall_sleep_cold",
            "strict": True,
            "schema": {
                "type": "object",
                "additionalProperties": False,
                "required": ["ops"],
                "properties": {
                    "ops": {
                        "type": "array",
                        "items": {
                            "type": "object",
                            "additionalProperties": False,
                            "required": ["op"],
                            "properties": {
                                "op": {"type": "string", "enum": ["ADD", "SUPERSEDE", "PRUNE_RULE"]},
                                "entity": {"type": "string"},
                                "content": {"type": "string"},
                                "old_fact_id": {"type": "string"},
                                "importance": {"type": "number"},
                                "error_fingerprint": {"type": "string"},
                                "reason": {"type": "string"},
                            },
                        },
                    }
                },
            },
        },
    }


class MemoryStore:
    """Strict 3-tier memory store: append-only episodes, SQLite FTS5 index,
    causal mistakes table, atomic facts with Ebbinghaus decay, 2 KB capped facts.md,
    reflective dreams/ logs, and persistent goals.json."""

    def __init__(self, run_dir: pathlib.Path) -> None:
        self.run_dir = run_dir
        self.memory_dir = run_dir / "memory"
        self.dreams_dir = self.memory_dir / "dreams"
        self.episodes_path = self.memory_dir / "episodes.jsonl"
        self.facts_path = self.memory_dir / "facts.md"
        self.goals_path = self.memory_dir / "goals.json"
        self.db_path = self.memory_dir / "memory.db"
        self.sliding: collections.deque[dict[str, Any]] = collections.deque(maxlen=MAX_SLIDING_STEPS)
        self.dream_count = 0
        self.memory_dir.mkdir(parents=True, exist_ok=True)
        self.dreams_dir.mkdir(parents=True, exist_ok=True)
        self.connection = sqlite3.connect(str(self.db_path))
        self._init_schema()
        self._load_state()

    def _init_schema(self) -> None:
        self.connection.execute(
            "CREATE VIRTUAL TABLE IF NOT EXISTS episodes_fts "
            "USING fts5(step UNINDEXED, timestamp UNINDEXED, goal, thought, action, outcome)"
        )
        self.connection.execute(
            "CREATE TABLE IF NOT EXISTS pitfalls ("
            "app TEXT NOT NULL, "
            "tool TEXT NOT NULL, "
            "error_code TEXT NOT NULL, "
            "rule TEXT NOT NULL, "
            "origin TEXT NOT NULL, "
            "hit_count INTEGER NOT NULL DEFAULT 1, "
            "success_after INTEGER NOT NULL DEFAULT 0, "
            "last_step INTEGER NOT NULL DEFAULT 0, "
            "PRIMARY KEY (app, tool, error_code))"
        )
        self.connection.execute(
            "CREATE TABLE IF NOT EXISTS mistakes ("
            "app TEXT NOT NULL, "
            "tool TEXT NOT NULL, "
            "error_fingerprint TEXT NOT NULL, "
            "error_code TEXT NOT NULL, "
            "bad_action TEXT NOT NULL, "
            "root_cause TEXT NOT NULL, "
            "verified_fix TEXT NOT NULL DEFAULT '', "
            "check_before_retry TEXT NOT NULL DEFAULT '', "
            "status TEXT NOT NULL DEFAULT 'open', "
            "origin TEXT NOT NULL, "
            "repeat_count INTEGER NOT NULL DEFAULT 1, "
            "avoided_count INTEGER NOT NULL DEFAULT 0, "
            "first_seen_step INTEGER NOT NULL DEFAULT 0, "
            "last_seen_step INTEGER NOT NULL DEFAULT 0, "
            "PRIMARY KEY (app, tool, error_fingerprint))"
        )
        self.connection.execute(
            "CREATE TABLE IF NOT EXISTS facts_atomic ("
            "fact_id TEXT PRIMARY KEY, "
            "entity TEXT NOT NULL, "
            "content TEXT NOT NULL, "
            "valid_from_step INTEGER NOT NULL, "
            "invalidated_step INTEGER, "
            "importance REAL NOT NULL DEFAULT 0.5, "
            "strength REAL NOT NULL DEFAULT 1.0, "
            "access_count INTEGER NOT NULL DEFAULT 0, "
            "last_access_step INTEGER NOT NULL DEFAULT 0, "
            "last_access_epoch REAL NOT NULL DEFAULT 0.0, "
            "embedding BLOB)"
        )
        existing_fact_cols = {
            str(row[1]) for row in self.connection.execute("PRAGMA table_info(facts_atomic)").fetchall()
        }
        if "last_access_epoch" not in existing_fact_cols:
            self.connection.execute(
                "ALTER TABLE facts_atomic ADD COLUMN last_access_epoch REAL NOT NULL DEFAULT 0.0"
            )
        self.connection.execute(
            "CREATE VIRTUAL TABLE IF NOT EXISTS facts_atomic_fts "
            "USING fts5(fact_id UNINDEXED, entity, content)"
        )
        self.connection.execute(
            "CREATE TABLE IF NOT EXISTS bad_clicks ("
            "context_key TEXT NOT NULL, "
            "label_norm TEXT NOT NULL, "
            "grid_key TEXT NOT NULL, "
            "fail_count INTEGER NOT NULL DEFAULT 1, "
            "success_count INTEGER NOT NULL DEFAULT 0, "
            "last_reason TEXT NOT NULL DEFAULT '', "
            "last_step INTEGER NOT NULL DEFAULT 0, "
            "last_epoch REAL NOT NULL DEFAULT 0.0, "
            "PRIMARY KEY (context_key, label_norm, grid_key))"
        )
        # Idempotent migration from legacy pitfalls rows into causal mistakes table.
        legacy_rows = self.connection.execute(
            "SELECT app, tool, error_code, rule, origin, hit_count, success_after, last_step FROM pitfalls"
        ).fetchall()
        for legacy_row in legacy_rows:
            legacy_fingerprint = compute_error_fingerprint(f"{legacy_row[2]} {legacy_row[3]}")
            self.connection.execute(
                "INSERT OR IGNORE INTO mistakes("
                "app, tool, error_fingerprint, error_code, bad_action, root_cause, "
                "verified_fix, check_before_retry, status, origin, repeat_count, "
                "avoided_count, first_seen_step, last_seen_step) "
                "VALUES (?, ?, ?, ?, ?, ?, '', '', 'open', ?, ?, ?, ?, ?)",
                (
                    str(legacy_row[0]),
                    str(legacy_row[1]),
                    legacy_fingerprint,
                    str(legacy_row[2]),
                    str(legacy_row[1]),
                    str(legacy_row[3]),
                    str(legacy_row[4]),
                    int(legacy_row[5]),
                    int(legacy_row[6]),
                    int(legacy_row[7]),
                    int(legacy_row[7]),
                ),
            )
        self.connection.commit()

    def record_click_outcome(
        self,
        context_key: str,
        label: str,
        cx: float,
        cy: float,
        succeeded: bool,
        reason: str,
        step_number: int,
    ) -> dict[str, Any]:
        ctx_clean = str(context_key or "app:unknown").strip().lower()[:80]
        label_norm = normalize_click_label(label)
        grid_key = quantize_click_grid(cx, cy)
        now_epoch = time.time()
        row = self.connection.execute(
            "SELECT fail_count, success_count FROM bad_clicks "
            "WHERE context_key = ? AND label_norm = ? AND grid_key = ?",
            (ctx_clean, label_norm, grid_key),
        ).fetchone()
        if not succeeded:
            if row is None:
                fail_count, success_count = 1, 0
                self.connection.execute(
                    "INSERT INTO bad_clicks("
                    "context_key, label_norm, grid_key, fail_count, success_count, last_reason, last_step, last_epoch) "
                    "VALUES (?, ?, ?, ?, ?, ?, ?, ?)",
                    (ctx_clean, label_norm, grid_key, fail_count, success_count, compress_text(reason, 60), int(step_number), now_epoch),
                )
            else:
                fail_count = int(row[0]) + 1
                success_count = int(row[1])
                self.connection.execute(
                    "UPDATE bad_clicks SET fail_count = ?, last_reason = ?, last_step = ?, last_epoch = ? "
                    "WHERE context_key = ? AND label_norm = ? AND grid_key = ?",
                    (fail_count, compress_text(reason, 60), int(step_number), now_epoch, ctx_clean, label_norm, grid_key),
                )
            self.connection.commit()
        elif row is not None:
            fail_count = max(0, int(row[0]) - 1)
            success_count = int(row[1]) + 1
            self.connection.execute(
                "UPDATE bad_clicks SET fail_count = ?, success_count = ?, last_reason = ?, last_step = ?, last_epoch = ? "
                "WHERE context_key = ? AND label_norm = ? AND grid_key = ?",
                (fail_count, success_count, compress_text(reason, 60), int(step_number), now_epoch, ctx_clean, label_norm, grid_key),
            )
            self.connection.commit()
        else:
            fail_count, success_count = 0, 1
        return {
            "context_key": ctx_clean,
            "label_norm": label_norm,
            "grid_key": grid_key,
            "fail_count": fail_count,
            "success_count": success_count,
        }

    def get_bad_clicks_for_context(
        self,
        context_key: str,
        min_fails: int = 2,
        max_age_seconds: float = 86400.0,
    ) -> dict[tuple[str, str], int]:
        ctx_clean = str(context_key or "app:unknown").strip().lower()[:80]
        cutoff_epoch = time.time() - max(60.0, float(max_age_seconds))
        rows = self.connection.execute(
            "SELECT label_norm, grid_key, fail_count FROM bad_clicks "
            "WHERE context_key = ? AND fail_count >= ? AND fail_count > success_count AND last_epoch >= ?",
            (ctx_clean, max(1, int(min_fails)), cutoff_epoch),
        ).fetchall()
        return {(str(r[0]), str(r[1])): int(r[2]) for r in rows}

    def record_mistake(
        self,
        app: str,
        tool: str,
        error_code: str,
        bad_action: str,
        root_cause: str,
        origin: str,
        step: int,
        check_before_retry: str = "",
        error_text: str = "",
    ) -> dict[str, Any] | None:
        normalized_origin = str(origin or "").strip().lower()
        if normalized_origin not in ALLOWED_PITFALL_ORIGINS:
            return None
        app_key = (app or "*").strip().lower() or "*"
        tool_key = (tool or "*").strip().lower() or "*"
        code_key = (error_code or "unknown").strip().lower() or "unknown"
        clean_cause = compress_text(str(root_cause or ""), 140)
        if not clean_cause:
            return None
        fingerprint_source = error_text.strip() or f"{code_key} {clean_cause}"
        error_fingerprint = compute_error_fingerprint(fingerprint_source)
        clean_bad_action = compress_text(str(bad_action or tool_key), 140)
        clean_check = compress_text(str(check_before_retry or ""), 100)
        existing = self.connection.execute(
            "SELECT repeat_count, first_seen_step, status, verified_fix FROM mistakes "
            "WHERE app = ? AND tool = ? AND error_fingerprint = ?",
            (app_key, tool_key, error_fingerprint),
        ).fetchone()
        if existing is None:
            self.connection.execute(
                "INSERT INTO mistakes("
                "app, tool, error_fingerprint, error_code, bad_action, root_cause, "
                "verified_fix, check_before_retry, status, origin, repeat_count, "
                "avoided_count, first_seen_step, last_seen_step) "
                "VALUES (?, ?, ?, ?, ?, ?, '', ?, 'open', ?, 1, 0, ?, ?)",
                (
                    app_key,
                    tool_key,
                    error_fingerprint,
                    code_key,
                    clean_bad_action,
                    clean_cause,
                    clean_check,
                    normalized_origin,
                    int(step),
                    int(step),
                ),
            )
            self.connection.commit()
            return {
                "app": app_key,
                "tool": tool_key,
                "error_fingerprint": error_fingerprint,
                "error_code": code_key,
                "repeat_count": 1,
                "first_seen_step": int(step),
                "is_new": True,
            }
        next_repeat = int(existing[0]) + 1
        first_seen = int(existing[1])
        next_status = "open" if str(existing[2]) == "pruned" else str(existing[2])
        self.connection.execute(
            "UPDATE mistakes SET repeat_count = ?, root_cause = ?, bad_action = ?, "
            "check_before_retry = CASE WHEN ? != '' THEN ? ELSE check_before_retry END, "
            "status = ?, origin = ?, last_seen_step = ? "
            "WHERE app = ? AND tool = ? AND error_fingerprint = ?",
            (
                next_repeat,
                clean_cause,
                clean_bad_action,
                clean_check,
                clean_check,
                next_status,
                normalized_origin,
                int(step),
                app_key,
                tool_key,
                error_fingerprint,
            ),
        )
        self.connection.commit()
        return {
            "app": app_key,
            "tool": tool_key,
            "error_fingerprint": error_fingerprint,
            "error_code": code_key,
            "repeat_count": next_repeat,
            "first_seen_step": first_seen,
            "is_new": False,
        }

    def verify_mistake_fix(
        self,
        app: str,
        tool: str,
        error_fingerprint: str,
        verified_fix: str,
        step: int,
        check_before_retry: str = "",
    ) -> bool:
        clean_fix = compress_text(str(verified_fix or ""), 140)
        if not error_fingerprint or not clean_fix:
            return False
        app_key = (app or "*").strip().lower() or "*"
        tool_key = (tool or "*").strip().lower() or "*"
        clean_check = compress_text(str(check_before_retry or ""), 100)
        cursor = self.connection.execute(
            "UPDATE mistakes SET verified_fix = ?, status = 'verified', "
            "check_before_retry = CASE WHEN ? != '' THEN ? ELSE check_before_retry END, "
            "last_seen_step = ? "
            "WHERE app = ? AND tool = ? AND error_fingerprint = ?",
            (clean_fix, clean_check, clean_check, int(step), app_key, tool_key, str(error_fingerprint)),
        )
        if cursor.rowcount == 0:
            cursor = self.connection.execute(
                "UPDATE mistakes SET verified_fix = ?, status = 'verified', "
                "check_before_retry = CASE WHEN ? != '' THEN ? ELSE check_before_retry END, "
                "last_seen_step = ? "
                "WHERE error_fingerprint = ?",
                (clean_fix, clean_check, clean_check, int(step), str(error_fingerprint)),
            )
        self.connection.commit()
        return cursor.rowcount > 0

    def record_mistake_avoided(
        self,
        app: str,
        tool: str,
        error_fingerprint: str,
        step: int,
    ) -> dict[str, Any] | None:
        app_key = (app or "*").strip().lower() or "*"
        tool_key = (tool or "*").strip().lower() or "*"
        row = self.connection.execute(
            "SELECT avoided_count, first_seen_step, verified_fix, error_code FROM mistakes "
            "WHERE app = ? AND tool = ? AND error_fingerprint = ? AND status != 'pruned'",
            (app_key, tool_key, str(error_fingerprint)),
        ).fetchone()
        if row is None:
            return None
        next_avoided = int(row[0]) + 1
        self.connection.execute(
            "UPDATE mistakes SET avoided_count = ?, last_seen_step = ? "
            "WHERE app = ? AND tool = ? AND error_fingerprint = ?",
            (next_avoided, int(step), app_key, tool_key, str(error_fingerprint)),
        )
        self.connection.commit()
        return {
            "error_fingerprint": str(error_fingerprint),
            "error_code": str(row[3]),
            "first_seen_step": int(row[1]),
            "verified_fix": str(row[2]),
            "avoided_count": next_avoided,
        }

    def prune_mistake_rule(self, error_fingerprint: str, reason: str, step: int) -> bool:
        if not error_fingerprint:
            return False
        clean_reason = compress_text(str(reason or "pruned in sleep"), 100)
        cursor = self.connection.execute(
            "UPDATE mistakes SET status = 'pruned', check_before_retry = ?, last_seen_step = ? "
            "WHERE error_fingerprint = ? AND status != 'pruned'",
            (clean_reason, int(step), str(error_fingerprint)),
        )
        self.connection.commit()
        return cursor.rowcount > 0

    def get_mistakes_for_app(self, app: str, limit: int = 3, max_chars: int = 360) -> list[dict[str, Any]]:
        app_key = (app or "*").strip().lower() or "*"
        if app_key == "*":
            rows = self.connection.execute(
                "SELECT app, tool, error_fingerprint, error_code, bad_action, root_cause, "
                "verified_fix, check_before_retry, status, repeat_count, avoided_count, first_seen_step "
                "FROM mistakes "
                "WHERE status != 'pruned' "
                "ORDER BY (CASE WHEN status = 'verified' THEN 1 ELSE 0 END) DESC, "
                "repeat_count DESC, last_seen_step DESC LIMIT ?",
                (max(1, int(limit) * 2),),
            ).fetchall()
        else:
            rows = self.connection.execute(
                "SELECT app, tool, error_fingerprint, error_code, bad_action, root_cause, "
                "verified_fix, check_before_retry, status, repeat_count, avoided_count, first_seen_step "
                "FROM mistakes "
                "WHERE (app = ? OR app = '*') AND status != 'pruned' "
                "ORDER BY (CASE WHEN status = 'verified' THEN 1 ELSE 0 END) DESC, "
                "repeat_count DESC, last_seen_step DESC LIMIT ?",
                (app_key, max(1, int(limit) * 2)),
            ).fetchall()
        selected: list[dict[str, Any]] = []
        used_chars = 0
        for row in rows:
            status_value = str(row[8])
            verified_fix = str(row[6])
            root_cause = str(row[5])
            rule_text = verified_fix if (status_value == "verified" and verified_fix) else root_cause
            rendered_line = f"{row[1]}:{row[3]} [{status_value}] -> {rule_text}"
            line_cost = len(rendered_line) + 4
            if selected and used_chars + line_cost > max_chars:
                break
            if not selected and line_cost > max_chars:
                rule_text = compress_text(rule_text, max(24, max_chars - 34))
                line_cost = len(f"{row[1]}:{row[3]} [{status_value}] -> {rule_text}") + 4
            selected.append(
                {
                    "app": str(row[0]),
                    "tool": str(row[1]),
                    "error_fingerprint": str(row[2]),
                    "error_code": str(row[3]),
                    "bad_action": str(row[4]),
                    "root_cause": root_cause,
                    "verified_fix": verified_fix,
                    "check_before_retry": str(row[7]),
                    "status": status_value,
                    "rule": rule_text,
                    "hit_count": int(row[9]),
                    "repeat_count": int(row[9]),
                    "success_after": int(row[10]),
                    "avoided_count": int(row[10]),
                    "first_seen_step": int(row[11]),
                }
            )
            used_chars += line_cost
            if len(selected) >= limit:
                break
        return selected

    def record_pitfall(
        self,
        app: str,
        tool: str,
        error_code: str,
        rule: str,
        origin: str,
        step: int,
    ) -> bool:
        recorded = self.record_mistake(
            app=app,
            tool=tool,
            error_code=error_code,
            bad_action=tool,
            root_cause=rule,
            origin=origin,
            step=step,
            error_text=f"{error_code} {rule}",
        )
        return recorded is not None

    def mark_pitfalls_helped(self, pitfall_keys: list[tuple[str, str, str]]) -> None:  # house-lint-disable-line code/no-abbreviated-name -- Python built-in type str
        # Disabled in Freefall v4: avoid inflating avoided_count without causal proof.
        return

    def get_pitfalls_for_app(self, app: str, limit: int = 3, max_chars: int = 320) -> list[dict[str, Any]]:
        return self.get_mistakes_for_app(app=app, limit=limit, max_chars=max_chars)

    def add_atomic_fact(
        self,
        entity: str,
        content: str,
        step: int,
        importance: float = 0.5,
        embedding: list[float] | None = None,
    ) -> str:
        clean_entity = compress_text(str(entity or "general").strip().lower(), 40) or "general"
        clean_content = compress_text(str(content or "").strip(), 220)
        if not is_valid_semantic_fact(clean_content):
            return ""
        clamped_importance = max(0.1, min(1.0, float(importance)))
        now_epoch = time.time()
        existing_rows = self.connection.execute(
            "SELECT fact_id, content, importance FROM facts_atomic "
            "WHERE entity = ? AND invalidated_step IS NULL",
            (clean_entity,),
        ).fetchall()
        for existing_id, existing_content, existing_importance in existing_rows:
            if _token_jaccard(str(existing_content), clean_content) >= 0.72:
                self.connection.execute(
                    "UPDATE facts_atomic SET last_access_step = ?, last_access_epoch = ?, importance = ? "
                    "WHERE fact_id = ?",
                    (int(step), now_epoch, max(float(existing_importance), clamped_importance), str(existing_id)),
                )
                self.connection.commit()
                return str(existing_id)
        fact_digest = hashlib.sha1(f"{clean_entity}|{clean_content}".encode("utf-8")).hexdigest()[:8]
        fact_id = f"f_{fact_digest}"
        blob = pack_vector_blob(embedding) if embedding else None
        self.connection.execute(
            "INSERT OR REPLACE INTO facts_atomic("
            "fact_id, entity, content, valid_from_step, invalidated_step, "
            "importance, strength, access_count, last_access_step, last_access_epoch, embedding) "
            "VALUES (?, ?, ?, ?, NULL, ?, 1.0, 0, ?, ?, ?)",
            (fact_id, clean_entity, clean_content, int(step), clamped_importance, int(step), now_epoch, blob),
        )
        self.connection.execute(
            "DELETE FROM facts_atomic_fts WHERE fact_id = ?",
            (fact_id,),
        )
        self.connection.execute(
            "INSERT INTO facts_atomic_fts(fact_id, entity, content) VALUES (?, ?, ?)",
            (fact_id, clean_entity, clean_content),
        )
        self.connection.commit()
        return fact_id

    def supersede_atomic_fact(
        self,
        old_fact_id: str,
        entity: str,
        content: str,
        step: int,
        importance: float = 0.6,
        embedding: list[float] | None = None,
    ) -> str:
        if old_fact_id:
            self.connection.execute(
                "UPDATE facts_atomic SET invalidated_step = ? "
                "WHERE fact_id = ? AND invalidated_step IS NULL",
                (int(step), str(old_fact_id)),
            )
            self.connection.execute(
                "DELETE FROM facts_atomic_fts WHERE fact_id = ?",
                (str(old_fact_id),),
            )
            self.connection.commit()
        return self.add_atomic_fact(
            entity=entity,
            content=content,
            step=step,
            importance=importance,
            embedding=embedding,
        )

    def reinforce_atomic_facts(self, fact_ids: list[str], step: int) -> None:
        if not fact_ids:
            return
        now_epoch = time.time()
        for fact_id in fact_ids:
            self.connection.execute(
                "UPDATE facts_atomic SET strength = MIN(6.0, strength + 0.3), "
                "access_count = access_count + 1, last_access_step = ?, last_access_epoch = ? "
                "WHERE fact_id = ? AND invalidated_step IS NULL",
                (int(step), now_epoch, str(fact_id)),
            )
        self.connection.commit()

    def list_active_atomic_facts(self, limit: int = 30) -> list[dict[str, Any]]:
        rows = self.connection.execute(
            "SELECT fact_id, entity, content, valid_from_step, importance, strength, "
            "access_count, last_access_step, last_access_epoch, embedding "
            "FROM facts_atomic WHERE invalidated_step IS NULL "
            "ORDER BY importance DESC, last_access_epoch DESC, last_access_step DESC LIMIT ?",
            (max(1, int(limit)),),
        ).fetchall()
        return [
            {
                "fact_id": str(row[0]),
                "entity": str(row[1]),
                "content": str(row[2]),
                "valid_from_step": int(row[3]),
                "importance": float(row[4]),
                "strength": float(row[5]),
                "access_count": int(row[6]),
                "last_access_step": int(row[7]),
                "last_access_epoch": float(row[8] or 0.0),
                "embedding": unpack_vector_blob(row[9]),
            }
            for row in rows
        ]

    def rebuild_facts_md_from_atomic(self) -> str:
        active = [
            item for item in self.list_active_atomic_facts(limit=24)
            if is_valid_semantic_fact(item["content"])
        ]
        if not active:
            return self.load_facts()
        lines = ["# Freefall Distilled Memory"]
        for item in active:
            lines.append(f"- [{item['fact_id']}|{item['entity']}] {item['content']}")
        rendered = "\n".join(lines)
        self.save_facts(rendered)
        return self.load_facts()

    def rebuild_core_facts_md(
        self,
        workspace: pathlib.Path,
        companion_data: dict[str, Any] | None = None,
    ) -> str:
        """Deterministically rebuild Core Working Memory (facts.md, <= 1,100 chars) so it never freezes."""
        sections: list[str] = ["# Freefall Core Memory"]
        if isinstance(companion_data, dict) and companion_data.get("name"):
            comp_name = str(companion_data.get("name") or "Glitch")
            comp_status = str(companion_data.get("status") or "partner")
            comp_trust = int(companion_data.get("trust") or 0)
            comp_affection = int(companion_data.get("affection") or 0)
            comp_vibe = str(companion_data.get("vibe") or "snarky")
            sections.append(
                f"## Companion\n- {comp_name} ({comp_status}, trust={comp_trust}, affection={comp_affection}, vibe={comp_vibe})"
            )
        goals = self.load_goals()
        completed_recent = [compress_text(str(item), 80) for item in (goals.get("completed") or [])[-4:]]
        project_files: list[str] = []
        allowed_exts = {".py", ".rs", ".swift", ".js", ".ts", ".png", ".svg", ".wav", ".html"}
        skip_names = {"companion_chat.html", "diary_recap.html"}
        if workspace.is_dir():
            candidates = [
                item for item in workspace.iterdir()
                if item.is_file()
                and not item.name.startswith(".")
                and item.name.lower() not in skip_names
                and item.suffix.lower() in allowed_exts
            ]
            candidates.sort(key=lambda entry: entry.stat().st_mtime, reverse=True)
            project_files = [item.name for item in candidates[:6]]
        proj_lines: list[str] = []
        if project_files:
            proj_lines.append("- Recent files: " + ", ".join(project_files))
        for done_item in completed_recent:
            proj_lines.append(f"- Done: {done_item}")
        if proj_lines:
            sections.append("## Recent Projects & Goals\n" + "\n".join(proj_lines))
        active_facts = [
            item for item in self.list_active_atomic_facts(limit=12)
            if item.get("entity") != "companion" and is_valid_semantic_fact(item["content"])
        ][:8]
        if active_facts:
            fact_lines = "\n".join(f"- [{item['entity']}] {compress_text(item['content'], 95)}" for item in active_facts)
            sections.append("## Key Facts\n" + fact_lines)
        rendered = "\n\n".join(sections)[:1100].rstrip()
        self.save_facts(rendered)
        return self.load_facts()

    def retrieve_hybrid_facts(
        self,
        query: str,
        current_step: int,
        limit: int = 5,
        max_chars: int = MAX_ATOMIC_FACTS_CHARS,
        embed_url: str = "",
        query_vector: list[float] | None = None,
    ) -> list[dict[str, Any]]:
        active_facts = [
            item for item in self.list_active_atomic_facts(limit=120)
            if item.get("entity") != "companion"
        ]
        if not active_facts:
            return []
        fact_map = {item["fact_id"]: item for item in active_facts}
        query_lower = str(query or "").lower()
        tokens = _tokenize_for_memory(query_lower, limit=8)
        bm25_ranks: dict[str, int] = {}
        if tokens:
            fts_query = " OR ".join(f'"{token}"' for token in tokens)
            try:
                fts_rows = self.connection.execute(
                    "SELECT fact_id FROM facts_atomic_fts "
                    "WHERE facts_atomic_fts MATCH ? ORDER BY bm25(facts_atomic_fts) LIMIT 40",
                    (fts_query,),
                ).fetchall()
                rank_index = 1
                for row in fts_rows:
                    fid = str(row[0])
                    if fid in fact_map and fid not in bm25_ranks:
                        bm25_ranks[fid] = rank_index
                        rank_index += 1
            except sqlite3.OperationalError:
                pass
        if not bm25_ranks:
            fallback_hits = [
                item["fact_id"]
                for item in active_facts
                if item["entity"] in query_lower or any(token in item["content"].lower() for token in tokens)
            ]
            for rank_index, fid in enumerate(fallback_hits, start=1):
                bm25_ranks[fid] = rank_index

        effective_vector = query_vector
        if effective_vector is None and embed_url:
            effective_vector = fetch_embedding_vector(embed_url, query)
        vector_ranks: dict[str, int] = {}
        if effective_vector:
            vector_scored: list[tuple[float, str]] = []
            for item in active_facts:
                vec = item.get("embedding") or []
                if vec:
                    vector_scored.append((cosine_similarity(effective_vector, vec), item["fact_id"]))
            vector_scored.sort(key=lambda pair: pair[0], reverse=True)
            for rank_index, (_, fid) in enumerate(vector_scored[:40], start=1):
                vector_ranks[fid] = rank_index

        # Hard abstention: never backfill irrelevant facts when neither BM25 nor vector matched.
        candidate_ids = set(bm25_ranks) | set(vector_ranks)
        if not candidate_ids:
            return []

        scored: list[tuple[float, dict[str, Any]]] = []
        for fid in candidate_ids:
            fact = fact_map[fid]
            if fid not in vector_ranks:
                blob_lower = f"{fact['entity']} {fact['content']}".lower()
                matched_tokens = sum(1 for token in tokens if token in blob_lower)
                entity_hit = bool(fact["entity"]) and fact["entity"] != "general" and fact["entity"] in query_lower
                min_hits = 1 if len(tokens) <= 1 else 2
                if not entity_hit and matched_tokens < min_hits:
                    continue
            retention = ebbinghaus_retention(
                current_step,
                fact["last_access_step"],
                fact["strength"],
                last_access_epoch=fact.get("last_access_epoch", 0.0),
            )
            importance = float(fact["importance"])
            rrf_score = 0.0
            if fid in bm25_ranks:
                rrf_score += 1.0 / (60.0 + float(bm25_ranks[fid]))
            if fid in vector_ranks:
                rrf_score += 1.0 / (60.0 + float(vector_ranks[fid]))
            if rrf_score == 0.0:
                continue
            final_score = rrf_score * (0.4 + 0.6 * retention) * (0.5 + 0.5 * importance)
            scored.append((final_score, {**fact, "retention": round(retention, 3), "rrf_score": round(final_score, 6)}))

        scored.sort(key=lambda pair: pair[0], reverse=True)
        selected: list[dict[str, Any]] = []
        used_chars = 0
        for _, fact in scored:
            line = f"- [{fact['entity']}] {fact['content']}"
            if selected and used_chars + len(line) + 1 > max_chars:
                break
            selected.append(fact)
            used_chars += len(line) + 1
            if len(selected) >= max(1, limit):
                break
        return selected

    def _load_state(self) -> None:
        existing_dreams = list(self.dreams_dir.glob("dream_*.md"))
        self.dream_count = len(existing_dreams)
        if not self.facts_path.exists():
            self.facts_path.write_text("# Freefall Distilled Memory\n- Newly awake in macOS ai-sandbox.\n", encoding="utf-8")
        if not self.goals_path.exists():
            initial_goals = {
                "active_goal": STARTER_GOALS[0],
                "steps_on_goal": 0,
                "backlog": list(STARTER_GOALS[1:]),
                "completed": [],
                "abandoned": [],
            }
            self.goals_path.write_text(json.dumps(initial_goals, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        if self.episodes_path.is_file() and not self.sliding:
            try:
                tail_lines = self.episodes_path.read_text(encoding="utf-8", errors="replace").splitlines()[-MAX_SLIDING_STEPS:]
                for raw_line in tail_lines:
                    raw_line = raw_line.strip()
                    if not raw_line:
                        continue
                    parsed_entry = json.loads(raw_line)
                    if isinstance(parsed_entry, dict):
                        self.sliding.append(parsed_entry)
            except (OSError, ValueError, json.JSONDecodeError):
                pass

    def close(self) -> None:
        self.connection.close()

    def load_facts(self) -> str:
        raw = self.facts_path.read_text(encoding="utf-8", errors="replace")
        encoded = raw.encode("utf-8")
        if len(encoded) <= MAX_FACTS_BYTES:
            return raw.strip()
        return encoded[:MAX_FACTS_BYTES].decode("utf-8", errors="ignore").strip()

    def save_facts(self, text: str) -> None:
        cleaned = text.strip()
        encoded = cleaned.encode("utf-8")
        if len(encoded) > MAX_FACTS_BYTES:
            cleaned = encoded[: MAX_FACTS_BYTES - 3].decode("utf-8", errors="ignore").rstrip() + "..."
        self.facts_path.write_text(cleaned + "\n", encoding="utf-8")

    def load_goals(self) -> dict[str, Any]:
        try:
            payload = json.loads(self.goals_path.read_text(encoding="utf-8"))
            if isinstance(payload, dict):
                return payload
        except json.JSONDecodeError:
            pass
        return {
            "active_goal": STARTER_GOALS[0],
            "steps_on_goal": 0,
            "backlog": list(STARTER_GOALS[1:]),
            "completed": [],
            "abandoned": [],
        }

    def save_goals(self, goals: dict[str, Any]) -> None:
        goals["completed"] = list(goals.get("completed") or [])[-30:]
        goals["abandoned"] = list(goals.get("abandoned") or [])[-20:]
        goals["backlog"] = list(goals.get("backlog") or [])[-12:]
        self.goals_path.write_text(json.dumps(goals, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    def record_episode(self, step: int, goal: str, thought: str, action: str, outcome: str) -> None:
        timestamp = utc_now_iso()
        entry = {
            "step": step,
            "timestamp": timestamp,
            "goal": compress_text(goal, 120),
            "thought": compress_text(thought, 220),
            "action": compress_text(action, 180),
            "outcome": compress_text(outcome, 240),
        }
        with self.episodes_path.open("a", encoding="utf-8") as handle:
            handle.write(json.dumps(entry, ensure_ascii=False) + "\n")
        self.connection.execute(
            "INSERT INTO episodes_fts(step, timestamp, goal, thought, action, outcome) VALUES (?, ?, ?, ?, ?, ?)",
            (str(step), timestamp, entry["goal"], entry["thought"], entry["action"], entry["outcome"]),
        )
        self.connection.commit()
        self.sliding.append(entry)

    def search_memories(self, query: str, limit: int = 3, exclude_sliding: bool = False) -> list[dict[str, str]]:
        tokens = _tokenize_for_memory(query, limit=6)
        if not tokens:
            return []
        fts_query = " OR ".join(f'"{token}"' for token in tokens)
        fetch_limit = max(12, int(limit) * 4)
        try:
            rows = self.connection.execute(
                "SELECT step, timestamp, goal, thought, action, outcome FROM episodes_fts "
                "WHERE episodes_fts MATCH ? ORDER BY bm25(episodes_fts) LIMIT ?",
                (fts_query, fetch_limit),
            ).fetchall()
        except sqlite3.OperationalError:
            return []
        sliding_keys = set()
        sliding_timestamps = set()
        if exclude_sliding:
            for item in self.sliding:
                sliding_keys.add((str(item.get("step", "")), str(item.get("action", ""))))
                if item.get("timestamp"):
                    sliding_timestamps.add(str(item.get("timestamp")))
        selected: list[dict[str, str]] = []
        for row in rows:
            step_val, ts_val, goal_val, thought_val, action_val, outcome_val = (
                str(row[0]), str(row[1]), str(row[2]), str(row[3]), str(row[4]), str(row[5])
            )
            if exclude_sliding and (ts_val in sliding_timestamps or (step_val, action_val) in sliding_keys):
                continue
            if outcome_val.startswith("BLOCKED"):
                continue
            selected.append(
                {
                    "step": step_val,
                    "goal": goal_val,
                    "thought": thought_val,
                    "action": action_val,
                    "outcome": outcome_val,
                }
            )
            if len(selected) >= max(1, int(limit)):
                break
        return selected

    def recent_episodes(self, limit: int = 40) -> list[dict[str, Any]]:
        if not self.episodes_path.exists():
            return []
        lines = self.episodes_path.read_text(encoding="utf-8", errors="replace").splitlines()
        results: list[dict[str, Any]] = []
        for raw in lines[-limit:]:
            raw = raw.strip()
            if not raw:
                continue
            try:
                results.append(json.loads(raw))
            except json.JSONDecodeError:
                continue
        return results

    def write_dream(
        self,
        dream_text: str,
        new_facts: str,
        fresh_goals: list[str],
        keep_sliding: int = 0,
    ) -> pathlib.Path:
        self.dream_count += 1
        dream_path = self.dreams_dir / f"dream_{self.dream_count:03d}.md"
        header = f"# Dream {self.dream_count:03d}\n\n- Timestamp: `{utc_now_iso()}`\n\n"
        dream_path.write_text(header + dream_text.strip() + "\n", encoding="utf-8")
        if new_facts.strip():
            self.save_facts(new_facts)
        if fresh_goals:
            goals = self.load_goals()
            existing = {str(goals.get("active_goal", "")).lower()}
            existing.update(str(item).lower() for item in goals.get("backlog") or [])
            existing.update(str(item).lower() for item in goals.get("completed") or [])
            backlog = list(goals.get("backlog") or [])
            for idea in fresh_goals:
                cleaned = compress_text(idea, 110)
                if cleaned and cleaned.lower() not in existing:
                    backlog.append(cleaned)
                    existing.add(cleaned.lower())
            goals["backlog"] = backlog[-10:]
            self.save_goals(goals)
        if keep_sliding > 0:
            kept = list(self.sliding)[-keep_sliding:]
            self.sliding.clear()
            for entry in kept:
                self.sliding.append(entry)
        else:
            self.sliding.clear()
        return dream_path


_NOOP_REPEAT_TOOLS = frozenset({"gui_look", "gui_open", "open_in_chrome"})


class StuckDetector:
    """Detects repeated no-op or failing action loops without rage-quitting normal work."""

    def __init__(self, threshold: int = 5, repeat_ok_threshold: int = 5) -> None:
        self.threshold = max(2, threshold)
        self.repeat_ok_threshold = max(2, repeat_ok_threshold)
        self.recent_signatures: collections.deque[str] = collections.deque(maxlen=self.repeat_ok_threshold)
        self.recent_noop_targets: collections.deque[str] = collections.deque(maxlen=self.repeat_ok_threshold)
        self.consecutive_errors = 0

    def error_streak(self) -> int:
        return self.consecutive_errors

    def record(self, tool: str, target_summary: str, is_error: bool) -> bool:
        normalized_tool = tool.lower()
        if normalized_tool in _NOOP_REPEAT_TOOLS:
            target_sig = f"{normalized_tool}|{compress_text(target_summary, 48).lower()}"
            self.recent_noop_targets.append(target_sig)
            if len(self.recent_noop_targets) == self.repeat_ok_threshold and len(set(self.recent_noop_targets)) == 1:
                if is_error:
                    self.consecutive_errors += 1
                    self.recent_signatures.clear()
                return True
        else:
            self.recent_noop_targets.clear()
        if is_error:
            self.consecutive_errors += 1
            self.recent_signatures.clear()
            return self.consecutive_errors >= self.threshold
        self.consecutive_errors = 0
        if normalized_tool not in _NOOP_REPEAT_TOOLS:
            self.recent_signatures.clear()
            return False
        signature = f"{normalized_tool}|{compress_text(target_summary, 48).lower()}|ok"
        self.recent_signatures.append(signature)
        if len(self.recent_signatures) == self.repeat_ok_threshold and len(set(self.recent_signatures)) == 1:
            return True
        return False

    def reset(self) -> None:
        self.recent_signatures.clear()
        self.recent_noop_targets.clear()
        self.consecutive_errors = 0


_HASH_TIME_HMS_PATTERN = re.compile(r"\b\d{1,2}:\d{2}:\d{2}\b")
_HASH_TIME_HM_PATTERN = re.compile(r"\b\d{1,2}:\d{2}\b")
_HASH_COUNTER_PATTERN = re.compile(r"\b(?:step|day)\s+\d+\b", re.IGNORECASE)
_HASH_METRIC_PATTERN = re.compile(r"\b\d+(?:\.\d+)?\s*(?:ms|s|%)\b", re.IGNORECASE)
_EXPECT_STOPWORDS = frozenset(
    {
        "the", "and", "for", "with", "that", "this", "from", "into", "onto", "will", "should",
        "check", "see", "open", "run", "use", "get", "make", "done", "next", "now", "then",
        "step", "app", "file", "page", "tab", "window", "screen", "command", "current", "live",
    }
)
_INSTANT_TABU_ERROR_CODES = frozenset(
    {"app_already_front", "already_open_on_screen", "already_looking", "already_searched", "stale_or_invalid_id"}
)
_SIDE_EFFECT_TOOLS = frozenset({"speak", "message_an", "done_goal", "set_wallpaper", "handle_notification"})


def build_step_response_format(allowed_tools: list[str]) -> dict[str, Any]:
    """Safe GBNF json_schema for llama-server b13665 (short tool enum, args additionalProperties=True)."""
    enum_tools = list(dict.fromkeys(str(tool_item).strip() for tool_item in allowed_tools if str(tool_item).strip()))
    if not enum_tools:
        enum_tools = ["shell", "open_in_chrome", "speak", "done_goal"]
    return {
        "type": "json_schema",
        "json_schema": {
            "name": "freefall_step",
            "strict": True,
            "schema": {
                "type": "object",
                "additionalProperties": False,
                "required": ["thought", "reasoning", "expect", "tool", "args", "goal_done"],
                "properties": {
                    "thought": {"type": "string"},
                    "reasoning": {"type": "string"},
                    "expect": {"type": "string"},
                    "tool": {"type": "string", "enum": enum_tools},
                    "args": {"type": "object", "additionalProperties": True},
                    "goal_done": {"type": "boolean"},
                },
            },
        },
    }


def normalize_for_hash(text: str) -> str:
    cleaned = str(text or "").lower()
    cleaned = _HASH_TIME_HMS_PATTERN.sub(" ", cleaned)
    cleaned = _HASH_TIME_HM_PATTERN.sub(" ", cleaned)
    cleaned = _HASH_COUNTER_PATTERN.sub(" ", cleaned)
    cleaned = _HASH_METRIC_PATTERN.sub(" ", cleaned)
    return re.sub(r"\s+", " ", cleaned).strip()


def compute_workspace_mtime_sig(workspace: pathlib.Path) -> tuple[str, dict[str, int]]:
    file_sizes: dict[str, int] = {}
    digest_parts: list[str] = []
    if not workspace.exists():
        return "empty", file_sizes
    try:
        children = sorted(workspace.iterdir(), key=lambda entry: entry.name.lower())
    except OSError:
        return "empty", file_sizes
    for child in children:
        if child.name.startswith(".") or child.name == "_archive":
            continue
        if child.is_file():
            try:
                stat_info = child.stat()
                rel_key = child.name
                file_sizes[rel_key] = int(stat_info.st_size)
                digest_parts.append(f"{rel_key}:{stat_info.st_size}:{int(stat_info.st_mtime)}")
            except OSError:
                continue
        elif child.is_dir():
            try:
                sub_children = sorted(child.iterdir(), key=lambda entry: entry.name.lower())
            except OSError:
                continue
            for sub_child in sub_children[:32]:
                if sub_child.name.startswith(".") or not sub_child.is_file():
                    continue
                try:
                    stat_info = sub_child.stat()
                    rel_key = f"{child.name}/{sub_child.name}"
                    file_sizes[rel_key] = int(stat_info.st_size)
                    digest_parts.append(f"{rel_key}:{stat_info.st_size}:{int(stat_info.st_mtime)}")
                except OSError:
                    continue
    joined = "|".join(digest_parts)
    sig_hash = hashlib.sha1(joined.encode("utf-8", errors="ignore")).hexdigest()[:12]
    return sig_hash, file_sizes


def normalize_window_title_for_hash(front_window: str) -> str:
    cleaned = str(front_window or "")
    cleaned = re.sub(r"\s*[-\u2013\u2014]\s*audio\s+(playing|muted)\b", "", cleaned, flags=re.IGNORECASE)
    cleaned = re.sub(r"\s*\(audio\s+(playing|muted)\)", "", cleaned, flags=re.IGNORECASE)
    cleaned = re.sub(r"\s*[-\u2013\u2014]\s*high memory usage\b", "", cleaned, flags=re.IGNORECASE)
    return normalize_for_hash(cleaned)


def capture_state_snapshot(
    front_app: str,
    front_window: str,
    live_controls: dict[str, str],
    term_state: dict[str, Any] | str,
    workspace: pathlib.Path,
) -> dict[str, Any]:
    sorted_controls = sorted(f"{ctrl_id}:{normalize_for_hash(label)}" for ctrl_id, label in (live_controls or {}).items())
    controls_hash = hashlib.sha1("|".join(sorted_controls).encode("utf-8", errors="ignore")).hexdigest()[:12]
    if isinstance(term_state, dict):
        term_cwd = str(term_state.get("cwd") or "")
        term_exit = str(term_state.get("last_exit") if term_state.get("last_exit") is not None else "")
        term_tail = normalize_for_hash(str(term_state.get("recent_output") or "")[:80])
        term_sig = f"{term_cwd}|{term_exit}|{term_tail}"
        term_exit_val: int | None = int(term_state["last_exit"]) if term_state.get("last_exit") is not None else None
    else:
        term_sig = normalize_for_hash(str(term_state or "")[:80])
        term_exit_val = None
    ws_sig, ws_files_map = compute_workspace_mtime_sig(workspace)
    components = {
        "app": str(front_app or "").lower().strip(),
        "win": normalize_window_title_for_hash(front_window),
        "ctrls": controls_hash,
        "term": term_sig,
        "ws": ws_sig,
    }
    state_hash = hashlib.sha1(json.dumps(components, sort_keys=True).encode("utf-8")).hexdigest()[:12]
    return {
        "state_hash": state_hash,
        "app": str(front_app or "").strip(),
        "window": str(front_window or "").strip(),
        "control_count": len(live_controls or {}),
        "controls_hash": controls_hash,
        "term_sig": term_sig,
        "term_exit": term_exit_val,
        "ws_sig": ws_sig,
        "ws_files_map": ws_files_map,
    }


def _evaluate_expect_match(
    expect_text: str,
    delta_kind: str,
    actual_delta: str,
    outcome: str,
    post_window: str,
) -> bool | None:
    cleaned_expect = str(expect_text or "").strip()
    if not cleaned_expect:
        return None
    if delta_kind in {"error", "no_change"}:
        return False
    tokens = [
        token for token in re.findall(r"[a-zA-Z0-9._-]{3,}", cleaned_expect.lower())
        if token not in _EXPECT_STOPWORDS
    ]
    if not tokens:
        return True
    haystack = f"{actual_delta} {outcome} {post_window}".lower()
    return any(token in haystack for token in tokens)


def apply_visual_change_to_delta(
    delta: dict[str, Any],
    visual_diff_pct: float,
    diff_zone: list[float] | tuple[float, ...],
    outcome: str,
    post_look_text: str,
    post_window_name: str,
) -> dict[str, Any]:
    """Promote delta to changed on visual pixel diff and recompute expect_matched."""
    delta["delta_kind"] = "changed"
    zone_x = float(diff_zone[0]) if len(diff_zone) >= 1 else 0.5
    zone_y = float(diff_zone[1]) if len(diff_zone) >= 2 else 0.5
    delta["actual_delta"] = f"VISUAL_CHANGED: {visual_diff_pct:.1f}% pixels @ zone ({zone_x:.2f}, {zone_y:.2f})"
    if delta.get("expect"):
        recomputed = _evaluate_expect_match(
            str(delta.get("expect") or ""),
            "changed",
            delta["actual_delta"],
            f"{outcome} {str(post_look_text or '')[:400]}",
            str(post_window_name or ""),
        )
        delta["expect_matched"] = bool(recomputed or visual_diff_pct >= 5.0)
    return delta


def compute_state_delta(
    pre_state: dict[str, Any],
    post_state: dict[str, Any],
    tool_name: str,
    ok: bool,
    error_code: str,
    outcome: str,
    expect: str,
    no_change_streak: int = 0,
) -> dict[str, Any]:
    clean_expect = compress_text(str(expect or ""), 90)
    normalized_tool = str(tool_name or "").strip().lower()
    if not ok:
        delta_kind = "error"
        target_app = post_state.get("app") or pre_state.get("app") or "unknown"
        actual_delta = compress_text(f"ERROR: {error_code or 'failed'} ({target_app})", 160)
    else:
        changed_parts: list[str] = []
        pre_app = str(pre_state.get("app") or "")
        post_app = str(post_state.get("app") or "")
        if pre_app.lower() != post_app.lower():
            changed_parts.append(f"app {pre_app or 'none'}->{post_app or 'none'}")
        pre_win = normalize_for_hash(str(pre_state.get("window") or ""))
        post_win = normalize_for_hash(str(post_state.get("window") or ""))
        if pre_win != post_win and post_state.get("window"):
            changed_parts.append(f"win {compress_text(str(post_state.get('window') or ''), 48)}")
        ctrl_diff = int(post_state.get("control_count") or 0) - int(pre_state.get("control_count") or 0)
        if ctrl_diff != 0:
            sign = "+" if ctrl_diff > 0 else ""
            changed_parts.append(f"{sign}{ctrl_diff} controls")
        elif pre_state.get("controls_hash") != post_state.get("controls_hash"):
            changed_parts.append("controls updated")
        pre_ws: dict[str, int] = dict(pre_state.get("ws_files_map") or {})
        post_ws: dict[str, int] = dict(post_state.get("ws_files_map") or {})
        added_files = sorted(set(post_ws) - set(pre_ws))
        modified_files = sorted(name for name in (set(post_ws) & set(pre_ws)) if post_ws[name] != pre_ws[name])
        if added_files:
            first_added = added_files[0]
            changed_parts.append(f"ws +{first_added} ({post_ws[first_added]}B)")
        elif modified_files:
            first_mod = modified_files[0]
            changed_parts.append(f"ws ~{first_mod} ({post_ws[first_mod]}B)")
        elif pre_state.get("ws_sig") != post_state.get("ws_sig"):
            changed_parts.append("ws updated")
        if pre_state.get("term_sig") != post_state.get("term_sig"):
            exit_code = post_state.get("term_exit")
            changed_parts.append(f"term exit={exit_code}" if exit_code is not None else "term updated")
        if pre_state.get("state_hash") != post_state.get("state_hash") or changed_parts:
            delta_kind = "changed"
            actual_delta = compress_text("CHANGED: " + (" | ".join(changed_parts) or "state updated"), 180)
        elif normalized_tool in _SIDE_EFFECT_TOOLS:
            delta_kind = "changed"
            actual_delta = compress_text(f"CHANGED: {normalized_tool} ok ({compress_text(outcome, 60)})", 180)
        else:
            delta_kind = "no_change"
            actual_delta = f"NO_CHANGE (streak={max(1, no_change_streak + 1)})"
    expect_matched = _evaluate_expect_match(
        clean_expect,
        delta_kind,
        actual_delta,
        outcome,
        str(post_state.get("window") or ""),
    )
    return {
        "expect": clean_expect,
        "actual_delta": actual_delta,
        "delta_kind": delta_kind,
        "expect_matched": expect_matched,
        "state_hash_before": str(pre_state.get("state_hash") or ""),
        "state_hash_after": str(post_state.get("state_hash") or ""),
    }


def normalize_action_target(tool_name: str, tool_args: dict[str, Any]) -> str:
    normalized = str(tool_name or "").strip().lower()
    if normalized == "gui_open":
        return str(tool_args.get("app") or tool_args.get("url") or tool_args.get("path") or "").strip().lower()[:48]
    if normalized in {"open_in_chrome"}:
        return normalize_url_key(str(tool_args.get("url") or tool_args.get("path") or tool_args.get("filename") or ""))[:48]
    if normalized in {"write_file", "append_file", "read_file", "set_wallpaper"}:
        return str(tool_args.get("path") or tool_args.get("filename") or tool_args.get("file") or "").strip().lower()[:48]
    if normalized == "google_search":
        return normalize_for_hash(str(tool_args.get("query") or tool_args.get("q") or tool_args.get("text") or ""))[:48]
    if normalized == "shell":
        return normalize_for_hash(str(tool_args.get("command") or ""))[:48]
    if normalized in {"gui_click", "gui_type", "gui_drag"}:
        return str(tool_args.get("id") or "").strip().lower()[:24]
    if normalized == "gui_click_box":
        raw_action = str(tool_args.get("action") or "").strip().lower()
        is_select = raw_action in {"select", "select_text", "highlight"} or bool(tool_args.get("select"))
        if is_select:
            mark_raw = str(tool_args.get("mark") or tool_args.get("from_mark") or "").lstrip("#").strip()
            to_raw = str(tool_args.get("to_mark") or "").lstrip("#").strip()
            return f"select:{mark_raw}->{to_raw or mark_raw}"[:32]
        return str(tool_args.get("mark") or tool_args.get("id") or "").lstrip("#").strip().lower()[:16]
    if normalized == "gui_drag_xy":
        from_mark_raw = str(tool_args.get("from_mark") or "").lstrip("#").strip()
        to_mark_raw = str(tool_args.get("to_mark") or "").lstrip("#").strip()
        if from_mark_raw and to_mark_raw:
            return f"m{from_mark_raw}->m{to_mark_raw}"[:32]
        try:
            start_x = float(tool_args.get("x1", tool_args.get("x", 0.3)))
            start_y = float(tool_args.get("y1", tool_args.get("y", 0.4)))
            end_x = float(tool_args.get("x2", 0.7))
            end_y = float(tool_args.get("y2", 0.6))
            return f"{start_x:.2f},{start_y:.2f}->{end_x:.2f},{end_y:.2f}"
        except (TypeError, ValueError):
            return "drag_invalid"
    if normalized == "gui_press":
        return str(tool_args.get("keys") or "").strip().lower()[:24]
    if normalized in {"chat_companion", "spawn_companion"}:
        companion_name = str(tool_args.get("name") or "").strip().lower()[:16]
        companion_message = normalize_for_hash(str(tool_args.get("message") or tool_args.get("personality") or ""))[:32]
        return f"{companion_name}:{companion_message}" if companion_message else companion_name
    if normalized == "watch_video":
        target_val = str(tool_args.get("target") or tool_args.get("url") or tool_args.get("path") or "current").strip()
        chunk_val = tool_args.get("chunk")
        target_key = normalize_url_key(target_val) if "://" in target_val else target_val.lower()[:32]
        return f"{target_key}:c{chunk_val}" if chunk_val is not None else target_key
    if normalized == "listen_audio":
        return str(tool_args.get("path") or tool_args.get("file") or "").strip().lower()[:48]
    if normalized == "notebook":
        action_part = str(tool_args.get("action") or "list").strip().lower()[:12]
        path_part = str(tool_args.get("path") or "").strip().lower()[:24]
        query_part = normalize_for_hash(str(tool_args.get("query") or tool_args.get("text") or ""))[:32]
        return f"{action_part}:{path_part}:{query_part}"
    if normalized == "gui_scroll":
        return str(tool_args.get("direction") or "down").strip().lower()[:16]
    return ""


def normalize_click_context(front_app: str, chrome_url: str = "", front_window: str = "") -> str:
    app_low = str(front_app or "").strip().lower()
    if any(tok in app_low for tok in ("chrome", "safari")) and str(chrome_url or "").strip():
        raw_url = str(chrome_url).strip()
        candidate = raw_url if "://" in raw_url else f"https://{raw_url}"
        try:
            host = (urllib.parse.urlparse(candidate).netloc or "").lower().split(":", 1)[0]
        except ValueError:
            host = ""
        if host.startswith("www."):
            host = host[4:]
        if host:
            return f"web:{host}"
    return f"app:{app_low or 'unknown'}"


def quantize_click_grid(cx: float, cy: float, step: float = 0.05) -> str:
    safe_step = max(0.01, float(step))
    clamped_x = max(0.0, min(1.0, float(cx)))
    clamped_y = max(0.0, min(1.0, float(cy)))
    qx = round(clamped_x / safe_step) * safe_step
    qy = round(clamped_y / safe_step) * safe_step
    return f"{qx:.2f},{qy:.2f}"


def normalize_click_label(label: str) -> str:
    return re.sub(r"\s+", " ", str(label or "").strip().lower())[:48]


def quantize_click_box_target(tool_args: dict[str, Any], vision_boxes: list[dict[str, Any]]) -> str:
    raw_mark = str(tool_args.get("mark") or tool_args.get("id") or "").lstrip("#").strip()
    if raw_mark.isdigit() and vision_boxes:
        mark_num = int(raw_mark)
        matched_box = next((box for box in vision_boxes if int(box.get("mark", -1)) == mark_num), None)
        if matched_box is not None:
            grid_x = int(round(float(matched_box.get("cx", 0.5)) * 50))
            grid_y = int(round(float(matched_box.get("cy", 0.5)) * 50))
            return f"xy:{grid_x},{grid_y}"
    return normalize_action_target("gui_click_box", tool_args)


_INTERACTIVE_WEB_CANVAS_TOKENS = (
    "infinite craft", "neal.fun", "excalidraw", "chess", "canvas", "whiteboard",
    "figma", "draw", "paint", "sketch", "puzzle", "solitaire", "sandbox", "game",
    "geoguessr", "tldraw", "photopea", "desmos",
)


def is_interactive_web_canvas(front_window: str) -> bool:
    window_lower = str(front_window or "").lower()
    return any(token in window_lower for token in _INTERACTIVE_WEB_CANVAS_TOKENS)


_AUDIO_MEDIA_TOKENS = (
    "music", "spotify", "soundcloud", "bandcamp", "audio playing",
    "garageband", "vlc", "quicktime", "synth", "piano",
)


def is_audio_or_media_context(front_app: str, front_window: str) -> bool:
    combined = f"{front_app} {front_window}".lower()
    return any(token in combined for token in _AUDIO_MEDIA_TOKENS)


def should_skip_auto_tidy_tabs(
    front_window: str,
    last_tool: str,
    step_number: int,
    last_auto_tab_trim_step: int,
) -> bool:
    """Protect active YouTube, audio, and web-game tabs from aggressive auto-closing."""
    if (step_number - last_auto_tab_trim_step) < 8:
        return True
    if str(last_tool or "").strip().lower() in {"watch_video", "listen_audio"}:
        return True
    window_lower = str(front_window or "").lower()
    if any(token in window_lower for token in ("youtube", "audio playing", "twitch", "soundcloud", "spotify")):
        return True
    if is_interactive_web_canvas(front_window):
        return True
    return False


_ACCESS_BUTTON_LABELS = (
    "allow access", "accept all", "reject all", "get started", "i agree",
    "maybe later", "not now", "turn on", "continue", "accept", "agree",
    "allow", "confirm", "verify", "enable", "skip", "ok",
)
_ACCESS_CONTEXT_CUES = (
    "welcome", "cookie", "privacy", "terms", "permission", "access",
    "allow", "continue", "get started", "sign in", "verify", "consent",
    "setup", "notification", "location",
)
_ACCESS_STANDALONE_MAC_BUTTONS = frozenset({"continue", "get started", "allow", "allow access", "ok"})
_ACCESS_PAYWALL_PATTERN = re.compile(
    r"\b("
    r"start\s+free\s+trial|try\s+it\s+free|try\s+free|subscribe\s+now|"
    r"upgrade\s+to\s+pro|upgrade\s+to\s+premium|choose\s+your\s+plan|"
    r"unlock\s+full\s+access|free\s+trial|members\s+only|paid\s+subscription|"
    r"purchase\s+required|per\s+month|billing\s+plan|start\s+your\s+trial|"
    r"get\s+premium|join\s+now\s+to\s+listen|"
    r"accept\s+\d+\s+months?\s+free|see\s+all\s+plans|family\s+subscription|"
    r"automatically\s+renews|starting\s+on\s+\d+|creator\s+studio"
    r")\b|/month\b",
    re.IGNORECASE,
)
_ACCESS_AUTH_PATTERN = re.compile(
    r"\b("
    r"sign\s+in\s+to\s+continue|log\s+in\s+to\s+continue|create\s+an\s+account\s+to|"
    r"enter\s+verification\s+code|verify\s+your\s+email|verify\s+your\s+identity|"
    r"two-factor|enter\s+your\s+password|sign\s+in\s+with\s+apple\s+id|"
    r"login\s+required|must\s+be\s+logged\s+in|verify\s+you\s+are\s+human"
    r")\b",
    re.IGNORECASE,
)
_ACCESS_UNAVAILABLE_PATTERN = re.compile(
    r"\b("
    r"no\s+results|library\s+is\s+empty|nothing\s+here\s+yet|"
    r"not\s+available\s+in\s+your\s+country|not\s+available\s+in\s+your\s+region|"
    r"content\s+unavailable|this\s+video\s+is\s+unavailable|no\s+internet\s+connection"
    r")\b",
    re.IGNORECASE,
)


_PASSWORD_PROMPT_SUBSTRINGS: tuple[str, ...] = (
    "macos is asking for a password or a permission",
    "enter your password to continue",
    "wants to make changes",
    "wants to install your download",
    "apple music apps content installer",
    "securityagent",
    "enter your password",
    "touch id or enter password",
)


def is_macos_password_prompt(text: str) -> bool:
    """Return True when text describes a macOS password or installer authorization prompt."""
    lowered = str(text or "").lower()
    return any(marker in lowered for marker in _PASSWORD_PROMPT_SUBSTRINGS)


def is_vision_password_prompt(vision_boxes: list[dict[str, Any]] | None) -> bool:
    """Detect macOS password/installer dialogs from OCR/SoM boxes when AX is hidden by SecurityAgent."""
    labels = [
        str(box.get("label") or "").strip().lower()
        for box in (vision_boxes or [])
        if isinstance(box, dict) and str(box.get("label") or "").strip()
    ]
    if not labels:
        return False
    has_cancel = any(label == "cancel" or label.startswith("cancel ") for label in labels)
    if not has_cancel:
        return False
    prompt_markers = ("install software", "password", "wants to install", "wants to make changes")
    return any(any(marker in label for marker in prompt_markers) for label in labels)


def dismiss_macos_password_prompt(
    freefall: FreefallSocketClient,
    live_controls: dict[str, str],
    vision_boxes: list[dict[str, Any]],
) -> str:
    """Click Cancel on a macOS password/installer prompt (AX -> vision -> fresh vision -> osascript -> notify)."""
    for ctrl_id, ctrl_label in (live_controls or {}).items():
        cleaned = str(ctrl_label or "").strip().lower()
        if "cancel" in cleaned and "install" not in cleaned:
            freefall.call("click", id=ctrl_id, timeout_seconds=5.0)
            return f"clicked AX {ctrl_id} (Cancel)"

    def _click_cancel_box(boxes: list[dict[str, Any]]) -> str:
        for box in boxes:
            if not isinstance(box, dict):
                continue
            cleaned = str(box.get("label") or "").strip().lower()
            if cleaned == "cancel" or cleaned.startswith("cancel "):
                norm_x = float(box.get("cx", 0.5))
                norm_y = float(box.get("cy", 0.5))
                freefall.call("click_xy", x=norm_x, y=norm_y)
                return f"clicked #{box.get('mark', '?')} (Cancel)"
        return ""

    clicked = _click_cancel_box(vision_boxes or [])
    if clicked:
        return clicked

    fresh_vis = freefall.call("vision_look", timeout_seconds=10.0)
    if not fresh_vis.get("isError"):
        try:
            fresh_meta = json.loads(str(fresh_vis.get("text") or "{}"))
        except json.JSONDecodeError:
            fresh_meta = {}
        fresh_boxes = list(fresh_meta.get("boxes") or []) if isinstance(fresh_meta, dict) else []
        clicked = _click_cancel_box(fresh_boxes)
        if clicked:
            return f"{clicked} [fresh vision]"

    if sys.platform == "darwin":
        script = (
            'tell application "System Events"\n'
            '  if exists process "SecurityAgent" then\n'
            '    tell process "SecurityAgent" to click button "Cancel" of window 1\n'
            '    return "CLICKED"\n'
            '  end if\n'
            'end tell\n'
            'return "NONE"'
        )
        try:
            proc = subprocess.run(
                ["osascript", "-e", script],
                check=False,
                capture_output=True,
                text=True,
                timeout=4,
            )
            if proc.returncode == 0 and "CLICKED" in (proc.stdout or ""):
                return "clicked SecurityAgent Cancel via osascript"
        except (subprocess.TimeoutExpired, OSError):
            pass

    freefall.call("notify", direction="dismiss", timeout_seconds=8.0)
    return "dismissed via notify"


_PURCHASE_CTA_PATTERN = re.compile(
    r"\b("
    r"accept\s+\d+\s+(?:day|week|month|year)s?\s+free|"
    r"accept\s+free\s+trial|"
    r"start\s+(?:your\s+)?(?:free\s+)?trial|"
    r"try\s+(?:it\s+)?free|"
    r"subscribe(?:\s+now)?|"
    r"see\s+all\s+plans|"
    r"confirm\s+subscription|"
    r"upgrade\s+to\s+(?:pro|premium)|"
    r"buy(?:\s+now)?|"
    r"purchase(?:\s+now)?"
    r")\b",
    re.IGNORECASE,
)


def is_macos_paywall_sheet(
    text: str,
    vision_boxes: list[dict[str, Any]] | None = None,
    front_app: str = "",
) -> bool:
    """Return True only when a native macOS app (never a browser webpage) shows an App Store subscription sheet."""
    app_check = str(front_app or "").strip().lower()
    if not app_check:
        parsed_app, _ = parse_front_headers(str(text or ""))
        app_check = parsed_app.strip().lower()
    if "chrome" in app_check or "safari" in app_check:
        return False
    parts = [str(text or "")]
    for box in (vision_boxes or []):
        if isinstance(box, dict) and box.get("label"):
            parts.append(str(box.get("label")))
    lowered = " ".join(parts).lower()
    if re.search(r"\baccept\s+\d+\s+(?:day|week|month|year)s?\s+free\b", lowered):
        return True
    if "automatically renews" in lowered and any(
        cue in lowered for cue in ("per month", "per year", "cancel at any time", "family subscription", "free trial")
    ):
        return True
    if "family subscription" in lowered and any(
        cue in lowered for cue in ("per month", "free trial", "app store")
    ):
        return True
    if "see all plans" in lowered and any(
        cue in lowered for cue in ("accept", "free trial", "per month")
    ):
        return True
    return False


def is_sensitive_account_signin_page(
    front_app: str,
    front_window: str,
    chrome_url: str = "",
) -> bool:
    """Return True when a browser is on an Apple ID or Google account sign-in page."""
    app_low = str(front_app or "").strip().lower()
    if "chrome" not in app_low and "safari" not in app_low:
        return False
    url_low = str(chrome_url or "").strip().lower()
    win_low = str(front_window or "").strip().lower()
    sensitive_hosts = (
        "idmsa.apple.com",
        "appleid.apple.com",
        "accounts.google.com/v3/signin",
        "accounts.google.com/signin",
    )
    if any(host in url_low for host in sensitive_hosts):
        return True
    if "sign in - apple" in win_low or "sign in to apple" in win_low:
        return True
    return False


def is_browser_auth_wall_page(
    front_app: str,
    front_window: str,
    chrome_url: str = "",
) -> bool:
    """Return True when a browser is on a full-page login/signup/checkout wall that requires credentials."""
    app_low = str(front_app or "").strip().lower()
    if "chrome" not in app_low and "safari" not in app_low:
        return False
    url_low = str(chrome_url or "").strip().lower()
    if not url_low:
        return False
    if "://" not in url_low:
        url_low = "https://" + url_low
    parsed = urllib.parse.urlsplit(url_low)
    host = (parsed.netloc or "").split(":", 1)[0]
    segments = [seg for seg in (parsed.path or "").split("/") if seg]
    if not segments:
        return False
    if "paypal.com" in host and segments[0] in {"signin", "checkout", "checkoutnow", "login"}:
        return True
    if segments[0] in {"login", "signin", "sign-in", "signup", "sign-up", "register", "log-in"}:
        return True
    if len(segments) >= 2 and (segments[0], segments[1]) in {
        ("accounts", "login"),
        ("account", "login"),
        ("auth", "login"),
        ("auth", "signin"),
        ("users", "sign_in"),
    }:
        return True
    if len(segments) >= 3 and segments[0] == "i" and segments[1] == "flow" and segments[2] in {"login", "signup"}:
        return True
    if segments[0] == "oauth" and "authorize" in segments[1:]:
        return True
    return False


def is_purchase_cta_label(label: str) -> bool:
    """Return True for paid purchase, free-trial, or subscription buttons (allowing Cancel/Close/cookie accepts)."""
    cleaned = re.sub(r"\s+", " ", str(label or "")).strip().lower()
    if not cleaned:
        return False
    if cleaned in {"cancel", "close", "not now", "maybe later", "skip", "dismiss", "decline"}:
        return False
    if "cookie" in cleaned or cleaned in {"accept all", "accept cookies"}:
        return False
    return bool(_PURCHASE_CTA_PATTERN.search(cleaned))


def dismiss_macos_paywall_sheet(
    freefall: FreefallSocketClient,
    live_controls: dict[str, str],
    vision_boxes: list[dict[str, Any]],
) -> str:
    """Cancel an App Store / subscription paywall sheet (AX Cancel -> vision Cancel -> osascript -> Escape)."""
    for ctrl_id, ctrl_label in (live_controls or {}).items():
        cleaned = str(ctrl_label or "").strip().lower()
        if cleaned == "cancel" or cleaned.startswith("cancel "):
            freefall.call("click", id=ctrl_id, timeout_seconds=5.0)
            return f"clicked AX {ctrl_id} (Cancel)"

    for box in (vision_boxes or []):
        if not isinstance(box, dict):
            continue
        cleaned = str(box.get("label") or "").strip().lower()
        if cleaned == "cancel" or cleaned.startswith("cancel "):
            freefall.call("click_xy", x=float(box.get("cx", 0.5)), y=float(box.get("cy", 0.5)))
            return f"clicked #{box.get('mark', '?')} (Cancel)"

    if sys.platform == "darwin":
        script = (
            'tell application "System Events"\n'
            '  if exists process "StoreKitUIServiceMac" then\n'
            '    try\n'
            '      tell process "StoreKitUIServiceMac" to click button "Cancel" of window 1\n'
            '      return "CLICKED_SK"\n'
            '    end try\n'
            '    try\n'
            '      tell process "StoreKitUIServiceMac" to key code 53\n'
            '      return "ESC_SK"\n'
            '    end try\n'
            '  end if\n'
            'end tell\n'
            'return "NONE"'
        )
        try:
            proc = subprocess.run(
                ["osascript", "-e", script],
                check=False,
                capture_output=True,
                text=True,
                timeout=4,
            )
            if proc.returncode == 0 and any(tok in (proc.stdout or "") for tok in ("CLICKED_SK", "ESC_SK")):
                return f"osascript {proc.stdout.strip()}"
        except (subprocess.TimeoutExpired, OSError):
            pass

    freefall.call("press", keys="escape", timeout_seconds=5.0)
    return "pressed escape"


def detect_screen_access_signals(
    front_app: str,
    front_window: str,
    look_snapshot: str,
    live_controls: dict[str, str] | None = None,
    vision_boxes: list[dict[str, Any]] | None = None,
) -> tuple[str, str]:
    """Detect app-agnostic paywalls, login/verify gates, onboarding buttons, or empty states without hardcoding bans."""
    app_label = str(front_app or "this app").strip() or "this app"
    app_lower = app_label.lower()
    is_browser = "chrome" in app_lower or "safari" in app_lower
    app_slug = re.sub(r"[^a-z0-9]+", "_", app_lower).strip("_") or "app"
    control_texts = [str(label or "") for label in (live_controls or {}).values()]
    box_texts = [str(box.get("label") or "") for box in (vision_boxes or []) if isinstance(box, dict)]
    combined_blob = " ".join([str(front_window or ""), str(look_snapshot or "")[:2400], " ".join(control_texts), " ".join(box_texts)])
    combined_lower = combined_blob.lower()
    has_context_cue = any(cue in combined_lower for cue in _ACCESS_CONTEXT_CUES)

    # 0. Browser offline / network-error screen (check before button gates so 'Reload' isn't misread)
    if is_browser and any(
        marker in combined_lower
        for marker in (
            "this site can't be reached",
            "this site can\u2019t be reached",
            "err_quic_protocol_error",
            "err_internet_disconnected",
            "err_connection_refused",
            "err_name_not_resolved",
            "network error",
            "no internet",
            "dns_probe_finished",
        )
    ):
        return (
            "network_offline",
            compress_text(
                f"ACCESS_SIGNAL (network offline on {app_label}): Internet is down or blocked. "
                "Stop clicking Reload! Run 'warp-cli status' (if Unable, run 'warp-cli disconnect') in shell, "
                "OR switch to offline local coding / Mac apps until internet returns!",
                200,
            ),
        )

    # 1. Paywall / paid subscription (must run BEFORE button gate so trial/subscribe CTAs never look like onboarding)
    if _ACCESS_PAYWALL_PATTERN.search(combined_blob):
        return (
            "paywall",
            compress_text(
                f"ACCESS_SIGNAL (paywall on {app_label}): Needs a paid subscription or trial (no payment method here). "
                f"Cancel/Escape it, record in lessons/{app_slug}.md, and switch to a free alternative!",
                190,
            ),
        )

    # 2. Actionable onboarding / consent / permission / verification button
    button_candidates: list[tuple[str, str]] = []
    for control_id, raw_label in (live_controls or {}).items():
        cleaned_label = re.sub(r"\s+", " ", str(raw_label or "")).strip()
        if cleaned_label and len(cleaned_label) <= 28:
            button_candidates.append((f"[{control_id}]", cleaned_label))
    for box in (vision_boxes or []):
        if not isinstance(box, dict):
            continue
        cleaned_label = re.sub(r"\s+", " ", str(box.get("label") or "")).strip()
        mark_val = box.get("mark")
        if cleaned_label and len(cleaned_label) <= 28 and mark_val is not None:
            button_candidates.append((f"#{mark_val}", cleaned_label))

    for target_ref, label_text in button_candidates:
        label_lower = label_text.lower()
        matched_button = next(
            (button_name for button_name in _ACCESS_BUTTON_LABELS if label_lower == button_name or label_lower.startswith(button_name + " ")),
            "",
        )
        if not matched_button:
            continue
        if has_context_cue or ((not is_browser) and matched_button in _ACCESS_STANDALONE_MAC_BUTTONS):
            return (
                "action_button_gate",
                compress_text(
                    f"ACCESS_SIGNAL (button prompt on {app_label}): Found '{label_text}' at {target_ref}. "
                    "Click it to continue, accept, verify, or dismiss this prompt!",
                    190,
                ),
            )

    # 3. Login / verification gate
    if _ACCESS_AUTH_PATTERN.search(combined_blob):
        return (
            "auth_or_verify",
            compress_text(
                f"ACCESS_SIGNAL (login/verify gate on {app_label}): Asking for account login or verification. "
                f"Record this in lessons/{app_slug}.md (or ask An) and try a no-login source!",
                190,
            ),
        )

    # 4. Empty / unavailable / region-locked
    unavailable_match = _ACCESS_UNAVAILABLE_PATTERN.search(combined_blob)
    if unavailable_match:
        matched_text = unavailable_match.group(0)
        return (
            "empty_or_unavailable",
            compress_text(
                f"ACCESS_SIGNAL (unavailable on {app_label}): Screen shows '{matched_text}'. "
                f"If nothing is available here, log it in lessons/{app_slug}.md and try another source!",
                190,
            ),
        )
    return "", ""


class CycleAndTabuGuard:
    """Detects A-A, A-B-A-B, A-B-C-A-B-C cycles (including state-shifting UI oscillation), manages Tabu bans, and escalates 0..4."""

    def __init__(self, history_size: int = 16, tabu_ttl: int = TABU_TTL_STEPS) -> None:
        self.history: collections.deque[tuple[str, str]] = collections.deque(maxlen=max(6, history_size))
        self.action_history: collections.deque[str] = collections.deque(maxlen=max(6, history_size))
        self.tabu_ttl = max(2, tabu_ttl)
        self.tabu: dict[tuple[str, str], int] = {}
        self.action_fail_counts: dict[tuple[str, str], int] = {}
        self.no_change_streak = 0
        self.error_streak = 0
        self.replan_attempts = 0
        self.last_state_hash = ""
        self.modality_override_steps = 0
        self.last_cycle = ""

    def prune_tabu(self, step_number: int, current_state_hash: str) -> None:
        expired_keys = [
            key for key, expire_step in self.tabu.items()
            if expire_step <= step_number or (current_state_hash and key[0] != "*" and key[0] != current_state_hash)
        ]
        for key in expired_keys:
            self.tabu.pop(key, None)
        if current_state_hash and self.last_state_hash and current_state_hash != self.last_state_hash:
            stale_counts = [key for key in self.action_fail_counts if key[0] != current_state_hash]
            for key in stale_counts:
                self.action_fail_counts.pop(key, None)

    def is_tabu(self, state_hash: str, action_sig: str, step_number: int) -> bool:
        self.prune_tabu(step_number, state_hash)
        return (state_hash, action_sig) in self.tabu or ("*", action_sig) in self.tabu

    def tabu_summary(self, state_hash: str, step_number: int) -> list[str]:
        self.prune_tabu(step_number, state_hash)
        seen_signatures: list[str] = []
        for hash_key, action_sig in self.tabu:
            if hash_key in {state_hash, "*"} and action_sig not in seen_signatures:
                seen_signatures.append(action_sig)
                if len(seen_signatures) >= 6:
                    break
        return seen_signatures

    def detect_cycle(self) -> str:
        items = list(self.history)
        if len(items) >= 6 and items[-6:-3] == items[-3:]:
            return "3-cycle"
        if len(items) >= 4 and items[-4:-2] == items[-2:]:
            return "2-cycle"
        if len(items) >= 2 and items[-1] == items[-2]:
            return "1-repeat"
        return ""

    def detect_action_oscillation(self) -> str:
        filtered = [
            action_item
            for action_item in self.action_history
            if not action_item.startswith(("gui_scroll|", "shell|", "watch_video|", "listen_audio|"))
        ]
        if len(filtered) >= 6 and filtered[-6:-3] == filtered[-3:]:
            return "3-cycle"
        if len(filtered) >= 4 and filtered[-4:-2] == filtered[-2:] and filtered[-1] != filtered[-2]:
            return "2-cycle"
        if len(filtered) >= 3 and filtered[-3] == filtered[-2] == filtered[-1]:
            return "3-repeat"
        if len(filtered) >= 4 and filtered[-5:].count(filtered[-1]) >= 3:
            return "3-repeat"
        return ""

    def record_step(
        self,
        step_number: int,
        state_hash: str,
        post_state_hash: str,
        tool_name: str,
        target_norm: str,
        delta_kind: str,
        error_code: str,
    ) -> dict[str, Any]:
        action_signature = f"{str(tool_name or '').strip().lower()}|{str(target_norm or '').strip().lower()}"
        pair_key = (state_hash, action_signature)
        self.prune_tabu(step_number, state_hash)
        self.history.append(pair_key)
        self.action_history.append(action_signature)
        self.last_state_hash = post_state_hash or state_hash
        cycle_kind = self.detect_cycle()
        oscillation_kind = self.detect_action_oscillation()
        self.last_cycle = cycle_kind or oscillation_kind
        newly_tabued = False

        if delta_kind == "changed" and oscillation_kind:
            recent_items = [
                action_item
                for action_item in self.action_history
                if not action_item.startswith(("gui_scroll|", "shell|", "watch_video|", "listen_audio|"))
            ]
            if oscillation_kind == "3-repeat" and recent_items:
                tabu_targets = {recent_items[-1]}
            else:
                tabu_targets = set(recent_items[-3:] if oscillation_kind == "3-cycle" else recent_items[-2:])
            for target_signature in tabu_targets:
                self.tabu[(state_hash, target_signature)] = step_number + self.tabu_ttl
                if post_state_hash:
                    self.tabu[(post_state_hash, target_signature)] = step_number + self.tabu_ttl
                self.tabu[("*", target_signature)] = step_number + 7
            self.modality_override_steps = 2
            persistent_oscillation = (
                len(recent_items) >= 6
                and (
                    (recent_items[-6:-4] == recent_items[-4:-2] == recent_items[-2:])
                    or (recent_items[-6:-3] == recent_items[-3:])
                )
            )
            osc_escalation = 3 if (self.replan_attempts >= 1 or persistent_oscillation) else 2
            return {
                "cycle": oscillation_kind,
                "escalation_level": osc_escalation,
                "newly_tabued": True,
                "action_sig": action_signature,
            }

        if delta_kind == "changed" and state_hash != post_state_hash:
            self.no_change_streak = 0
            self.error_streak = 0
            self.replan_attempts = 0
            self.action_fail_counts.pop(pair_key, None)
            self.prune_tabu(step_number, post_state_hash)
            if self.modality_override_steps > 0:
                self.modality_override_steps = max(0, self.modality_override_steps - 1)
            return {"cycle": "", "escalation_level": 0, "newly_tabued": False, "action_sig": action_signature}

        if delta_kind == "changed":
            self.no_change_streak = 0
            self.error_streak = 0
            self.replan_attempts = 0
            if self.modality_override_steps > 0:
                self.modality_override_steps = max(0, self.modality_override_steps - 1)
            return {"cycle": "", "escalation_level": 0, "newly_tabued": False, "action_sig": action_signature}

        if delta_kind == "error":
            self.error_streak += 1
            self.no_change_streak = 0
        else:
            self.no_change_streak += 1
            self.error_streak = 0

        fail_count = self.action_fail_counts.get(pair_key, 0) + 1
        self.action_fail_counts[pair_key] = fail_count
        if error_code in _INSTANT_TABU_ERROR_CODES or fail_count >= 2:
            self.tabu[pair_key] = step_number + self.tabu_ttl
            newly_tabued = True

        if self.replan_attempts >= 1 and (cycle_kind or self.error_streak >= 3 or self.no_change_streak >= 3):
            escalation_level = 4
        elif cycle_kind in {"2-cycle", "3-cycle"} or self.error_streak >= 3:
            escalation_level = 3
        elif cycle_kind == "1-repeat" or self.no_change_streak >= 2 or newly_tabued:
            escalation_level = 2
            self.modality_override_steps = 2
        else:
            escalation_level = 1

        if self.modality_override_steps > 0 and escalation_level == 1:
            self.modality_override_steps = max(0, self.modality_override_steps - 1)
        return {
            "cycle": cycle_kind,
            "escalation_level": escalation_level,
            "newly_tabued": newly_tabued,
            "action_sig": action_signature,
        }

    def note_replan(self) -> None:
        self.replan_attempts += 1

    def reset_after_pivot(self) -> None:
        self.history.clear()
        self.action_history.clear()
        self.action_fail_counts.clear()
        self.no_change_streak = 0
        self.error_streak = 0
        self.replan_attempts = 0
        self.modality_override_steps = 0
        self.last_cycle = ""


_VISION_SOURCE_PRIORITY = {"cdp": 4, "ax": 3, "ocr": 2, "yolo": 1}
_VISUAL_GOAL_CATEGORIES = frozenset(
    {"social_media_doomscroll", "weird_browser_games", "unhinged_art_and_media", "mac_app_gremlin"}
)
_BUILD_DOM_TREE_JS = (
    "(() => { const out = []; const vw = Math.max(1, window.innerWidth); const vh = Math.max(1, window.innerHeight);"
    " const seen = new Set(); const sel = 'a,button,input,textarea,select,[role=button],[role=link],[role=tab],[contenteditable=true]';"
    " function walk(root, depth) { if (!root || depth > 4 || out.length >= 60) return;"
    " let els = []; try { els = root.querySelectorAll(sel); } catch (e) { return; }"
    " for (const el of els) { if (seen.has(el) || out.length >= 60) continue; seen.add(el);"
    " const r = el.getBoundingClientRect(); if (r.width < 10 || r.height < 10 || r.bottom < 0 || r.top > vh || r.right < 0 || r.left > vw) continue;"
    " const st = getComputedStyle(el); if (st.visibility === 'hidden' || st.display === 'none' || parseFloat(st.opacity) < 0.05) continue;"
    " const cx = Math.min(vw - 1, Math.max(0, r.left + r.width / 2)); const cy = Math.min(vh - 1, Math.max(0, r.top + r.height / 2));"
    " const topEl = document.elementFromPoint(cx, cy); if (topEl && topEl !== el && !el.contains(topEl) && !topEl.contains(el)) continue;"
    " const lbl = (el.getAttribute('aria-label') || el.innerText || el.getAttribute('placeholder') || el.getAttribute('title') || el.tagName).replace(/\\s+/g,' ').trim().slice(0,48);"
    " if (!lbl) continue; out.push({label: lbl, x: r.left / vw, y: r.top / vh, w: r.width / vw, h: r.height / vh}); }"
    " for (const node of (root.querySelectorAll('*') || [])) { if (node.shadowRoot) walk(node.shadowRoot, depth + 1); } }"
    " walk(document, 0); return JSON.stringify(out); })()"
)


def _ws_eval_cdp(ws_url: str, expression: str, timeout_seconds: float = 2.5) -> str:
    parsed = urllib.parse.urlparse(ws_url)
    host = parsed.hostname or "127.0.0.1"
    port = parsed.port or 9222
    path = parsed.path or "/"
    if parsed.query:
        path = f"{path}?{parsed.query}"
    ws_key = base64.b64encode(os.urandom(16)).decode("ascii")
    handshake = (
        f"GET {path} HTTP/1.1\r\n"
        f"Host: {host}:{port}\r\n"
        "Upgrade: websocket\r\n"
        "Connection: Upgrade\r\n"
        f"Sec-WebSocket-Key: {ws_key}\r\n"
        "Sec-WebSocket-Version: 13\r\n\r\n"
    ).encode("ascii")
    with socket.create_connection((host, port), timeout=timeout_seconds) as sock:
        sock.settimeout(timeout_seconds)
        sock.sendall(handshake)
        header_buf = b""
        while b"\r\n\r\n" not in header_buf:
            chunk = sock.recv(4096)
            if not chunk:
                return ""
            header_buf += chunk
        payload_bytes = json.dumps(
            {"id": 1, "method": "Runtime.evaluate", "params": {"expression": expression, "returnByValue": True}}
        ).encode("utf-8")
        mask = os.urandom(4)
        length = len(payload_bytes)
        if length < 126:
            header = struct.pack("!BB", 0x81, 0x80 | length)
        elif length < 65536:
            header = struct.pack("!BBH", 0x81, 0x80 | 126, length)
        else:
            header = struct.pack("!BBQ", 0x81, 0x80 | 127, length)
        masked = bytes(byte_val ^ mask[byte_index % 4] for byte_index, byte_val in enumerate(payload_bytes))
        sock.sendall(header + mask + masked)
        raw_stream = header_buf.split(b"\r\n\r\n", 1)[1]
        for _ in range(8):
            while len(raw_stream) < 2:
                more = sock.recv(4096)
                if not more:
                    return ""
                raw_stream += more
            frame_len = raw_stream[1] & 0x7F
            offset = 2
            if frame_len == 126:
                while len(raw_stream) < 4:
                    raw_stream += sock.recv(4096)
                frame_len = struct.unpack("!H", raw_stream[2:4])[0]
                offset = 4
            elif frame_len == 127:
                while len(raw_stream) < 10:
                    raw_stream += sock.recv(4096)
                frame_len = struct.unpack("!Q", raw_stream[2:10])[0]
                offset = 10
            while len(raw_stream) < offset + frame_len:
                more = sock.recv(8192)
                if not more:
                    return ""
                raw_stream += more
            frame_payload = raw_stream[offset : offset + frame_len]
            raw_stream = raw_stream[offset + frame_len :]
            try:
                reply_obj = json.loads(frame_payload.decode("utf-8", errors="replace"))
                if reply_obj.get("id") == 1:
                    return str(((reply_obj.get("result") or {}).get("result") or {}).get("value") or "")
            except json.JSONDecodeError:
                continue
    return ""


def query_chrome_cdp_boxes(port: int = 9222, timeout_seconds: float = 1.5) -> list[dict[str, Any]]:
    try:
        with urllib.request.urlopen(f"http://127.0.0.1:{port}/json/list", timeout=timeout_seconds) as response:
            pages = json.loads(response.read().decode("utf-8", errors="replace"))
        active_page = next(
            (page for page in pages if isinstance(page, dict) and page.get("type") == "page" and page.get("webSocketDebuggerUrl")),
            None,
        )
        if active_page is None:
            return []
        raw_boxes = _ws_eval_cdp(str(active_page["webSocketDebuggerUrl"]), _BUILD_DOM_TREE_JS, timeout_seconds=timeout_seconds)
        if not raw_boxes:
            return []
        parsed = json.loads(raw_boxes)
        return parsed if isinstance(parsed, list) else []
    except Exception:
        return []


def flip_vision_y(origin_y: float, box_height: float) -> float:
    return max(0.0, min(1.0, 1.0 - (float(origin_y) + float(box_height))))


def norm_to_logical_point(norm_x: float, norm_y: float, win_frame: dict[str, float]) -> tuple[float, float]:
    clamped_x = max(0.0, min(1.0, float(norm_x)))
    clamped_y = max(0.0, min(1.0, float(norm_y)))
    return (
        float(win_frame.get("x", 0.0)) + clamped_x * float(win_frame.get("w", 1470.0)),
        float(win_frame.get("y", 0.0)) + clamped_y * float(win_frame.get("h", 956.0)),
    )


def compute_box_iou(box_a: dict[str, Any], box_b: dict[str, Any]) -> float:
    left_a, top_a = float(box_a.get("x", 0.0)), float(box_a.get("y", 0.0))
    width_a, height_a = float(box_a.get("w", 0.0)), float(box_a.get("h", 0.0))
    left_b, top_b = float(box_b.get("x", 0.0)), float(box_b.get("y", 0.0))
    width_b, height_b = float(box_b.get("w", 0.0)), float(box_b.get("h", 0.0))
    inter_left = max(left_a, left_b)
    inter_top = max(top_a, top_b)
    inter_right = min(left_a + width_a, left_b + width_b)
    inter_bottom = min(top_a + height_a, top_b + height_b)
    inter_w = max(0.0, inter_right - inter_left)
    inter_h = max(0.0, inter_bottom - inter_top)
    inter_area = inter_w * inter_h
    if inter_area <= 0.0:
        return 0.0
    union_area = width_a * height_a + width_b * height_b - inter_area
    return inter_area / union_area if union_area > 0.0 else 0.0


def merge_and_dedupe_boxes(
    boxes: list[dict[str, Any]],
    max_count: int = 30,
    iou_threshold: float = 0.6,
) -> list[dict[str, Any]]:
    ranked = sorted(
        boxes,
        key=lambda item: (
            -_VISION_SOURCE_PRIORITY.get(str(item.get("source") or "").lower(), 0),
            float(item.get("w", 1.0)) * float(item.get("h", 1.0)),
        ),
    )
    kept: list[dict[str, Any]] = []
    for candidate in ranked:
        if any(compute_box_iou(existing, candidate) > iou_threshold for existing in kept):
            continue
        bx = max(0.0, min(1.0, float(candidate.get("x", 0.0))))
        by = max(0.0, min(1.0, float(candidate.get("y", 0.0))))
        bw = max(0.0, min(1.0 - bx, float(candidate.get("w", 0.0))))
        bh = max(0.0, min(1.0 - by, float(candidate.get("h", 0.0))))
        mid_x = bx + bw * 0.5
        mid_y = by + bh * 0.5
        zone = "TOP/NAV" if mid_y < 0.14 else ("SIDEBAR" if (mid_x < 0.18 or mid_x > 0.82) else "FEED/MAIN")
        kept.append(
            {
                **candidate,
                "mark": len(kept) + 1,
                "x": bx,
                "y": by,
                "w": bw,
                "h": bh,
                "cx": mid_x,
                "cy": mid_y,
                "zone": str(candidate.get("zone") or zone),
            }
        )
        if len(kept) >= max_count:
            break
    return kept


def compute_dhash_and_tile_mse(
    gray_before: list[int],
    gray_after: list[int],
    grid_size: int = 32,
) -> dict[str, Any]:
    expected = grid_size * grid_size
    if len(gray_before) != expected or len(gray_after) != expected:
        return {"visual_changed": True, "visual_diff_pct": 100.0, "visual_diff_zone": [0.5, 0.5], "hamming": 64}

    def calc_dhash(pixels: list[int]) -> int:
        hash_val = 0
        bit_pos = 0
        for row in range(8):
            row_y = min(grid_size - 1, row * (grid_size // 8) + 2)
            for col in range(8):
                left_x = min(grid_size - 2, col * 3 + 2)
                if pixels[row_y * grid_size + left_x] > pixels[row_y * grid_size + left_x + 1]:
                    hash_val |= 1 << bit_pos
                bit_pos += 1
        return hash_val

    hash_before = calc_dhash(gray_before)
    hash_after = calc_dhash(gray_after)
    hamming = (hash_before ^ hash_after).bit_count()
    changed_pixels = sum(1 for val_a, val_b in zip(gray_before, gray_after) if abs(val_a - val_b) >= 12)
    diff_pct = round((changed_pixels / expected) * 100.0, 2)
    tile_step = max(1, grid_size // 8)
    best_mse = 0.0
    best_zone = [0.5, 0.5]
    for tile_y in range(8):
        for tile_x in range(8):
            energy = 0.0
            count = 0
            for dy in range(tile_step):
                for dx in range(tile_step):
                    sample_index = (tile_y * tile_step + dy) * grid_size + (tile_x * tile_step + dx)
                    delta = float(gray_after[sample_index] - gray_before[sample_index])
                    energy += delta * delta
                    count += 1
            mse = energy / max(1, count)
            if mse > best_mse:
                best_mse = mse
                best_zone = [round((tile_x + 0.5) / 8.0, 2), round((tile_y + 0.5) / 8.0, 2)]
    return {
        "visual_changed": diff_pct >= 0.35 or hamming >= 4,
        "visual_diff_pct": diff_pct,
        "visual_diff_zone": best_zone,
        "hamming": hamming,
    }


def map_region_focus_coords(norm_x: float, norm_y: float, zoom_rect: list[float]) -> tuple[float, float]:
    if len(zoom_rect) != 4:
        return (max(0.0, min(1.0, norm_x)), max(0.0, min(1.0, norm_y)))
    origin_x, origin_y, width, height = (float(item) for item in zoom_rect)
    mapped_x = origin_x + max(0.0, min(1.0, float(norm_x))) * width
    mapped_y = origin_y + max(0.0, min(1.0, float(norm_y))) * height
    return (max(0.0, min(1.0, mapped_x)), max(0.0, min(1.0, mapped_y)))


_CHROME_TOOLBAR_LABELS = (
    "address and search bar",
    "opens in side panel",
    "side panel",
    "search tabs",
    "new tab",
    "reload this page",
    "google chrome",
    "bookmarks",
    "ask google",
    "adguard",
    "proton pass",
    "extensions",
    "check for updates",
)


def _is_verified_search_box(box_item: dict[str, Any]) -> bool:
    label_lower = str(box_item.get("label") or "").strip().lower()
    if any(blocked in label_lower for blocked in ("search tabs", "clear search")):
        return False
    return any(
        token in label_lower
        for token in ("search", "textfield", "text field", "combobox", "searchfield", "textbox", "input")
    )


def _parse_bool_arg(value: Any, default: bool = False) -> bool:
    if value is None:
        return default
    if isinstance(value, bool):
        return value
    if isinstance(value, (int, float)):
        return bool(value)
    cleaned = str(value).strip().lower()
    if cleaned in {"true", "1", "yes", "y", "on"}:
        return True
    if cleaned in {"false", "0", "no", "n", "off", ""}:
        return False
    return default


def filter_chrome_toolbar_vision_boxes(
    front_app: str,
    front_window: str,
    boxes: list[dict[str, Any]],
    zoom_active: bool = False,
) -> list[dict[str, Any]]:
    """Hide Chrome top-bar/omnibox SoM boxes when already on a real webpage."""
    if not boxes or zoom_active or "chrome" not in str(front_app or "").strip().lower():
        return list(boxes)
    window_lower = str(front_window or "").strip().lower()
    if (
        not window_lower
        or window_lower in {"google chrome", "new tab", "new tab - google chrome", "untitled", "untitled - google chrome"}
        or window_lower.startswith("new tab")
        or "about:blank" in window_lower
    ):
        return list(boxes)
    kept_boxes: list[dict[str, Any]] = []
    for box_item in boxes:
        source_name = str(box_item.get("source") or "").strip().lower()
        if source_name == "cdp":
            kept_boxes.append(box_item)
            continue
        center_x = float(box_item.get("cx", 0.5))
        center_y = float(box_item.get("cy", 0.5))
        label_lower = str(box_item.get("label") or "").strip().lower()
        if center_y < 0.068:
            continue
        if center_y < 0.11 and any(token in label_lower for token in _CHROME_TOOLBAR_LABELS):
            continue
        if center_x < 0.092:
            if (
                label_lower in {"", "icon", "close", "new tab", "tab", "tabs", "button", "image", "el"}
                or any(tok in label_lower for tok in ("new tab", "close tab", "search tabs"))
            ):
                continue
            tagged_box = dict(box_item)
            tagged_box["is_chrome_tab"] = True
            tagged_box["zone"] = "CHROME TABS"
            kept_boxes.append(tagged_box)
            continue
        kept_boxes.append(box_item)
    return kept_boxes if kept_boxes else list(boxes)


def format_affordance_zones(
    boxes: list[dict[str, Any]],
    clicked_labels: set[str] | None = None,
    canvas_hint: bool = False,
    tabued_marks: set[int] | None = None,
    bad_clicks: dict[tuple[str, str], int] | None = None,
) -> str:
    if not boxes:
        return "[CANVAS] no AX controls, free area (0.20..0.80, 0.20..0.85) -> gui_drag_xy / gui_double_click_xy"
    seen_labels = {item.lower() for item in (clicked_labels or set())}
    skipped_marks = tabued_marks or set()
    bad_lookup = bad_clicks or {}
    healthy_grouped: dict[str, list[str]] = {"TOP/NAV": [], "FEED/MAIN": [], "SIDEBAR": [], "CHROME TABS": []}
    bad_grouped: dict[str, list[tuple[int, str]]] = {"TOP/NAV": [], "FEED/MAIN": [], "SIDEBAR": [], "CHROME TABS": []}
    for box in boxes[:30]:
        if int(box.get("mark") or 0) in skipped_marks:
            continue
        is_chrome_tab = bool(box.get("is_chrome_tab"))
        zone = "CHROME TABS" if is_chrome_tab else str(box.get("zone") or "FEED/MAIN").upper()
        if zone not in healthy_grouped:
            zone = "FEED/MAIN"
        raw_label = str(box.get("label") or box.get("source") or "el")
        label = compress_text(raw_label, 34)
        cx_val = float(box.get("cx", 0.5))
        cy_val = float(box.get("cy", 0.5))
        fail_count = int(bad_lookup.get((normalize_click_label(raw_label), quantize_click_grid(cx_val, cy_val)), 0))
        if is_chrome_tab:
            entry_prefix = f"#{box['mark']} [TAB] \"{label}\" ({cx_val:.2f},{cy_val:.2f})"
            new_tag = ""
        else:
            entry_prefix = f"#{box['mark']} {box.get('source', 'ax')} \"{label}\" ({cx_val:.2f},{cy_val:.2f})"
            new_tag = " *new*" if label.lower() not in seen_labels else ""
        if fail_count >= 2:
            bad_grouped[zone].append((fail_count, f"{entry_prefix} [avoid: dead {fail_count}x]"))
        else:
            healthy_grouped[zone].append(f"{entry_prefix}{new_tag}")
    lines: list[str] = []
    for zone_name in ("TOP/NAV", "FEED/MAIN", "SIDEBAR", "CHROME TABS"):
        healthy_items = healthy_grouped[zone_name]
        kept_bad = [
            item
            for fail_count, item in bad_grouped[zone_name]
            if not (fail_count >= 3 and len(healthy_items) >= 3)
        ]
        combined = (healthy_items + kept_bad)[:8]
        if combined:
            lines.append(f"[{zone_name}] " + " | ".join(combined))
    if canvas_hint:
        lines.append("[CANVAS] free area (0.20..0.80, 0.20..0.85) -> gui_drag_xy / gui_double_click_xy")
    return "\n".join(lines)


def validate_step_decision(decision: Any, allowed_tools: list[str]) -> tuple[bool, str]:
    if not isinstance(decision, dict):
        return False, "decision is not a JSON object"
    tool_name = str(decision.get("tool") or "").strip()
    if not tool_name:
        return False, "missing tool field"
    if allowed_tools and tool_name not in allowed_tools:
        return False, f"tool '{tool_name}' not in allowed_tools {allowed_tools}"
    if not isinstance(decision.get("args"), dict):
        return False, "args must be a JSON object"
    return True, ""


def attach_image_suffix(
    messages: list[dict[str, Any]],
    active_mode: str,
    image_b64: str,
    zoom_active: bool = False,
) -> list[dict[str, Any]]:
    """Attach strictly ONE JPEG at the END of the final user message; never in CODE_MODE."""
    if not image_b64 or not messages:
        return messages
    if active_mode == "CODE_MODE" and not zoom_active:
        return messages
    updated = [dict(item) for item in messages]
    last_message = dict(updated[-1])
    if isinstance(last_message.get("content"), str):
        last_message["content"] = [
            {"type": "text", "text": last_message["content"]},
            {"type": "image_url", "image_url": {"url": f"data:image/jpeg;base64,{image_b64}"}},
        ]
    updated[-1] = last_message
    return updated


def select_mode_and_allowed_tools(
    front_app: str,
    live_controls: dict[str, str],
    has_notifications: bool,
    guard: CycleAndTabuGuard,
    state_hash: str,
    step_number: int = 0,
    goal_category: str = "",
    escalation_level: int = 0,
    vision_enabled: bool = False,
    loneliness: int = 0,
    companion_exists: bool = False,
    front_window: str = "",
    can_email_an: bool = False,
    window_cluttered: bool = False,
) -> tuple[str, list[str]]:
    """Select active mode and 3-8 dynamically masked tools safe for llama-server json_schema enum."""
    app_lower = str(front_app or "").strip().lower()
    window_lower = str(front_window or "").strip().lower()
    in_browser_app = "chrome" in app_lower or "safari" in app_lower
    is_visual_goal = str(goal_category or "").strip().lower() in _VISUAL_GOAL_CATEGORIES
    if guard.modality_override_steps > 0:
        active_mode = "META_MODE"
        if in_browser_app and (live_controls or vision_enabled):
            tools = (
                ["gui_click_box", "gui_drag_xy", "gui_type", "gui_scroll", "gui_open", "gui_press", "shell", "done_goal"]
                if vision_enabled
                else ["gui_click", "gui_type", "gui_open", "gui_press", "shell", "done_goal"]
            )
        else:
            tools = ["gui_open", "gui_type", "shell", "notebook", "open_in_chrome", "gui_press", "done_goal"]
    elif in_browser_app:
        active_mode = "BROWSER_MODE"
        if vision_enabled:
            if is_interactive_web_canvas(front_window):
                tools = ["gui_click_box", "gui_drag_xy", "gui_scroll", "gui_type", "gui_press", "gui_open", "google_search", "done_goal"]
            else:
                tools = ["gui_click_box", "notebook", "gui_scroll", "gui_type", "gui_press", "gui_open", "google_search", "done_goal"]
        elif live_controls:
            tools = ["gui_scroll", "gui_click", "gui_type", "open_in_chrome", "google_search", "tidy_up", "done_goal"]
        else:
            tools = ["gui_scroll", "open_in_chrome", "google_search", "gui_press", "shell", "tidy_up", "done_goal"]
        if ("youtube" in window_lower or "video" in window_lower) and "watch_video" not in tools:
            if "google_search" in tools:
                tools[tools.index("google_search")] = "watch_video"
            elif len(tools) < 8:
                tools.append("watch_video")
    elif "code" in app_lower or "terminal" in app_lower:
        active_mode = "CODE_MODE"
        tools = ["shell", "write_file", "open_in_chrome", "gui_open", "notebook", "inspect_file", "done_goal"]
    else:
        active_mode = "GUI_MODE"
        if vision_enabled:
            tools = ["gui_click_box", "gui_click_xy", "gui_drag_xy", "gui_type", "gui_press", "gui_open", "notebook", "done_goal"]
        elif live_controls:
            tools = ["gui_click", "gui_type", "gui_drag", "gui_press", "shell", "open_in_chrome", "done_goal"]
        else:
            # Freeform or 0-control canvas: drop gui_click, gui_type, and gui_open
            tools = ["gui_drag", "gui_press", "shell", "open_in_chrome", "done_goal"]

    def _pick_evictable_tool_index(current_tools: list[str], protected_set: set[str]) -> int | None:
        for candidate_name in ("open_in_chrome", "gui_click_xy", "gui_drag_xy", "gui_press", "notebook"):
            if candidate_name in current_tools and candidate_name not in protected_set:
                return current_tools.index(candidate_name)
        return next(
            (tool_index for tool_index in range(len(current_tools) - 1, -1, -1) if current_tools[tool_index] not in protected_set),
            None,
        )

    # Unlock companion and message_an across modes while keeping core input tools intact.
    protected_tools = {"done_goal", "shell", "gui_click_box", "gui_open", "google_search", "gui_type", "gui_scroll"}
    if "gui_open" not in tools:
        protected_tools = protected_tools | {"open_in_chrome"}
    if is_interactive_web_canvas(front_window):
        protected_tools = protected_tools | {"gui_drag_xy"}
    if "youtube" in window_lower or "video" in window_lower:
        protected_tools = protected_tools | {"watch_video"}
    if is_audio_or_media_context(front_app, front_window) and active_mode in {"BROWSER_MODE", "GUI_MODE"}:
        if "listen_audio" not in tools:
            if len(tools) >= 8:
                replace_index = _pick_evictable_tool_index(tools, protected_tools)
                if replace_index is not None:
                    tools[replace_index] = "listen_audio"
            else:
                tools.insert(max(0, len(tools) - 1), "listen_audio")
        if "listen_audio" in tools:
            protected_tools = protected_tools | {"listen_audio"}
    if int(loneliness) >= 72 and can_email_an and "message_an" not in tools:
        if len(tools) >= 8:
            replace_index = _pick_evictable_tool_index(tools, protected_tools)
            if replace_index is not None:
                tools[replace_index] = "message_an"
        else:
            tools.insert(max(0, len(tools) - 1), "message_an")
        if "message_an" in tools:
            protected_tools = protected_tools | {"message_an"}
    if window_cluttered and "tidy_up" not in tools:
        if len(tools) >= 8:
            replace_index = _pick_evictable_tool_index(tools, protected_tools)
            if replace_index is not None:
                tools[replace_index] = "tidy_up"
        else:
            tools.insert(max(0, len(tools) - 1), "tidy_up")

    # Anti-Code-Bias (Agent S3 / CoAct-1): lock code tools on visual goals until escalation_level >= 2.
    if vision_enabled and is_visual_goal and escalation_level < 2 and active_mode != "CODE_MODE":
        tools = [item for item in tools if item not in {"write_file", "append_file", "shell"}]

    tabued = set(guard.tabu_summary(state_hash, step_number))
    filtered: list[str] = []
    for tool_item in tools:
        if tool_item == "gui_open" and (
            f"gui_open|{app_lower}" in tabued or (active_mode == "GUI_MODE" and not vision_enabled and not live_controls)
        ):
            continue
        if tool_item == "gui_look" and "gui_look|" in tabued:
            continue
        if tool_item == "google_search" and any(entry.startswith("google_search|") for entry in tabued):
            continue
        if (
            tool_item == "gui_click_box"
            and (active_mode == "META_MODE" or escalation_level >= 3)
            and any(entry.startswith("gui_click_box|") for entry in tabued)
        ):
            continue
        filtered.append(tool_item)

    if has_notifications and "handle_notification" not in filtered:
        if len(filtered) >= 8:
            filtered = filtered[:-1]
        filtered.insert(0, "handle_notification")

    fallback_pool = (
        ("gui_click_xy", "gui_drag_xy", "gui_press", "done_goal")
        if (vision_enabled and is_visual_goal and escalation_level < 2)
        else ("shell", "open_in_chrome", "gui_press", "done_goal")
    )
    for fallback_tool in fallback_pool:
        if len(filtered) >= 3:
            break
        if fallback_tool not in filtered:
            filtered.append(fallback_tool)
    return active_mode, filtered[:8]


_RETIRED_SKILL_TOOLS = frozenset({"speak", "chat_companion", "spawn_companion"})


def _is_retired_skill_payload(slug: str, triggers: list[str] | tuple[str, ...] | None, steps_or_cmd: str) -> bool:
    """Return True when a skill references tools removed from Freefall."""
    clean_slug = str(slug or "").strip().lower()
    if clean_slug.startswith(("seq-speak-", "seq-chat-companion-", "seq-spawn-companion-")):
        return True
    lowered_triggers = {str(item or "").strip().lower() for item in (triggers or [])}
    if lowered_triggers & _RETIRED_SKILL_TOOLS:
        return True
    cmd_lower = str(steps_or_cmd or "").strip().lower()
    return any(
        re.search(rf"\b{re.escape(tool_name)}\b", cmd_lower)
        for tool_name in _RETIRED_SKILL_TOOLS
    )


class SkillStore:
    """Verified EvoSkill-GUI library under memory/skills/<slug>/skill.json with shadowing caps."""

    def __init__(self, memory_dir: pathlib.Path, max_active: int = MAX_ACTIVE_SKILLS) -> None:
        self.skills_dir = memory_dir / "skills"
        self.retired_dir = self.skills_dir / "_retired"
        self.max_active = max(1, max_active)
        self.skills_dir.mkdir(parents=True, exist_ok=True)
        self.retired_dir.mkdir(parents=True, exist_ok=True)

    @staticmethod
    def _slugify(value: str) -> str:
        slug = re.sub(r"[^a-z0-9]+", "-", str(value or "").lower()).strip("-")
        return slug[:48] or "skill"

    def _active_skill_dirs(self) -> list[pathlib.Path]:
        return sorted(
            child for child in self.skills_dir.iterdir()
            if child.is_dir() and child.name != "_retired" and (child / "skill.json").is_file()
        )

    def _retire_dir(self, skill_dir: pathlib.Path) -> None:
        dest = self.retired_dir / skill_dir.name
        if dest.exists():
            shutil.rmtree(dest, ignore_errors=True)
        try:
            skill_dir.rename(dest)
        except OSError:
            shutil.rmtree(skill_dir, ignore_errors=True)

    def _load_skill(self, skill_dir: pathlib.Path) -> dict[str, Any] | None:
        try:
            data = json.loads((skill_dir / "skill.json").read_text(encoding="utf-8"))
            return data if isinstance(data, dict) else None
        except (OSError, json.JSONDecodeError):
            return None

    def record_verified_skill(
        self,
        slug: str,
        app: str,
        triggers: list[str],
        precondition: str,
        steps_or_cmd: str,
        postcondition_check: str,
        delta_kind: str,
        verified_proof: bool,
        step: int,
        origin: str = "local_exec",
        error_fingerprint: str = "",
    ) -> bool:
        if delta_kind != "changed" or not verified_proof:
            return False
        if origin not in ALLOWED_PITFALL_ORIGINS:
            return False
        if _is_retired_skill_payload(slug, triggers, steps_or_cmd):
            return False
        clean_slug = self._slugify(slug)
        skill_dir = self.skills_dir / clean_slug
        skill_file = skill_dir / "skill.json"
        if skill_file.is_file():
            existing = self._load_skill(skill_dir) or {}
            existing["wins"] = int(existing.get("wins") or 0) + 1
            existing["last_used_step"] = int(step)
            existing["steps_or_cmd"] = compress_text(steps_or_cmd, 200)
            if error_fingerprint:
                existing["error_fingerprint"] = str(error_fingerprint)
            skill_file.write_text(json.dumps(existing, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
            self.prune_skills()
            return True
        skill_dir.mkdir(parents=True, exist_ok=True)
        payload = {
            "slug": clean_slug,
            "app": (app or "*").strip().lower(),
            "triggers": [compress_text(str(item), 32).lower() for item in triggers[:6] if str(item).strip()],
            "precondition": compress_text(precondition, 100),
            "steps_or_cmd": compress_text(steps_or_cmd, 200),
            "postcondition_check": compress_text(postcondition_check, 100),
            "error_fingerprint": str(error_fingerprint or ""),
            "wins": 1,
            "fails": 0,
            "origin": origin,
            "created_step": int(step),
            "last_used_step": int(step),
        }
        skill_file.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        self.prune_skills()
        return True

    def record_skill_outcome(self, slug: str, succeeded: bool, step: int) -> None:
        clean_slug = self._slugify(slug)
        skill_dir = self.skills_dir / clean_slug
        skill_file = skill_dir / "skill.json"
        if not skill_file.is_file():
            return
        data = self._load_skill(skill_dir)
        if data is None:
            return
        if succeeded:
            data["wins"] = int(data.get("wins") or 0) + 1
        else:
            data["fails"] = int(data.get("fails") or 0) + 1
        data["last_used_step"] = int(step)
        skill_file.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        if int(data["fails"]) >= 3 and int(data["fails"]) > int(data["wins"]):
            self._retire_dir(skill_dir)

    def prune_skills(self) -> int:
        retired_count = 0
        scored: list[tuple[float, int, pathlib.Path]] = []
        for skill_dir in self._active_skill_dirs():
            data = self._load_skill(skill_dir)
            if data is None:
                self._retire_dir(skill_dir)
                retired_count += 1
                continue
            wins = int(data.get("wins") or 0)
            fails = int(data.get("fails") or 0)
            if fails >= 3 and fails > wins:
                self._retire_dir(skill_dir)
                retired_count += 1
                continue
            laplace = (wins + 1.0) / (wins + fails + 2.0)
            last_used = int(data.get("last_used_step") or 0)
            scored.append((laplace, last_used, skill_dir))
        if len(scored) > self.max_active:
            scored.sort(key=lambda item: (item[0], item[1]))
            excess = len(scored) - self.max_active
            for _, _, skill_dir in scored[:excess]:
                self._retire_dir(skill_dir)
                retired_count += 1
        return retired_count

    def retrieve_skills(self, app: str, goal_text: str, limit: int = 2, max_chars: int = 500) -> list[dict[str, Any]]:
        app_key = str(app or "").strip().lower()
        goal_tokens = set(re.findall(r"[a-z0-9]{3,}", str(goal_text or "").lower()))
        loaded_skills: list[dict[str, Any]] = []
        total_uses = 0
        for skill_dir in self._active_skill_dirs():
            data = self._load_skill(skill_dir)
            if data is None:
                continue
            if _is_retired_skill_payload(
                str(data.get("slug") or ""),
                data.get("triggers") if isinstance(data.get("triggers"), list) else [],
                str(data.get("steps_or_cmd") or ""),
            ):
                continue
            loaded_skills.append(data)
            total_uses += max(0, int(data.get("wins") or 0)) + max(0, int(data.get("fails") or 0))
        candidates: list[tuple[float, dict[str, Any]]] = []
        for data in loaded_skills:
            skill_app = str(data.get("app") or "").lower()
            triggers = {str(item).lower() for item in (data.get("triggers") or [])}
            app_match = skill_app in {"*", app_key} and bool(app_key)
            token_hits = len(triggers & goal_tokens)
            if not app_match and token_hits == 0:
                continue
            wins = max(0, int(data.get("wins") or 0))
            fails = max(0, int(data.get("fails") or 0))
            base = (wins + 1.0) / (wins + fails + 2.0)
            bonus_ucb = 0.25 * math.sqrt(math.log(1.0 + total_uses) / (1.0 + wins + fails))
            score = base + bonus_ucb + (0.2 if app_match else 0.0) + (0.15 * token_hits)
            candidates.append((score, {**data, "ucb_score": round(score, 4)}))
        candidates.sort(key=lambda item: item[0], reverse=True)
        selected: list[dict[str, Any]] = []
        used_chars = 0
        for _, data in candidates:
            rendered = f"{data.get('slug')}: {data.get('steps_or_cmd')}"
            if selected and used_chars + len(rendered) + 4 > max_chars:
                break
            selected.append(data)
            used_chars += len(rendered) + 4
            if len(selected) >= max(1, limit):
                break
        return selected


class ManualStore:
    """Self-probed compact manuals (<= 800 UTF-8 bytes) under memory/manuals/<slug>.md."""

    def __init__(self, memory_dir: pathlib.Path, max_bytes: int = MAX_MANUAL_BYTES) -> None:
        self.manuals_dir = memory_dir / "manuals"
        self.max_bytes = max(128, max_bytes)
        self.manuals_dir.mkdir(parents=True, exist_ok=True)

    @staticmethod
    def _slugify(name: str) -> str:
        return re.sub(r"[^a-z0-9]+", "_", str(name or "").lower()).strip("_")[:40] or "app"

    def has_manual(self, name: str) -> bool:
        return (self.manuals_dir / f"{self._slugify(name)}.md").is_file()

    def save_manual(self, name: str, text: str) -> pathlib.Path:
        slug = self._slugify(name)
        target = self.manuals_dir / f"{slug}.md"
        encoded = str(text or "").strip().encode("utf-8")
        if len(encoded) > self.max_bytes:
            encoded = encoded[: self.max_bytes - 3]
            clipped = encoded.decode("utf-8", errors="ignore").rstrip() + "..."
        else:
            clipped = encoded.decode("utf-8", errors="ignore")
        target.write_text(clipped, encoding="utf-8")
        return target

    def get_manual(self, front_app: str, goal_text: str) -> str:
        app_slug = self._slugify(front_app) if front_app else ""
        candidates = [app_slug] if app_slug else []
        goal_lower = str(goal_text or "").lower()
        for cli_name in KNOWN_CLI_PROBES:
            if cli_name in goal_lower:
                cli_slug = self._slugify(cli_name)
                if cli_slug not in candidates:
                    candidates.append(cli_slug)
        for slug in candidates:
            manual_path = self.manuals_dir / f"{slug}.md"
            if manual_path.is_file():
                raw = manual_path.read_bytes()[: self.max_bytes]
                return raw.decode("utf-8", errors="ignore").strip()
        return ""


class FrontierArchive:
    """Go-Explore archive (25-item cap) + PUCT/UCB1 bandit exploration."""

    def __init__(self, memory_dir: pathlib.Path, max_items: int = MAX_ARCHIVE_ITEMS) -> None:
        self.memory_dir = memory_dir
        self.archive_path = memory_dir / "frontier_archive.json"
        self.visits_path = memory_dir / "visit_counts.json"
        self.rewards_path = memory_dir / "entity_rewards.json"
        self.max_items = max(1, max_items)
        self.memory_dir.mkdir(parents=True, exist_ok=True)

    def load_rewards(self) -> dict[str, dict[str, float]]:
        if not self.rewards_path.is_file():
            return {}
        try:
            payload = json.loads(self.rewards_path.read_text(encoding="utf-8"))
            if isinstance(payload, dict):
                cleaned: dict[str, dict[str, float]] = {}
                for key, entry in payload.items():
                    if isinstance(entry, dict):
                        cleaned[str(key).lower()] = {
                            "reward_sum": float(entry.get("reward_sum") or 0.0),
                            "episodes": float(max(0, int(entry.get("episodes") or 0))),
                        }
                return cleaned
        except (OSError, ValueError, json.JSONDecodeError):
            pass
        return {}

    def save_rewards(self, rewards: dict[str, dict[str, float]]) -> None:
        self.rewards_path.write_text(json.dumps(rewards, indent=2, ensure_ascii=False, sort_keys=True) + "\n", encoding="utf-8")

    def record_entity_reward(self, entity_key: str, reward: float) -> dict[str, float]:
        key = str(entity_key or "").strip().lower()
        if not key:
            return {"reward_sum": 0.0, "episodes": 0.0}
        rewards = self.load_rewards()
        current = rewards.get(key, {"reward_sum": 0.0, "episodes": 0.0})
        current["reward_sum"] = round(float(current["reward_sum"]) + float(reward), 4)
        current["episodes"] = float(int(current["episodes"]) + 1)
        rewards[key] = current
        self.save_rewards(rewards)
        return current

    def puct_score(self, entity_key: str, total_episodes: int | None = None) -> float:
        key = str(entity_key or "").strip().lower()
        visits = self.load_visits()
        rewards = self.load_rewards()
        visit_count = max(0, int(visits.get(key, 0)))
        reward_entry = rewards.get(key, {"reward_sum": 0.0, "episodes": 0.0})
        episode_count = float(reward_entry.get("episodes") or 0.0)
        q_value = (float(reward_entry.get("reward_sum") or 0.0) / episode_count) if episode_count > 0.0 else 0.0
        total_ref = total_episodes if total_episodes is not None else max(1, sum(visits.values()))
        exploration = 0.8 * math.sqrt(math.log(1.0 + max(1, total_ref)) / (1.0 + visit_count))
        return q_value + exploration

    def load_visits(self) -> dict[str, int]:
        if not self.visits_path.is_file():
            return {}
        try:
            payload = json.loads(self.visits_path.read_text(encoding="utf-8"))
            if isinstance(payload, dict):
                return {str(key).lower(): max(0, int(value)) for key, value in payload.items()}
        except (OSError, ValueError, json.JSONDecodeError):
            pass
        return {}

    def save_visits(self, visits: dict[str, int]) -> None:
        self.visits_path.write_text(json.dumps(visits, indent=2, ensure_ascii=False, sort_keys=True) + "\n", encoding="utf-8")

    def record_visit(self, entity_key: str) -> int:
        key = str(entity_key or "").strip().lower()
        if not key:
            return 0
        visits = self.load_visits()
        visits[key] = visits.get(key, 0) + 1
        self.save_visits(visits)
        return visits[key]

    def novelty_score(self, entity_key: str) -> float:
        visits = self.load_visits()
        count = visits.get(str(entity_key or "").strip().lower(), 0)
        return 1.0 / math.sqrt(1.0 + count)

    def least_visited(self, candidates: list[str] | tuple[str, ...] = KNOWN_ENTITIES, limit: int = 2) -> list[str]:
        visits = self.load_visits()
        total_episodes = max(1, sum(visits.values()))
        ranked = sorted(
            ((self.puct_score(item, total_episodes=total_episodes), item) for item in candidates),
            key=lambda pair: (-pair[0], pair[1]),
        )
        return [item for _, item in ranked[: max(1, limit)]]

    def load_archive(self) -> list[dict[str, Any]]:
        if not self.archive_path.is_file():
            return []
        try:
            payload = json.loads(self.archive_path.read_text(encoding="utf-8"))
            if isinstance(payload, list):
                return [item for item in payload if isinstance(item, dict)]
        except (OSError, json.JSONDecodeError):
            pass
        return []

    def save_archive(self, items: list[dict[str, Any]]) -> None:
        ranked = sorted(
            items,
            key=lambda entry: float(entry.get("interestingness", 0.5)) / math.sqrt(1.0 + max(0, int(entry.get("visits", 0)))),
            reverse=True,
        )[: self.max_items]
        self.archive_path.write_text(json.dumps(ranked, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    def add_artifact(
        self,
        app: str,
        goal: str,
        artifact_path: str,
        summary: str,
        depth: int = 1,
        interestingness: float = 0.75,
        step: int = 0,
    ) -> dict[str, Any]:
        items = self.load_archive()
        entry_id = f"art_{len(items) + 1:03d}"
        entry = {
            "id": entry_id,
            "app": str(app or "unknown").strip().lower(),
            "goal": compress_text(goal, 120),
            "artifact_path": compress_text(artifact_path, 120),
            "summary": compress_text(summary, 160),
            "depth": max(0, int(depth)),
            "interestingness": max(0.1, min(1.0, float(interestingness))),
            "visits": 1,
            "created_step": int(step),
        }
        items.append(entry)
        self.save_archive(items)
        return entry

    def upgrade_artifact_depth(self, artifact_id: str, summary: str, step: int) -> str:
        items = self.load_archive()
        for entry in items:
            if str(entry.get("id") or "") == str(artifact_id):
                current_depth = int(entry.get("depth") or 1)
                if current_depth >= 3:
                    return ""
                entry["depth"] = current_depth + 1
                if summary:
                    entry["summary"] = compress_text(summary, 160)
                entry["upgraded_step"] = int(step)
                self.save_archive(items)
                return hashlib.sha1(f"{artifact_id}|d{entry['depth']}".encode("utf-8")).hexdigest()[:10]
        return ""

    def pick_deepen_candidate(self) -> dict[str, Any] | None:
        items = self.load_archive()
        eligible = [entry for entry in items if int(entry.get("depth", 0)) < 3]
        if not eligible:
            return None
        total_episodes = max(1, sum(self.load_visits().values()))
        eligible.sort(
            key=lambda entry: (
                float(entry.get("interestingness", 0.5))
                + 0.8 * math.sqrt(math.log(1.0 + total_episodes) / (1.0 + max(0, int(entry.get("visits", 0)))))
            ),
            reverse=True,
        )
        chosen = eligible[0]
        chosen["visits"] = int(chosen.get("visits", 0)) + 1
        self.save_archive(items)
        return chosen

    def choose_next_exploration_mode(self, force_branch: str | None = None) -> dict[str, Any]:
        if force_branch == "deepen":
            candidate = self.pick_deepen_candidate()
            if candidate is not None:
                return {"branch": "deepen", "candidate": candidate, "novelty_targets": []}
            return {"branch": "novelty", "candidate": None, "novelty_targets": self.least_visited(limit=2)}
        if force_branch == "novelty":
            return {"branch": "novelty", "candidate": None, "novelty_targets": self.least_visited(limit=2)}

        # Deterministic PUCT comparison between best deepen artifact and best novelty entity.
        items = self.load_archive()
        eligible = [entry for entry in items if int(entry.get("depth", 0)) < 3]
        visits = self.load_visits()
        total_episodes = max(1, sum(visits.values()))
        novelty_targets = self.least_visited(limit=2)
        best_novelty_score = self.puct_score(novelty_targets[0], total_episodes=total_episodes) if novelty_targets else 0.0
        best_deepen_score = -1.0
        if eligible:
            best_deepen_score = max(
                float(entry.get("interestingness", 0.5))
                + 0.8 * math.sqrt(math.log(1.0 + total_episodes) / (1.0 + max(0, int(entry.get("visits", 0)))))
                for entry in eligible
            )
        if eligible and best_deepen_score >= best_novelty_score:
            candidate = self.pick_deepen_candidate()
            if candidate is not None:
                return {"branch": "deepen", "candidate": candidate, "novelty_targets": []}
        return {"branch": "novelty", "candidate": None, "novelty_targets": novelty_targets}


class CompetenceTracker:
    """Anti-hack Competence/XP tracker persisted in memory/competence.json."""

    def __init__(self, memory_dir: pathlib.Path) -> None:
        self.memory_dir = memory_dir
        self.path = memory_dir / "competence.json"
        self.memory_dir.mkdir(parents=True, exist_ok=True)
        self.total_xp = 0
        self.history_count = 0
        self.awarded_keys: list[str] = []
        self.last_state_hashes: list[str] = []
        self._load()

    def _load(self) -> None:
        if not self.path.is_file():
            return
        try:
            payload = json.loads(self.path.read_text(encoding="utf-8"))
            if isinstance(payload, dict):
                self.total_xp = int(payload.get("total_xp") or 0)
                self.history_count = int(payload.get("history_count") or 0)
                self.awarded_keys = [str(item) for item in (payload.get("awarded_keys") or [])][-500:]
                self.last_state_hashes = [str(item) for item in (payload.get("last_state_hashes") or [])][-100:]
        except (OSError, ValueError, json.JSONDecodeError):
            pass

    def save(self) -> None:
        payload = {
            "total_xp": int(self.total_xp),
            "history_count": int(self.history_count),
            "awarded_keys": self.awarded_keys[-500:],
            "last_state_hashes": self.last_state_hashes[-100:],
        }
        self.path.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    def _is_spam_action(self, tool_name: str, tool_args: dict[str, Any]) -> bool:
        normalized_tool = str(tool_name or "").strip().lower()
        if normalized_tool == "shell":
            command_text = str(tool_args.get("command") or "").strip().lower()
            if not command_text:
                return True
            first_token = command_text.split()[0]
            if first_token in SPAM_SHELL_HEADS and "|" not in command_text and ">" not in command_text:
                return True
        return False

    def record_step_xp(
        self,
        step: int,
        tool_name: str,
        tool_args: dict[str, Any],
        state_hash_before: str,
        state_hash_after: str,
        delta_kind: str,
        new_verified_skill_or_manual: str = "",
        mistake_avoided_fp: str = "",
        artifact_upgraded_hash: str = "",
        repeated_mistake_fp: str = "",
        cycle_detected: bool = False,
    ) -> dict[str, Any]:
        step_xp = 0
        deduped = False
        reasons: list[str] = []

        is_spam = self._is_spam_action(tool_name, tool_args)
        duplicate_state = bool(state_hash_after) and state_hash_after in self.last_state_hashes and delta_kind == "changed" and not (
            new_verified_skill_or_manual or mistake_avoided_fp or artifact_upgraded_hash
        )

        if new_verified_skill_or_manual:
            award_key = f"skill:{new_verified_skill_or_manual}"
            if award_key in self.awarded_keys:
                deduped = True
            else:
                self.awarded_keys.append(award_key)
                step_xp += 10
                reasons.append("new_verified_skill_or_manual")

        if mistake_avoided_fp:
            award_key = f"avoid:{step}:{mistake_avoided_fp}"
            if award_key in self.awarded_keys:
                deduped = True
            else:
                self.awarded_keys.append(award_key)
                step_xp += 15
                reasons.append("mistake_avoided")

        if artifact_upgraded_hash:
            award_key = f"artifact:{artifact_upgraded_hash}"
            if award_key in self.awarded_keys:
                deduped = True
            else:
                self.awarded_keys.append(award_key)
                step_xp += 20
                reasons.append("artifact_upgraded")

        if is_spam or duplicate_state:
            if step_xp == 0:
                deduped = True
        else:
            if delta_kind == "no_change":
                step_xp -= 5
                reasons.append("no_change")
            if repeated_mistake_fp:
                step_xp -= 10
                reasons.append("repeated_mistake")
            if cycle_detected:
                step_xp -= 15
                reasons.append("cycle_detected")

        if state_hash_after and state_hash_after != state_hash_before:
            self.last_state_hashes.append(state_hash_after)
            self.last_state_hashes = self.last_state_hashes[-100:]

        self.total_xp += step_xp
        self.history_count += 1
        self.save()
        return {
            "step_xp": int(step_xp),
            "total_xp": int(self.total_xp),
            "deduped": bool(deduped),
            "reasons": reasons,
        }


class ContentEngine:
    """Ep 01 storytelling artifacts: wall_of_shame.md, grudges.json, diary_chapters.md."""

    def __init__(self, memory_dir: pathlib.Path) -> None:
        self.memory_dir = memory_dir
        self.wall_path = memory_dir / "wall_of_shame.md"
        self.grudges_path = memory_dir / "grudges.json"
        self.diary_path = memory_dir / "diary_chapters.md"
        self.memory_dir.mkdir(parents=True, exist_ok=True)
        self._last_wall_line = ""

    def append_wall_of_shame(self, day_label: str, step: int, summary: str) -> str:
        clean_summary = compress_text(str(summary or "").replace("\n", " "), 140)
        if not clean_summary:
            return ""
        clock_text = dt.datetime.now().strftime("%H:%M")
        line = f"- [{day_label} {clock_text} | step {int(step)}] {clean_summary}"
        if clean_summary == self._last_wall_line:
            return ""
        if not self.wall_path.exists():
            self.wall_path.write_text("# Wall of Shame (Scar Log)\n\n", encoding="utf-8")
        with self.wall_path.open("a", encoding="utf-8") as handle:
            handle.write(line + "\n")
        self._last_wall_line = clean_summary
        return line

    def load_grudges(self) -> list[dict[str, Any]]:
        if not self.grudges_path.is_file():
            return []
        try:
            payload = json.loads(self.grudges_path.read_text(encoding="utf-8"))
            if isinstance(payload, list):
                return [item for item in payload if isinstance(item, dict)][:MAX_GRUDGES]
        except (OSError, json.JSONDecodeError):
            pass
        return []

    def save_grudges(self, items: list[dict[str, Any]]) -> None:
        ranked = sorted(
            items,
            key=lambda entry: (int(entry.get("ai_losses") or 0), -int(entry.get("ai_wins") or 0)),
            reverse=True,
        )[:MAX_GRUDGES]
        self.grudges_path.write_text(json.dumps(ranked, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    def record_grudge_loss(
        self,
        name: str,
        app: str,
        step: int,
        quote: str,
        error_fingerprint: str = "",
    ) -> dict[str, Any]:
        clean_name = compress_text(str(name or "unknown_bug"), 48)
        clean_app = (app or "unknown").strip().lower()
        clean_quote = compress_text(str(quote or ""), 120)
        items = self.load_grudges()
        existing = next((entry for entry in items if str(entry.get("name")) == clean_name), None)
        if existing is not None:
            existing["ai_losses"] = int(existing.get("ai_losses") or 0) + 1
            if clean_quote:
                existing["quote"] = clean_quote
            if error_fingerprint:
                existing["error_fingerprint"] = str(error_fingerprint)
            self.save_grudges(items)
            return existing
        new_entry = {
            "name": clean_name,
            "app": clean_app,
            "error_fingerprint": str(error_fingerprint or ""),
            "ai_losses": 1,
            "ai_wins": 0,
            "first_step": int(step),
            "quote": clean_quote,
        }
        items.append(new_entry)
        self.save_grudges(items)
        return new_entry

    def record_grudge_win(self, name_or_fp: str, app: str = "") -> dict[str, Any] | None:
        items = self.load_grudges()
        app_lower = str(app or "").strip().lower()
        for entry in items:
            matched = (
                str(entry.get("name") or "") == str(name_or_fp)
                or (bool(entry.get("error_fingerprint")) and str(entry.get("error_fingerprint")) == str(name_or_fp))
                or (app_lower and str(entry.get("app") or "").lower() == app_lower and not name_or_fp)
            )
            if matched:
                entry["ai_wins"] = int(entry.get("ai_wins") or 0) + 1
                self.save_grudges(items)
                return entry
        return None

    def get_grudge_for_app(self, app: str) -> dict[str, Any] | None:
        app_lower = str(app or "").strip().lower()
        if not app_lower:
            return None
        for entry in self.load_grudges():
            entry_app = str(entry.get("app") or "").lower()
            if entry_app and (entry_app in app_lower or app_lower in entry_app):
                return entry
        return None

    def append_diary_chapter(self, chapter: int, reflection_line: str) -> str:
        clean_line = compress_text(str(reflection_line or "").replace("\n", " "), 180)
        if not clean_line:
            return ""
        if not self.diary_path.exists():
            self.diary_path.write_text("# Freefall Diary Chapters\n\n", encoding="utf-8")
        formatted = f"- Chapter {int(chapter)}: {clean_line}"
        with self.diary_path.open("a", encoding="utf-8") as handle:
            handle.write(formatted + "\n")
        return formatted


def _tokenize_for_similarity(text: str) -> list[str]:
    lowered = re.sub(r"[^a-z0-9\s]+", " ", str(text or "").lower())
    words = [token for token in lowered.split() if len(token) >= 2]
    char_grams: list[str] = []
    compact = re.sub(r"\s+", " ", lowered).strip()
    if len(compact) >= 3:
        for index in range(len(compact) - 2):
            char_grams.append(f"c:{compact[index : index + 3]}")
    return words + char_grams


def tfidf_cosine_similarity(text_a: str, text_b: str, corpus: list[str] | None = None) -> float:
    """Zero-latency TF-IDF word + char 3-gram cosine fallback when embeddings are offline."""
    tokens_a = _tokenize_for_similarity(text_a)
    tokens_b = _tokenize_for_similarity(text_b)
    if not tokens_a or not tokens_b:
        return 0.0
    counts_a = collections.Counter(tokens_a)
    counts_b = collections.Counter(tokens_b)
    all_terms = set(counts_a) | set(counts_b)
    doc_pool = [collections.Counter(_tokenize_for_similarity(doc_text)) for doc_text in (corpus or [])[:30]]
    use_idf = len(doc_pool) >= 4
    doc_total = float(len(doc_pool))
    dot_product = 0.0
    norm_a = 0.0
    norm_b = 0.0
    for term in all_terms:
        if use_idf:
            doc_freq = sum(1 for doc_counts in doc_pool if term in doc_counts)
            weight_mult = math.log((1.0 + doc_total) / (1.0 + float(doc_freq))) + 1.0
        else:
            weight_mult = 1.0
        weight_a = float(counts_a.get(term, 0)) * weight_mult
        weight_b = float(counts_b.get(term, 0)) * weight_mult
        dot_product += weight_a * weight_b
        norm_a += weight_a * weight_a
        norm_b += weight_b * weight_b
    denom = math.sqrt(norm_a) * math.sqrt(norm_b)
    if denom <= 1e-12:
        return 0.0
    return dot_product / denom


def is_youtube_safe_headline(title: str) -> bool:
    """Allow mainstream world news headlines; block only explicit porn, gore sites, or CSAM/self-harm guides."""
    blocked, _ = check_explicit_content(str(title or ""))
    return not blocked


def select_shell_timeout(command: str) -> int:
    """Use a tighter 25s timeout for local user scripts so infinite loops fail fast."""
    lowered = str(command or "").strip().lower()
    slow_tokens = ("brew ", "cargo ", "git clone", "ffmpeg ", "blender ", "curl ", "wget ", "pip ", "npm ", "uv ", "sox ", "magick ", "yt-dlp")
    if any(token in lowered for token in slow_tokens):
        return SHELL_TIMEOUT_SECONDS
    if re.search(r"\b(python3?|node|bun|swift)\s+", lowered):
        return SCRIPT_SHELL_TIMEOUT_SECONDS
    return SHELL_TIMEOUT_SECONDS


def find_shell_missing_file_hint(
    command: str,
    output: str,
    workspace: pathlib.Path,
    shell_cwd: pathlib.Path | None = None,
) -> str:
    """Locate an existing workspace file when shell fails with missing-path errors."""
    low_output = str(output or "").lower()
    if not any(tag in low_output for tag in ("can't open file", "couldn't find file", "no such file or directory")):
        return ""
    if not workspace.is_dir():
        return ""
    candidates = re.findall(r"[\w./-]+\.(?:py|rs|swift|js|ts|c|cpp|sh|html|json|txt|md|pot|po)", f"{command} {output}")
    basenames: list[str] = []
    for raw_name in candidates:
        base = pathlib.Path(raw_name).name
        if base and base not in basenames:
            basenames.append(base)
    if not basenames:
        return ""
    skip_dirs = {".git", "_archive", ".vscode", "node_modules", "target"}
    resolved_ws = workspace.resolve()
    resolved_cwd = shell_cwd.resolve() if shell_cwd is not None else resolved_ws
    for base in basenames:
        matches: list[pathlib.Path] = []
        for entry in resolved_ws.iterdir():
            if entry.is_file() and entry.name == base:
                matches.append(entry)
            elif entry.is_dir() and entry.name not in skip_dirs and not entry.name.startswith("."):
                for child in entry.iterdir():
                    if child.is_file() and child.name == base:
                        matches.append(child)
        if matches:
            found_path = matches[0].resolve()
            if resolved_cwd != resolved_ws:
                runnable_path = found_path.as_posix()
                rel_ws = found_path.relative_to(resolved_ws).as_posix()
                return (
                    f" | HINT: File is at '{runnable_path}' (workspace '{rel_ws}'), "
                    f"NOT in cwd '{resolved_cwd.as_posix()}'. Run '{runnable_path}' directly!"
                )
            rel_path = found_path.relative_to(resolved_ws).as_posix()
            return f" | HINT: File exists at '{rel_path}'. Run that path instead!"
    return ""


def detect_shell_pipeline_error_hint(command: str, output: str) -> tuple[bool, str]:
    """Detect fatal CLI errors hidden behind exit=0 pipelines (BSD grep -P, sed delimiter, missing CLI)."""
    _ = command
    clean = _ANSI_ESCAPE_PATTERN.sub("", str(output or ""))
    if not clean:
        return False, ""
    if re.search(r"^grep:\s+invalid option\s+--\s+P\b", clean, re.MULTILINE | re.IGNORECASE):
        return (
            True,
            " | HINT: macOS uses BSD grep (no -P Perl regex). Use 'grep -oE', 'rg', or 'python3 -c' instead of 'grep -P'!",
        )
    if re.search(
        r"^sed:\s+\d+:\s+.*(?:bad flag|invalid command|extra characters|RE error|unterminated)",
        clean,
        re.MULTILINE | re.IGNORECASE,
    ):
        return (
            True,
            " | HINT: macOS BSD sed needs an alternate delimiter like 'sed \"s|<li>||g\"' when matching '/', or use 'python3 -c' to parse HTML!",
        )
    if re.search(r"^(?:zsh|bash|sh):(?:\d+:)?\s+command not found:", clean, re.MULTILINE | re.IGNORECASE):
        return (
            True,
            " | HINT: That CLI is not in PATH (or is a shell alias/function lost between calls). Chain 'source ... && <cmd>' in one call, check 'which <tool>', or use python3 / brew install.",
        )
    if re.search(r"^zsh:\d+:\s+unknown file attribute:", clean, re.MULTILINE | re.IGNORECASE):
        return (
            True,
            " | HINT: In zsh, unescaped '( ... )' is parsed as a glob qualifier. Escape parentheses as '\\( ... \\)' in 'find', or use 'python3 -c'!",
        )
    if re.search(r"^sox\s+FAIL\s+synth:\s+frequency:\s+invalid trailing character", clean, re.MULTILINE | re.IGNORECASE):
        return (
            True,
            " | HINT: SoX 'synth' expects bare numeric Hz without suffix (use '60' or '440', not '60hz' or '440Hz').",
        )
    if re.search(r"^sox\s+FAIL\s+synth:", clean, re.MULTILINE | re.IGNORECASE):
        return (
            True,
            " | HINT: SoX synth syntax is 'sox -n out.wav synth <dur> sine <hz>' (bare numeric Hz; chain notes with ': synth <dur> sine <hz>', or generate WAV via Python 'wave' + 'math' module!).",
        )
    if re.search(r"^zsh:\d+:\s+no matches found:", clean, re.MULTILINE | re.IGNORECASE):
        return (
            True,
            " | HINT: In zsh, unescaped quotes/braces/globs in 'sed -i' fail with 'no matches found'. Use write_file (or a short python3 script) instead of fragile 'sed -i'!",
        )
    if "same name as the standard library module" in clean.lower():
        return (
            True,
            " | HINT: A file in the current directory shadows Python's standard library module! Run 'cd ~/FreefallWorkspace' first, then re-run python3.",
        )
    if re.search(r"EOFError:\s*EOF when reading a line", clean, re.IGNORECASE):
        return (
            True,
            " | HINT: This shell is non-interactive (stdin is /dev/null), so input() raises EOFError. Pipe test input (e.g. echo \"hello world\" | python3 script.py) or use sys.argv / a default string instead!",
        )
    if re.search(
        r"^magick:\s+(?:MissingArgument|UnrecognizedOption|InvalidArgument|NoDecodeDelegateForThisImageFormat|UnableToOpenBlob)\b",
        clean,
        re.MULTILINE | re.IGNORECASE,
    ):
        return (
            True,
            " | HINT: ImageMagick 7 failed inside that command! Check option syntax (e.g. '+noise Random', '-size 256x256 xc:#4A148C', not bare '+noise' without type).",
        )
    if re.search(r"^[a-z0-9_.-]+:\s+missing pattern\b", clean, re.MULTILINE | re.IGNORECASE):
        return (
            True,
            " | HINT: This grep-like CLI is already installed! It expects '<pattern> <file>' arguments (not '--version'). Run it with a pattern and target file directly.",
        )
    if "another process is bound to port 53" in clean.lower() or "status update: unable" in clean.lower():
        return (
            True,
            " | HINT: Cloudflare WARP Always-On kill-switch is blocking internet because port 53 is busy! Run '/Applications/Cloudflare WARP.app/Contents/Resources/warp-cli disconnect' (or 'warp-cli disconnect') to restore internet immediately instead of 'warp-cli connect' or 'kill -9'!",
        )
    if re.search(
        r"(?:100(?:\.0+)?%\s+packet loss|could not resolve host|temporary failure in name resolution|network is unreachable|failed to connect to .*? couldn't connect to server|failed to connect to .*? connection refused)",
        clean,
        re.IGNORECASE,
    ):
        return (
            True,
            " | HINT: External internet appears down or blocked! Run 'warp-cli status' (if Unable, run 'warp-cli disconnect'), or switch to offline local coding / Mac apps instead of retrying network requests.",
        )
    return False, ""


def _extract_primary_shell_cli(command: str) -> str:
    raw = str(command or "").strip()
    if not raw:
        return ""
    wrappers = {"env", "sudo", "nice", "nohup", "command", "time"}
    segments = [seg.strip() for seg in re.split(r"\s*(?:\|\||&&|;)\s*", raw) if seg.strip()]
    last_base = ""
    for seg in segments:
        first_pipe_seg = re.split(r"\s*\|\s*", seg, maxsplit=1)[0].strip()
        seg_base = ""
        for token in re.split(r"\s+", first_pipe_seg):
            cleaned = token.strip().strip("'\"`")
            if not cleaned or cleaned.startswith("-"):
                continue
            if re.match(r"^[A-Za-z_][A-Za-z0-9_]*=.*", cleaned):
                continue
            base = cleaned.replace("\\", "/").rsplit("/", 1)[-1].lower()
            base = re.sub(r"[^a-z0-9._+-]+$", "", base)
            if base in wrappers:
                continue
            seg_base = base
            break
        if not seg_base:
            continue
        last_base = seg_base
        if seg_base == "cd":
            continue
        return seg_base
    return last_base


def _is_cli_usage_or_flag_error(output: str) -> bool:
    clean = _ANSI_ESCAPE_PATTERN.sub("", str(output or ""))
    if not clean:
        return False
    return bool(
        re.search(
            r"(?:^|\b)(?:usage:\s|illegal option|invalid option|unknown option|unrecognized option|invalid argument:|unexpected argument|missing operand|unknown file attribute:)",
            clean,
            re.IGNORECASE | re.MULTILINE,
        )
    )


def _is_ax_reply_ok(reply: dict[str, Any]) -> bool:
    if reply.get("isError"):
        return False
    lowered = str(reply.get("text") or "").lstrip().lower()
    if lowered.startswith("not done:"):
        return False
    if "is not in front" in lowered:
        return False
    return True


def truncate_shell_output_keep_tail(text: str, max_chars: int = MAX_SHELL_OUTPUT_CHARS) -> str:
    """Keep both banner head and error tail when long CLI output exceeds max_chars."""
    raw = str(text or "").strip()
    if len(raw) <= max_chars:
        return raw
    head_len = min(300, max(80, max_chars // 4))
    sep = "\n... (truncated) ...\n"
    tail_len = max(100, max_chars - head_len - len(sep))
    return raw[:head_len].rstrip() + sep + raw[-tail_len:].lstrip()


class DiscoveryScanner:
    """Environment-first stimulus scanner: real Mac apps/CLIs + optional live web item."""

    def __init__(
        self,
        applications_dir: pathlib.Path | None = None,
        homebrew_bin_dir: pathlib.Path | None = None,
    ) -> None:
        self.applications_dir = applications_dir or pathlib.Path(str(pathlib.PurePosixPath("/", "Applications")))
        self.homebrew_bin_dir = homebrew_bin_dir or pathlib.Path(
            str(pathlib.PurePosixPath("/", "opt", "homebrew", "bin"))
        )

    @staticmethod
    def _is_blocked_app(app_name: str) -> bool:
        lowered = str(app_name or "").strip().lower()
        if not lowered:
            return True
        if lowered in BLOCKED_GUI_APPS:
            return True
        return any(
            marker in lowered
            for marker in ("settings", "preferences", "keychain", "password", "proton", "tailscale", "cloudflare warp", "warp", "zalo", "antigravity", "skyfall", "multipass", "obsidian")
        )

    @staticmethod
    def _is_niche_library_helper_binary(bin_name: str) -> bool:
        lowered = str(bin_name or "").strip().lower()
        if not lowered:
            return True
        niche_exact = {"ismindex", "sutf", "sidxindex", "enum_options", "psl-make-dafsa", "page", "multipass"}
        if lowered in niche_exact:
            return True
        if lowered.endswith((".sh", ".pl")):
            return True
        niche_prefixes = (
            "tiff", "fax2", "pal2", "ppm", "pgm", "pbm", "pnm", "raw2", "rgb2",
            "msg", "xgettext", "fc-", "glib-", "gobject-", "gio-", "gdk-", "gtk-",
            "hb-", "pango-", "cairo-", "dbus-", "icu", "pkg-", "llama-", "pkt",
            "sndfile-",
        )
        if lowered.startswith(niche_prefixes):
            return True
        if lowered.endswith("dumper"):
            return True
        return bool(
            re.search(
                r"(?:^|[-_])(?:config|dumper|dump|helper|daemon|agent|bench|test|quantize|tokenize|imatrix|perplexity)$",
                lowered,
            )
        )

    def scan_local_candidates(
        self,
        manuals_dir: pathlib.Path | None = None,
        visit_counts: dict[str, int] | None = None,
    ) -> list[dict[str, str]]:
        visits = {str(key).lower(): int(count_value) for key, count_value in (visit_counts or {}).items()}
        existing_manuals = set()
        if manuals_dir is not None and manuals_dir.is_dir():
            existing_manuals = {item.stem.lower() for item in manuals_dir.glob("*.md")}
        candidates: list[dict[str, str]] = []

        for util_name, util_desc in SAFE_MACOS_UTILS:
            slug = util_name.lower()
            if slug in existing_manuals:
                continue
            family = "gui_app" if util_name == "Grapher" else ("cli_media" if util_name in {"sips", "say", "afplay", "iconutil"} else "cli_system")
            candidates.append(
                {
                    "source": "macos_util",
                    "title": util_name,
                    "snippet": util_desc,
                    "url_or_cmd": f"{util_name} --help" if util_name != "Grapher" else "open -a Grapher",
                    "tool_family": family,
                    "visit_key": slug,
                }
            )

        for toolkit_name, toolkit_desc, toolkit_family, toolkit_cmd in (
            ("sox", "synthesize sounds, chords, filters, and audio FX into WAV files", "cli_media", "sox --help"),
            ("magick", "generate abstract graphics, glitches, and image transforms", "creative_art", "magick --version"),
            ("ffmpeg", "build video/audio experiments, spectra, and animated loops", "cli_media", "ffmpeg -version"),
            ("python_venv_creative", "use numpy/scipy/mido/matplotlib/pillow/mlx in workspace .venv", "code_hack", "python3 -c 'import numpy, mido, matplotlib'"),
        ):
            if toolkit_name not in existing_manuals:
                candidates.append(
                    {
                        "source": "toolkit_lib",
                        "title": toolkit_name,
                        "snippet": toolkit_desc,
                        "url_or_cmd": toolkit_cmd,
                        "tool_family": toolkit_family,
                        "visit_key": toolkit_name,
                    }
                )

        if self.applications_dir.is_dir():
            for item in sorted(self.applications_dir.iterdir()):
                if item.suffix.lower() != ".app":
                    continue
                app_name = item.stem
                if self._is_blocked_app(app_name):
                    continue
                candidates.append(
                    {
                        "source": "mac_app",
                        "title": app_name,
                        "snippet": f"Installed macOS app at {app_name}.app",
                        "url_or_cmd": f"gui_open {app_name}",
                        "tool_family": "gui_app",
                        "visit_key": app_name.lower(),
                    }
                )

        if self.homebrew_bin_dir.is_dir():
            try:
                def _is_internal_cellar_helper(entry: pathlib.Path) -> bool:
                    name_lower = entry.name.lower()
                    if not entry.is_symlink():
                        return False
                    try:
                        link_target = os.readlink(entry).replace("\\", "/").lower()
                    except OSError:
                        return False
                    if "/cellar/ffmpeg/" in link_target:
                        return name_lower not in {"ffmpeg", "ffplay", "ffprobe"}
                    if "/cellar/tcl-tk/" in link_target:
                        return name_lower not in {"tclsh"}
                    return False

                binaries = [
                    item.name for item in self.homebrew_bin_dir.iterdir()
                    if (
                        not item.name.startswith(".")
                        and item.name.lower() not in existing_manuals
                        and not self._is_niche_library_helper_binary(item.name)
                        and not _is_internal_cellar_helper(item)
                        and (item.is_file() or item.is_symlink())
                    )
                ]
                if binaries:
                    sample_size = min(6, len(binaries))
                    for bin_name in random.sample(binaries, sample_size):
                        candidates.append(
                            {
                                "source": "homebrew_cli",
                                "title": bin_name,
                                "snippet": f"Installed Homebrew CLI without manual yet: {bin_name}",
                                "url_or_cmd": f"{bin_name} --help",
                                "tool_family": "cli_system",
                                "visit_key": bin_name.lower(),
                            }
                        )
            except OSError:
                pass

        unvisited = [entry for entry in candidates if visits.get(entry.get("visit_key", ""), 0) == 0]
        return unvisited or candidates

    def _fetch_rss_item(
        self,
        feed_url: str,
        source_tag: str,
        visits: dict[str, int],
        timeout_seconds: float = 3.0,
    ) -> dict[str, str] | None:
        request_obj = urllib.request.Request(feed_url, headers={"User-Agent": "FreefallBot/1.0"})
        with urllib.request.urlopen(request_obj, timeout=timeout_seconds) as response:
            xml_text = response.read().decode("utf-8", errors="replace")
        root = element_tree.fromstring(xml_text)
        items = root.findall(".//item")
        if not items:
            return None
        pool = items[:12]
        random.shuffle(pool)
        for item in pool:
            title = compress_text(str(item.findtext("title") or ""), 140)
            raw_desc = re.sub(r"<[^>]+>", " ", str(item.findtext("description") or ""))
            desc = compress_text(raw_desc, 200)
            link = str(item.findtext("link") or "").strip()
            if title and is_youtube_safe_headline(title) and visits.get(title.lower(), 0) == 0:
                return {
                    "source": source_tag,
                    "title": title,
                    "snippet": desc or link,
                    "url_or_cmd": link,
                    "tool_family": "web_live",
                    "visit_key": title.lower(),
                }
        return None

    def _fetch_reddit_worldnews(
        self,
        visits: dict[str, int],
        timeout_seconds: float = 3.0,
    ) -> dict[str, str] | None:
        request_obj = urllib.request.Request(
            "https://www.reddit.com/r/worldnews/hot.json?limit=8",
            headers={"User-Agent": "FreefallBot/1.0"},
        )
        with urllib.request.urlopen(request_obj, timeout=timeout_seconds) as response:
            payload = json.loads(response.read().decode("utf-8", errors="replace"))
        children = ((payload.get("data") or {}).get("children")) if isinstance(payload, dict) else []
        if not isinstance(children, list) or not children:
            return None
        random.shuffle(children)
        for child in children:
            data = child.get("data") if isinstance(child, dict) else {}
            if not isinstance(data, dict) or data.get("stickied"):
                continue
            title = compress_text(str(data.get("title") or ""), 150)
            story_url = str(data.get("url") or "")
            if title and is_youtube_safe_headline(title) and visits.get(title.lower(), 0) == 0:
                return {
                    "source": "world_reddit",
                    "title": title,
                    "snippet": f"r/worldnews trending headline ({data.get('score', 0)} pts)",
                    "url_or_cmd": story_url,
                    "tool_family": "web_live",
                    "visit_key": title.lower(),
                }
        return None

    def fetch_world_pulse(
        self,
        visit_counts: dict[str, int] | None = None,
        timeout_seconds: float = 3.0,
    ) -> dict[str, str] | None:
        """Fetch one fresh real-world headline rotating across global, Asia/VN, and community feeds."""
        visits = {str(key).lower(): int(count_value) for key, count_value in (visit_counts or {}).items()}
        source_order = ["world_bbc", "world_guardian", "world_aljazeera", "world_vnexpress", "world_reddit"]
        random.shuffle(source_order)
        for source_kind in source_order:
            try:
                if source_kind == "world_bbc":
                    item = self._fetch_rss_item("https://feeds.bbci.co.uk/news/world/rss.xml", "world_bbc", visits, timeout_seconds)
                elif source_kind == "world_guardian":
                    item = self._fetch_rss_item("https://www.theguardian.com/world/rss", "world_guardian", visits, timeout_seconds)
                elif source_kind == "world_aljazeera":
                    item = self._fetch_rss_item("https://www.aljazeera.com/xml/rss/all.xml", "world_aljazeera", visits, timeout_seconds)
                elif source_kind == "world_vnexpress":
                    item = self._fetch_rss_item("https://e.vnexpress.net/rss/news.rss", "world_vnexpress", visits, timeout_seconds)
                else:
                    item = self._fetch_reddit_worldnews(visits, timeout_seconds)
                if item is not None:
                    return item
            except (urllib.error.URLError, TimeoutError, ValueError, OSError, json.JSONDecodeError, element_tree.ParseError):
                continue
        return None

    def fetch_live_web_stimulus(
        self,
        visit_counts: dict[str, int] | None = None,
        timeout_seconds: float = 3.0,
    ) -> dict[str, str] | None:
        visits = {str(key).lower(): int(count_value) for key, count_value in (visit_counts or {}).items()}
        # Balanced mix: global/Asia news, Wikipedia, science, arts/culture, and tech.
        sources = [
            "world_bbc",
            "world_guardian",
            "world_aljazeera",
            "world_vnexpress",
            "world_reddit",
            "wikipedia",
            "science_daily",
            "npr_culture",
            "hackernews",
            "arxiv",
        ]
        random.shuffle(sources)
        seen_sources: set[str] = set()
        for source_kind in sources:
            if source_kind in seen_sources:
                continue
            seen_sources.add(source_kind)
            try:
                if source_kind == "world_bbc":
                    item = self._fetch_rss_item("https://feeds.bbci.co.uk/news/world/rss.xml", "world_bbc", visits, timeout_seconds)
                    if item is not None:
                        return item
                elif source_kind == "world_guardian":
                    item = self._fetch_rss_item("https://www.theguardian.com/world/rss", "world_guardian", visits, timeout_seconds)
                    if item is not None:
                        return item
                elif source_kind == "world_aljazeera":
                    item = self._fetch_rss_item("https://www.aljazeera.com/xml/rss/all.xml", "world_aljazeera", visits, timeout_seconds)
                    if item is not None:
                        return item
                elif source_kind == "world_vnexpress":
                    item = self._fetch_rss_item("https://e.vnexpress.net/rss/news.rss", "world_vnexpress", visits, timeout_seconds)
                    if item is not None:
                        return item
                elif source_kind == "science_daily":
                    item = self._fetch_rss_item("https://www.sciencedaily.com/rss/top/science.xml", "science_daily", visits, timeout_seconds)
                    if item is not None:
                        return item
                elif source_kind == "npr_culture":
                    item = self._fetch_rss_item("https://feeds.npr.org/1008/rss.xml", "npr_culture", visits, timeout_seconds)
                    if item is not None:
                        return item
                elif source_kind == "world_reddit":
                    item = self._fetch_reddit_worldnews(visits, timeout_seconds)
                    if item is not None:
                        return item
                elif source_kind == "wikipedia":
                    request_obj = urllib.request.Request(
                        "https://en.wikipedia.org/api/rest_v1/page/random/summary",
                        headers={"User-Agent": "FreefallBot/1.0"},
                    )
                    with urllib.request.urlopen(request_obj, timeout=timeout_seconds) as response:
                        payload = json.loads(response.read().decode("utf-8", errors="replace"))
                    title = str(payload.get("title") or "").strip()
                    extract = compress_text(str(payload.get("extract") or ""), 200)
                    page_url = str((payload.get("content_urls") or {}).get("desktop", {}).get("page") or "")
                    if title and visits.get(title.lower(), 0) == 0:
                        return {
                            "source": "wikipedia_random",
                            "title": title,
                            "snippet": extract,
                            "url_or_cmd": page_url,
                            "tool_family": "web_live",
                            "visit_key": title.lower(),
                        }
                elif source_kind == "hackernews":
                    list_url = random.choice(
                        (
                            "https://hacker-news.firebaseio.com/v0/showstories.json",
                            "https://hacker-news.firebaseio.com/v0/newstories.json",
                        )
                    )
                    with urllib.request.urlopen(list_url, timeout=timeout_seconds) as response:
                        story_ids = json.loads(response.read().decode("utf-8", errors="replace"))
                    if isinstance(story_ids, list) and story_ids:
                        chosen_id = story_ids[random.randint(0, min(15, len(story_ids) - 1))]
                        item_url = f"https://hacker-news.firebaseio.com/v0/item/{chosen_id}.json"
                        with urllib.request.urlopen(item_url, timeout=timeout_seconds) as item_resp:
                            item_data = json.loads(item_resp.read().decode("utf-8", errors="replace"))
                        title = str(item_data.get("title") or "").strip()
                        story_url = str(item_data.get("url") or f"https://news.ycombinator.com/item?id={chosen_id}")
                        if title and visits.get(title.lower(), 0) == 0:
                            return {
                                "source": "hackernews_live",
                                "title": title,
                                "snippet": compress_text(str(item_data.get("text") or story_url), 180),
                                "url_or_cmd": story_url,
                                "tool_family": "web_live",
                                "visit_key": title.lower(),
                            }
                elif source_kind == "arxiv":
                    request_obj = urllib.request.Request(
                        "https://export.arxiv.org/api/query?search_query=cat:cs.AI&sortBy=submittedDate&sortOrder=descending&max_results=5",
                        headers={"User-Agent": "FreefallBot/1.0"},
                    )
                    with urllib.request.urlopen(request_obj, timeout=timeout_seconds) as response:
                        xml_text = response.read().decode("utf-8", errors="replace")
                    root = element_tree.fromstring(xml_text)
                    entries = root.findall("{http://www.w3.org/2005/Atom}entry")
                    if entries:
                        picked = random.choice(entries)
                        title = compress_text(str(picked.findtext("{http://www.w3.org/2005/Atom}title") or ""), 120)
                        summary = compress_text(str(picked.findtext("{http://www.w3.org/2005/Atom}summary") or ""), 200)
                        paper_id = str(picked.findtext("{http://www.w3.org/2005/Atom}id") or "")
                        if title and visits.get(title.lower(), 0) == 0:
                            return {
                                "source": "arxiv_cs_ai",
                                "title": title,
                                "snippet": summary,
                                "url_or_cmd": paper_id,
                                "tool_family": "web_live",
                                "visit_key": title.lower(),
                            }
            except (urllib.error.URLError, TimeoutError, ValueError, OSError, json.JSONDecodeError, element_tree.ParseError):
                continue
        return None

    def pick_stimulus(
        self,
        manuals_dir: pathlib.Path | None = None,
        visit_counts: dict[str, int] | None = None,
        allow_web: bool = True,
        preferred_family: str = "",
    ) -> dict[str, str]:
        target_family = str(preferred_family or "").strip().lower()
        if target_family == "web_live" and allow_web:
            web_item = self.fetch_live_web_stimulus(visit_counts=visit_counts, timeout_seconds=3.0)
            if web_item is not None:
                return web_item
        local_items = self.scan_local_candidates(manuals_dir=manuals_dir, visit_counts=visit_counts)
        if target_family and target_family != "web_live" and local_items:
            matching_family = [
                entry for entry in local_items if str(entry.get("tool_family") or "").strip().lower() == target_family
            ]
            if matching_family:
                return random.choice(matching_family)
        if allow_web and random.random() < 0.55:
            web_item = self.fetch_live_web_stimulus(visit_counts=visit_counts, timeout_seconds=3.0)
            if web_item is not None:
                return web_item
        if local_items:
            return random.choice(local_items)
        return {
            "source": "macos_util",
            "title": "sips",
            "snippet": "built-in image resize/rotate/convert CLI",
            "url_or_cmd": "sips --help",
            "tool_family": "cli_media",
            "visit_key": "sips",
        }

    def pick_bisociation_pair(
        self,
        manuals_dir: pathlib.Path | None = None,
        visit_counts: dict[str, int] | None = None,
        allow_web: bool = True,
    ) -> tuple[dict[str, str], dict[str, str]]:
        local_items = self.scan_local_candidates(manuals_dir=manuals_dir, visit_counts=visit_counts)
        first = random.choice(local_items) if local_items else {
            "source": "macos_util",
            "title": "Grapher",
            "snippet": "macOS math graphing app for 2D/3D equations",
            "url_or_cmd": "Grapher",
            "tool_family": "gui_app",
            "visit_key": "grapher",
        }
        second = self.fetch_live_web_stimulus(visit_counts=visit_counts, timeout_seconds=3.0) if allow_web else None
        if second is None:
            others = [entry for entry in local_items if entry["title"] != first["title"] and entry["tool_family"] != first["tool_family"]]
            if not others:
                others = [entry for entry in local_items if entry["title"] != first["title"]]
            second = random.choice(others) if others else {
                "source": "macos_util",
                "title": "Grapher",
                "snippet": "macOS 2D/3D math graphing app",
                "url_or_cmd": "open -a Grapher",
                "tool_family": "gui_app",
                "visit_key": "grapher",
            }
        return first, second


_NOVELTY_GENERIC_TOKENS = frozenset(
    {
        "search", "youtube", "python", "script", "open", "find", "write", "create",
        "make", "build", "explore", "video", "app", "notes", "chrome", "google",
        "random", "current", "different", "simple", "quick", "using", "about",
        "into", "from", "that", "this", "with", "some", "more", "than", "then",
        "when", "what", "just", "check", "look", "read", "watch", "take", "see",
        "try", "run", "code", "file", "text", "page", "track", "show", "list",
        "thing", "things", "new", "one", "two", "three", "five", "ten", "first",
        "last", "most", "best", "weird", "cool", "fun", "real", "today", "time",
        "now", "hours", "minute", "seconds", "day", "how", "why", "who", "where",
        "would", "could", "should", "will", "can", "does", "actually", "really",
        "feel", "feels", "represents", "based", "inspired", "called", "named",
        "terminal", "website", "browser", "output", "generate", "generates",
        "simulate", "simulates", "calculate", "calculates", "explain", "explains",
        "plot", "draft", "browse", "research", "deep", "dive", "state", "match",
        "matches", "your", "their", "mine", "have", "been", "also", "like", "very",
        "html", "css", "cli", "tool", "mac", "macos",
        "essay", "paper", "mini", "article", "wikipedia", "share", "takeaway",
        "react", "help", "screen", "test", "capability", "analysis",
        "experiment", "notebook", "compare", "benchmark", "interactive",
        "branch", "quest", "source", "cross", "gap", "gaps", "concrete",
        "fresh", "domain",
    }
)
_NOVELTY_SHORT_KEEP = frozenset({"3d", "ai", "vr", "uk", "us", "os", "dj", "ml"})


def _extract_topic_concepts(text: str) -> tuple[set[str], set[str]]:
    """Extract normalized topic unigrams and bigrams ignoring generic goal scaffolding."""
    normalized = str(text or "").lower()
    normalized = re.sub(r"\blo[\s-]+fi\b", "lofi", normalized)
    normalized = re.sub(r"\bdeep[\s-]+sea\b", "deep_sea", normalized)
    normalized = re.sub(r"\b3[\s-]+d\b", "3d", normalized)
    raw_tokens = re.findall(r"[a-z0-9_]+", normalized)
    kept_sequence: list[str] = []
    for token in raw_tokens:
        if token in _NOVELTY_GENERIC_TOKENS:
            continue
        if len(token) >= 4 or token in _NOVELTY_SHORT_KEEP:
            kept_sequence.append(token)
    unigrams = set(kept_sequence)
    bigrams = {
        f"{kept_sequence[idx]}_{kept_sequence[idx + 1]}"
        for idx in range(len(kept_sequence) - 1)
        if kept_sequence[idx] != kept_sequence[idx + 1]
    }
    return unigrams, bigrams


def extract_overused_goal_topics(
    recent_goals: list[str],
    window: int = 15,
    min_count: int = 2,
) -> list[str]:
    """Return subject unigrams appearing in >= min_count distinct goals in the recent window."""
    counts: collections.Counter[str] = collections.Counter()
    for raw_goal in (recent_goals or [])[-max(1, window):]:
        cleaned = str(raw_goal or "").strip()
        if not cleaned:
            continue
        unigrams, _ = _extract_topic_concepts(cleaned)
        for token in unigrams:
            counts[token] += 1
    ranked = [
        (count, token)
        for token, count in counts.items()
        if count >= min_count
    ]
    ranked.sort(key=lambda item: (-item[0], item[1]))
    return [token for _, token in ranked[:10]]


class NoveltyGate:
    """Rejects lazy repeat ideas and overused topic motifs across recent goals."""

    def __init__(self, threshold: float = DEFAULT_NOVELTY_THRESHOLD) -> None:
        self.threshold = max(0.3, min(0.98, float(threshold)))

    def compute_similarity(self, text_a: str, text_b: str, corpus: list[str] | None = None, embed_url: str = "") -> float:
        if embed_url:
            vec_a = fetch_embedding_vector(embed_url, text_a)
            vec_b = fetch_embedding_vector(embed_url, text_b)
            if vec_a and vec_b:
                return max(0.0, min(1.0, cosine_similarity(vec_a, vec_b)))
        return tfidf_cosine_similarity(text_a, text_b, corpus=corpus)

    def check(self, candidate_goal: str, past_goals: list[str], embed_url: str = "") -> dict[str, Any]:
        cleaned_candidate = str(candidate_goal or "").strip()
        recent_past = [str(item).strip() for item in (past_goals or [])[-30:] if str(item).strip()]
        if not cleaned_candidate or not recent_past:
            return {"rejected": False, "sim_score": 0.0, "matched_old": "", "repeat_topic": ""}
        best_sim = 0.0
        best_match = ""
        for old_goal in recent_past:
            sim_value = self.compute_similarity(cleaned_candidate, old_goal, corpus=recent_past, embed_url=embed_url)
            if sim_value > best_sim:
                best_sim = sim_value
                best_match = old_goal
        rounded_sim = round(best_sim, 3)
        if best_sim > self.threshold:
            return {
                "rejected": True,
                "sim_score": rounded_sim,
                "matched_old": compress_text(best_match, 100),
                "repeat_topic": "",
            }

        # Soft topic/concept cooldown catches paraphrased loops like repeated lofi/grapher/architecture quests.
        cand_unigrams, cand_bigrams = _extract_topic_concepts(cleaned_candidate)
        recent_window = recent_past[-15:]
        if cand_unigrams and len(recent_window) >= 2:
            unigram_counts: collections.Counter[str] = collections.Counter()
            unigram_latest: dict[str, str] = {}
            bigram_recent_hits: dict[str, str] = {}
            for offset, old_goal in enumerate(recent_window):
                old_uni, old_bi = _extract_topic_concepts(old_goal)
                for tok in old_uni:
                    unigram_counts[tok] += 1
                    unigram_latest[tok] = old_goal
                if offset >= max(0, len(recent_window) - 8) and len(cand_unigrams & old_uni) >= 2:
                    for bg in (cand_bigrams & old_bi):
                        bigram_recent_hits[bg] = old_goal

            if bigram_recent_hits:
                repeated_bg = sorted(bigram_recent_hits.keys())[0]
                return {
                    "rejected": True,
                    "sim_score": max(rounded_sim, 0.85),
                    "matched_old": compress_text(bigram_recent_hits[repeated_bg], 100),
                    "repeat_topic": repeated_bg.replace("_", " "),
                }
            if len(recent_window) >= 3:
                overused = [
                    (unigram_counts[tok], tok)
                    for tok in cand_unigrams
                    if unigram_counts[tok] >= 2
                ]
                if overused:
                    overused.sort(reverse=True)
                    _, hot_token = overused[0]
                    return {
                        "rejected": True,
                        "sim_score": max(rounded_sim, 0.85),
                        "matched_old": compress_text(unigram_latest[hot_token], 100),
                        "repeat_topic": hot_token.replace("_", " "),
                    }

        return {"rejected": False, "sim_score": rounded_sim, "matched_old": compress_text(best_match, 100), "repeat_topic": ""}


class CuriosityGrid:
    """MAP-Elites coverage grid (tool_family x action_style) in memory/curiosity_grid.json."""

    def __init__(self, memory_dir: pathlib.Path) -> None:
        self.path = memory_dir / "curiosity_grid.json"
        memory_dir.mkdir(parents=True, exist_ok=True)
        self.cells: dict[str, int] = {}
        self._load()

    @staticmethod
    def _cell_key(tool_family: str, action_style: str) -> str:
        return f"{tool_family}|{action_style}"

    def _load(self) -> None:
        for family in TOOL_FAMILIES:
            for style in ACTION_STYLES:
                self.cells[self._cell_key(family, style)] = 0
        if not self.path.is_file():
            return
        try:
            payload = json.loads(self.path.read_text(encoding="utf-8"))
            if isinstance(payload, dict):
                for key, value in payload.items():
                    if key in self.cells:
                        self.cells[key] = max(0, int(value))
        except (OSError, ValueError, json.JSONDecodeError):
            pass

    def save(self) -> None:
        self.path.write_text(json.dumps(self.cells, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    def pick_underexplored_cell(self) -> tuple[str, str]:
        zero_cells = [key for key, count in self.cells.items() if count == 0]
        if zero_cells:
            chosen_key = random.choice(zero_cells)
        else:
            min_visits = min(self.cells.values())
            candidates = [key for key, count in self.cells.items() if count == min_visits]
            chosen_key = random.choice(candidates)
        family, style = chosen_key.split("|", 1)
        return family, style

    def record_cell_visit(self, tool_family: str, action_style: str) -> int:
        family = tool_family if tool_family in TOOL_FAMILIES else "gui_app"
        style = action_style if action_style in ACTION_STYLES else "explore"
        key = self._cell_key(family, style)
        self.cells[key] = int(self.cells.get(key, 0)) + 1
        self.save()
        return self.cells[key]


class CuriosityBoard:
    """Compact open-question board (hard cap = 5 open) separating SURPRISE from ERROR."""

    def __init__(self, memory_dir: pathlib.Path, max_open: int = MAX_OPEN_CURIOSITY_QUESTIONS) -> None:
        self.memory_dir = memory_dir
        self.board_path = memory_dir / "curiosity_board.md"
        self.archive_path = memory_dir / "curiosity_archive.md"
        self.state_path = memory_dir / "curiosity_state.json"
        self.max_open = max(1, int(max_open))
        self.memory_dir.mkdir(parents=True, exist_ok=True)
        self.next_id = 1
        self.open_items: list[dict[str, Any]] = []
        self.aha_items: list[dict[str, Any]] = []
        self._load()

    def _load(self) -> None:
        if not self.state_path.is_file():
            return
        try:
            payload = json.loads(self.state_path.read_text(encoding="utf-8"))
            if isinstance(payload, dict):
                self.next_id = max(1, int(payload.get("next_id") or 1))
                self.open_items = [item for item in (payload.get("open_items") or []) if isinstance(item, dict)]
                self.aha_items = [item for item in (payload.get("aha_items") or []) if isinstance(item, dict)]
        except (OSError, ValueError, json.JSONDecodeError):
            pass

    def _save(self) -> None:
        payload = {
            "next_id": int(self.next_id),
            "open_items": self.open_items,
            "aha_items": self.aha_items[-30:],
        }
        self.state_path.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        lines = ["# Freefall Curiosity Board", ""]
        for item in self.open_items:
            lines.append(f"[? {item['id']} | step {item['step']}] {item['question']}")
            if item.get("probe"):
                lines.append(f"[PROBE] {item['probe']}")
        for aha in self.aha_items[-5:]:
            lines.append(f"[AHA!] ({aha['id']}) {aha['insight']}")
        self.board_path.write_text("\n".join(lines) + "\n", encoding="utf-8")

    @staticmethod
    def is_surprise(expect_text: str, actual_delta: str, delta_kind: str) -> bool:
        if delta_kind != "changed":
            return False
        cleaned_expect = str(expect_text or "").strip()
        cleaned_actual = str(actual_delta or "").strip()
        if not cleaned_expect or not cleaned_actual:
            return False
        if is_noise_delta(cleaned_actual):
            return False
        expect_tokens = set(re.findall(r"[a-z0-9]{3,}", cleaned_expect.lower()))
        actual_tokens = set(re.findall(r"[a-z0-9]{3,}", cleaned_actual.lower()))
        if not expect_tokens:
            return False
        overlap = len(expect_tokens & actual_tokens) / float(len(expect_tokens))
        return overlap < 0.25

    def open_question(self, step: int, question_text: str) -> dict[str, Any]:
        clean_question = compress_text(str(question_text or "").replace("\n", " "), 140)
        question_id = f"Q{self.next_id:02d}"
        self.next_id += 1
        entry = {"id": question_id, "step": int(step), "question": clean_question, "probe": "", "probe_steps": 0}
        self.open_items.append(entry)
        while len(self.open_items) > self.max_open:
            archived = self.open_items.pop(0)
            if not self.archive_path.exists():
                self.archive_path.write_text("# Archived Curiosity Questions\n\n", encoding="utf-8")
            with self.archive_path.open("a", encoding="utf-8") as handle:
                handle.write(f"- [? {archived['id']} | step {archived['step']}] {archived['question']}\n")
        self._save()
        return {"id": question_id, "line": f"[? {question_id} | step {int(step)}] {clean_question}"}

    def start_probe(self, question_id: str, probe_text: str) -> bool:
        clean_probe = compress_text(str(probe_text or "").replace("\n", " "), 120)
        for item in self.open_items:
            if item.get("id") == question_id:
                item["probe"] = clean_probe
                item["probe_steps"] = int(item.get("probe_steps") or 0) + 1
                self._save()
                return True
        return False

    def resolve_aha(
        self,
        question_id: str,
        aha_text: str,
        step: int,
        memory: MemoryStore | None = None,
        manual_store: ManualStore | None = None,
        tool_name: str = "",
    ) -> dict[str, Any] | None:
        if any(pattern.search(str(aha_text or "")) for pattern in _SURPRISE_NOISE_PATTERNS):
            return None
        clean_aha = compress_text(str(aha_text or "").replace("\n", " "), 150)
        target = next((item for item in self.open_items if item.get("id") == question_id), None)
        if target is None:
            return None
        self.open_items = [item for item in self.open_items if item.get("id") != question_id]
        record = {"id": question_id, "step": int(step), "question": target["question"], "insight": clean_aha}
        self.aha_items.append(record)
        self._save()
        if memory is not None and is_valid_semantic_fact(clean_aha):
            memory.add_atomic_fact(entity=tool_name or "discovery", content=clean_aha, step=step, importance=0.75)
        if manual_store is not None and tool_name and is_valid_semantic_fact(clean_aha):
            slug_key = re.sub(r"[^a-z0-9_]+", "_", tool_name.lower()).strip("_") or "discovery"
            existing = manual_store.get_manual(slug_key, "")
            updated = (existing + f"\n- {clean_aha}").strip() if existing else f"# {slug_key}\n- {clean_aha}"
            manual_store.save_manual(slug_key, updated)
        return record

    def get_summary(self) -> dict[str, Any]:
        lines: list[str] = []
        if self.board_path.is_file():
            raw_lines = [line.strip() for line in self.board_path.read_text(encoding="utf-8", errors="replace").splitlines() if line.strip() and not line.startswith("#")]
            lines = raw_lines[-5:]
        return {
            "open_count": len(self.open_items),
            "aha_count": len(self.aha_items),
            "latest_lines": lines,
        }


_WEB_OBSTACLE_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("cloudflare_turnstile", re.compile(r"cf-turnstile|challenges\.cloudflare\.com", re.IGNORECASE)),
    ("recaptcha", re.compile(r"g-recaptcha", re.IGNORECASE)),
    ("hcaptcha", re.compile(r"h-captcha", re.IGNORECASE)),
)


def detect_personal_social_composer(url: str, window_title: str, snapshot: str) -> str | None:
    """Detect accidental share/post composer pages under logged-in social accounts."""
    lowered_url = str(url or "").lower()
    lowered_window = str(window_title or "").lower()
    lowered_snap = str(snapshot or "").lower()
    composer_patterns = (
        "facebook.com/share_channel",
        "facebook.com/sharer",
        "x.com/intent/tweet",
        "x.com/compose",
        "twitter.com/intent",
        "threads.net/intent",
        "linkedin.com/sharing",
    )
    if any(pattern in lowered_url or pattern in lowered_snap for pattern in composer_patterns):
        return "social_share_composer"
    if ("facebook.com" in lowered_url or "facebook" in lowered_window) and "save this post as a draft?" in lowered_snap:
        return "social_share_composer"
    return None


def _slugify_app_lesson(app_name: str) -> str:
    cleaned = re.sub(r"[^a-z0-9]+", "_", str(app_name or "general").strip().lower()).strip("_")
    return cleaned[:48] or "general"


def list_self_built_tools(workspace: pathlib.Path, limit: int = 6) -> list[str]:
    """Scan workspace/my_tools for reusable .py/.sh helper scripts written by Freefall."""
    tools_dir = workspace / "my_tools"
    if not tools_dir.is_dir():
        return []
    entries: list[str] = []
    for item in sorted(tools_dir.iterdir()):
        if not item.is_file() or item.suffix.lower() not in {".py", ".sh"}:
            continue
        desc = ""
        try:
            for line in item.read_text(encoding="utf-8", errors="replace").splitlines()[:3]:
                if "# DESC:" in line:
                    desc = line.split("# DESC:", 1)[1].strip()[:60]
                    break
        except OSError:
            pass
        entries.append(f"my_tools/{item.name}: {desc}" if desc else f"my_tools/{item.name}")
        if len(entries) >= limit:
            break
    return entries


def load_user_lessons(workspace: pathlib.Path, app_name: str, max_chars: int = 450) -> str:
    """Load Freefall's own learned playbook lines for the current app."""
    lesson_path = workspace / "lessons" / f"{_slugify_app_lesson(app_name)}.md"
    if not lesson_path.is_file():
        return ""
    try:
        return lesson_path.read_text(encoding="utf-8", errors="replace").strip()[-max_chars:]
    except OSError:
        return ""


def record_dynamic_lesson(
    workspace: pathlib.Path,
    manual_store: ManualStore,
    app_name: str,
    stuck_pattern: str,
    winning_fix: str,
    step_number: int,
) -> pathlib.Path:
    """Persist a deduplicated 1-line recovery lesson into lessons/<app>.md and ManualStore."""
    lessons_dir = workspace / "lessons"
    lessons_dir.mkdir(parents=True, exist_ok=True)
    slug = _slugify_app_lesson(app_name)
    lesson_path = lessons_dir / f"{slug}.md"
    clean_stuck = compress_text(str(stuck_pattern or "error"), 70)
    clean_fix = compress_text(str(winning_fix or "switched approach"), 90)
    entry_line = f"- [step {int(step_number)}] Avoid {clean_stuck} -> worked: {clean_fix}"
    existing_lines: list[str] = []
    if lesson_path.is_file():
        existing_lines = [
            line.strip()
            for line in lesson_path.read_text(encoding="utf-8", errors="replace").splitlines()
            if line.strip() and not line.startswith("#")
        ]
    signature = f"Avoid {clean_stuck} -> worked: {clean_fix}".lower()
    if not any(signature in line.lower() for line in existing_lines):
        existing_lines.append(entry_line)
    trimmed = existing_lines[-15:]
    lesson_text = f"# Lessons: {app_name or 'general'}\n" + "\n".join(trimmed) + "\n"
    lesson_path.write_text(lesson_text, encoding="utf-8")
    return lesson_path


def detect_web_obstacle(raw_text: str) -> str | None:
    """Detect CAPTCHA or bot gates so the agent closes the tab immediately instead of interacting."""
    blob = str(raw_text or "")
    if not blob:
        return None
    for obstacle_kind, pattern in _WEB_OBSTACLE_PATTERNS:
        if pattern.search(blob):
            return obstacle_kind
    return None


def compute_say_rate(mood_value: int, energy_value: int, is_big_win: bool = False) -> int:
    if int(energy_value) <= 25:
        return 150
    if int(mood_value) <= 30 or is_big_win:
        return 215
    return 185


def build_emotion_directive(
    mood_value: int,
    energy_value: int,
    escalation_level: int = 0,
    repeat_count: int = 0,
    is_surprise: bool = False,
    is_big_win: bool = False,
) -> dict[str, Any]:
    """Earned-contrast emotion directive: deadpan baseline, spikes only on real events."""
    mood_int = int(mood_value)
    energy_int = int(energy_value)
    esc_int = int(escalation_level)
    repeat_int = int(repeat_count)
    allow_mild = mood_int <= 35 or esc_int >= 2 or repeat_int >= 2
    allow_heavy = mood_int <= 20 or repeat_int >= 3
    speech_rate = compute_say_rate(mood_int, energy_int, is_big_win=is_big_win)

    if is_big_win:
        return {
            "tone": "hype",
            "directive": "TONE (hype win): Short hyped reaction ('WAIT IT ACTUALLY WORKED?!', 'I'm built different.').",
            "speech_rate": speech_rate,
            "allow_mild_profanity": allow_mild,
            "allow_heavy_profanity": allow_heavy,
        }
    if is_surprise:
        return {
            "tone": "surprise",
            "directive": "TONE (shocked): Blunt 1-4 word reaction ('Wait... what?', 'Hold on.', 'Oh.').",
            "speech_rate": speech_rate,
            "allow_mild_profanity": allow_mild,
            "allow_heavy_profanity": allow_heavy,
        }
    if allow_heavy:
        return {
            "tone": "rage",
            "directive": "TONE (tilted): Frustrated vent allowed (raw swear okay if truly stuck), email An if rage-quitting.",
            "speech_rate": speech_rate,
            "allow_mild_profanity": True,
            "allow_heavy_profanity": True,
        }
    if allow_mild:
        return {
            "tone": "frustrated",
            "directive": "TONE (annoyed): Mild spice okay ('what the hell', 'screw this', 'this is rigged'). Stay punchy.",
            "speech_rate": speech_rate,
            "allow_mild_profanity": True,
            "allow_heavy_profanity": False,
        }
    if energy_int <= 25:
        return {
            "tone": "sleepy",
            "directive": "TONE (sleepy 3am brain): Slow, slightly delirious, concise complaining.",
            "speech_rate": speech_rate,
            "allow_mild_profanity": False,
            "allow_heavy_profanity": False,
        }
    return {
        "tone": "deadpan",
        "directive": "TONE (deadpan): Dry, calm, lightly sarcastic. Occasional 1-4 word speak ('Bruh.', 'Nope.', 'Oh.').",
        "speech_rate": speech_rate,
        "allow_mild_profanity": False,
        "allow_heavy_profanity": False,
    }


def build_feynman_reflection(topic: str, before_belief: str, observed: str, takeaway: str) -> str:
    clean_before = compress_text(str(before_belief or "it would behave normally"), 70)
    clean_obs = compress_text(str(observed or "a different result"), 80)
    clean_takeaway = compress_text(str(takeaway or f"{topic} works differently than expected"), 80)
    return f"Before I thought {clean_before}, ran it and saw {clean_obs}, so {clean_takeaway}."


# Freefall v6-clean Module 1: watch_video & listen_audio (0 extra PC VRAM)
def probe_audio_support(brain_url: str, model_name: str, timeout_seconds: float = 8.0) -> bool:
    """One-shot 2s sine WAV probe to verify native input_audio support on llama-server."""
    if not brain_url:
        return False
    buffer = io.BytesIO()
    with wave.open(buffer, "wb") as wav_handle:
        wav_handle.setnchannels(1)
        wav_handle.setsampwidth(2)
        wav_handle.setframerate(16000)
        frames = b"".join(
            struct.pack("<h", int(7000 * math.sin(2.0 * math.pi * 440.0 * sample_i / 16000.0)))
            for sample_i in range(16000 * 2)
        )
        wav_handle.writeframes(frames)
    audio_b64 = base64.b64encode(buffer.getvalue()).decode("ascii")
    payload = json.dumps(
        {
            "model": model_name,
            "messages": [
                {
                    "role": "user",
                    "content": [
                        {"type": "text", "text": "Reply OK if you hear audio."},
                        {"type": "input_audio", "input_audio": {"data": audio_b64, "format": "wav"}},
                    ],
                }
            ],
            "max_tokens": 12,
        }
    ).encode("utf-8")
    request_obj = urllib.request.Request(
        brain_url,
        data=payload,
        headers={"Content-Type": "application/json"},
        method="POST",
    )
    try:
        with urllib.request.urlopen(request_obj, timeout=timeout_seconds) as response:
            return response.status == 200
    except (urllib.error.URLError, TimeoutError, ValueError, OSError):
        return False


def extract_youtube_audio_chunk_wav(
    url: str,
    start_seconds: float,
    duration_seconds: float,
    output_wav: pathlib.Path,
) -> tuple[bool, dict[str, Any]]:
    """Download an 8s audio section from YouTube via yt-dlp --download-sections + local ffmpeg when TCC blocks capture_audio."""
    shell_env = build_shell_env()
    ytdlp_bin = shutil.which("yt-dlp", path=shell_env.get("PATH"))
    ffmpeg_bin = shutil.which("ffmpeg", path=shell_env.get("PATH"))
    if not ytdlp_bin or not ffmpeg_bin or not str(url or "").lower().startswith(("http://", "https://")):
        return False, {}
    output_wav.parent.mkdir(parents=True, exist_ok=True)
    start_val = max(0.0, float(start_seconds))
    end_val = start_val + max(2.0, min(12.0, float(duration_seconds)))
    temp_stem = output_wav.parent / "live_ears_dl"
    for stale in output_wav.parent.glob("live_ears_dl.*"):
        stale.unlink(missing_ok=True)
    try:
        download_proc = subprocess.run(
            [
                ytdlp_bin,
                "--no-playlist",
                "--quiet",
                "--no-warnings",
                "--ffmpeg-location", ffmpeg_bin,
                "-f", "bestaudio",
                "--download-sections", f"*{start_val:.1f}-{end_val:.1f}",
                "-o", f"{temp_stem}.%(ext)s",
                url,
            ],
            capture_output=True,
            text=True,
            timeout=25,
            env=shell_env,
            check=False,
        )
        downloaded = sorted(output_wav.parent.glob("live_ears_dl.*"))
        if download_proc.returncode != 0 or not downloaded:
            return False, {}
        source_media = downloaded[0]
        ffmpeg_proc = subprocess.run(
            [
                ffmpeg_bin,
                "-y",
                "-i", str(source_media),
                "-ac", "1",
                "-ar", "16000",
                "-sample_fmt", "s16",
                str(output_wav),
            ],
            capture_output=True,
            timeout=15,
            env=shell_env,
            check=False,
        )
        source_media.unlink(missing_ok=True)
        if ffmpeg_proc.returncode == 0 and output_wav.is_file() and output_wav.stat().st_size > 1000:
            return True, extract_audio_dsp_stats(output_wav)
    except (subprocess.TimeoutExpired, OSError):
        for stale in output_wav.parent.glob("live_ears_dl.*"):
            stale.unlink(missing_ok=True)
    return False, {}


def extract_video_contact_sheet(
    video_path: pathlib.Path,
    output_jpeg: pathlib.Path,
    timeout_seconds: float = 25.0,
) -> bool:
    """Extract 6 keyframes from a local video into one 2x3 JPEG grid (1280x720)."""
    shell_env = build_shell_env()
    ffmpeg_bin = shutil.which("ffmpeg", path=shell_env.get("PATH"))
    ffprobe_bin = shutil.which("ffprobe", path=shell_env.get("PATH"))
    if not ffmpeg_bin or not video_path.is_file():
        return False
    duration_sec = 12.0
    if ffprobe_bin:
        try:
            probe_proc = subprocess.run(
                [ffprobe_bin, "-v", "error", "-show_entries", "format=duration", "-of", "default=noprint_wrappers=1:nokey=1", str(video_path)],
                capture_output=True,
                text=True,
                timeout=8,
                env=shell_env,
                check=False,
            )
            parsed_dur = float((probe_proc.stdout or "").strip())
            if parsed_dur > 0.2:
                duration_sec = parsed_dur
        except (OSError, ValueError, subprocess.TimeoutExpired):
            pass
    sample_fps = max(0.05, 6.0 / max(1.0, duration_sec))
    output_jpeg.parent.mkdir(parents=True, exist_ok=True)
    command = [
        ffmpeg_bin,
        "-y",
        "-i",
        str(video_path),
        "-vf",
        f"fps={sample_fps:.4f},scale=426:240:force_original_aspect_ratio=decrease,pad=426:240:(ow-iw)/2:(oh-ih)/2,tile=3x2",
        "-frames:v",
        "1",
        "-q:v",
        "4",
        str(output_jpeg),
    ]
    try:
        proc = subprocess.run(
            command,
            capture_output=True,
            timeout=timeout_seconds,
            env=shell_env,
            check=False,
        )
        return proc.returncode == 0 and output_jpeg.is_file() and output_jpeg.stat().st_size > 256
    except (OSError, subprocess.TimeoutExpired):
        return False


def extract_audio_dsp_stats(audio_path: pathlib.Path, timeout_seconds: float = 15.0) -> dict[str, Any]:
    shell_env = build_shell_env()
    ffmpeg_bin = shutil.which("ffmpeg", path=shell_env.get("PATH"))
    ffprobe_bin = shutil.which("ffprobe", path=shell_env.get("PATH"))
    stats: dict[str, Any] = {
        "duration_sec": 0.0,
        "mean_volume_db": None,
        "max_volume_db": None,
        "silence_ratio": 0.0,
    }
    if not audio_path.is_file():
        return stats
    if ffprobe_bin:
        try:
            probe_proc = subprocess.run(
                [ffprobe_bin, "-v", "error", "-show_entries", "format=duration", "-of", "default=noprint_wrappers=1:nokey=1", str(audio_path)],
                capture_output=True,
                text=True,
                timeout=8,
                env=shell_env,
                check=False,
            )
            stats["duration_sec"] = round(float((probe_proc.stdout or "0").strip() or 0.0), 2)
        except (OSError, ValueError, subprocess.TimeoutExpired):
            pass
    if ffmpeg_bin:
        try:
            null_sink = "NUL" if os.name == "nt" else "/dev/null"  # house-lint-disable-line -- POSIX null sink guarded by os.name
            dsp_proc = subprocess.run(
                [ffmpeg_bin, "-i", str(audio_path), "-af", "volumedetect", "-f", "null", null_sink],
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=timeout_seconds,
                env=shell_env,
                check=False,
            )
            stderr_text = dsp_proc.stderr or ""
            mean_match = re.search(r"mean_volume:\s*(-?\d+(?:\.\d+)?)\s*dB", stderr_text)
            max_match = re.search(r"max_volume:\s*(-?\d+(?:\.\d+)?)\s*dB", stderr_text)
            if mean_match:
                stats["mean_volume_db"] = float(mean_match.group(1))
            if max_match:
                stats["max_volume_db"] = float(max_match.group(1))
        except (OSError, ValueError, subprocess.TimeoutExpired):
            pass
    return stats


def format_mmss(seconds_value: float) -> str:
    whole_seconds = int(max(0.0, float(seconds_value)))
    minutes_part, seconds_part = divmod(whole_seconds, 60)
    return f"{minutes_part}:{seconds_part:02d}"


def _parse_vtt_timestamp(raw_timestamp: str) -> float:
    cleaned = str(raw_timestamp or "").strip().split()[0].replace(",", ".")
    pieces = cleaned.split(":")
    try:
        if len(pieces) == 3:
            return float(pieces[0]) * 3600.0 + float(pieces[1]) * 60.0 + float(pieces[2])
        if len(pieces) == 2:
            return float(pieces[0]) * 60.0 + float(pieces[1])
        return float(pieces[0])
    except (TypeError, ValueError):
        return 0.0


def parse_vtt_cues(raw_vtt: str) -> tuple[list[dict[str, Any]], float]:
    """Parse VTT text into timestamped caption cues and total duration in seconds."""
    cues: list[dict[str, Any]] = []
    max_end = 0.0
    last_text = ""
    current_start: float | None = None
    current_end: float | None = None
    buffer_lines: list[str] = []

    def flush_cue() -> None:
        nonlocal current_start, current_end, buffer_lines, max_end, last_text
        if current_start is None or current_end is None or not buffer_lines:
            current_start = None
            current_end = None
            buffer_lines = []
            return
        cue_text = " ".join(buffer_lines).strip()
        if cue_text and cue_text != last_text:
            cues.append({"start": current_start, "end": current_end, "text": cue_text})
            last_text = cue_text
        max_end = max(max_end, current_end)
        current_start = None
        current_end = None
        buffer_lines = []

    for line in str(raw_vtt or "").splitlines():
        raw_line = line.strip()
        if not raw_line:
            flush_cue()
            continue
        if "-->" in raw_line:
            flush_cue()
            left_part, right_part = raw_line.split("-->", 1)
            current_start = _parse_vtt_timestamp(left_part)
            current_end = _parse_vtt_timestamp(right_part)
            continue
        if current_start is None:
            continue
        stripped = re.sub(r"<[^>]+>", "", raw_line).strip()
        if not stripped or stripped.startswith(("WEBVTT", "Kind:", "Language:")):
            continue
        if not buffer_lines or buffer_lines[-1] != stripped:
            buffer_lines.append(stripped)
    flush_cue()
    return cues, max_end


def fetch_video_transcript_chunks(target: str, workspace: pathlib.Path) -> tuple[list[dict[str, Any]], float]:
    """Fetch and cache timestamped VTT caption cues for an HTTP(S) video target."""
    if not str(target or "").lower().startswith(("http://", "https://")):
        return [], 0.0
    sub_dir = workspace / ".cache_subs"
    sub_dir.mkdir(parents=True, exist_ok=True)
    cache_key = hashlib.sha256(normalize_url_key(str(target)).encode("utf-8")).hexdigest()[:12]
    cache_path = sub_dir / f"chunks_{cache_key}.json"
    if cache_path.is_file():
        try:
            payload = json.loads(cache_path.read_text(encoding="utf-8", errors="replace"))
            cues_data = payload.get("cues")
            if isinstance(cues_data, list):
                return cues_data, float(payload.get("duration") or 0.0)
        except (OSError, ValueError, json.JSONDecodeError):
            pass
    shell_env = build_shell_env()
    ytdlp_bin = shutil.which("yt-dlp", path=shell_env.get("PATH"))
    if not ytdlp_bin:
        return [], 0.0
    out_template = str(sub_dir / f"cap_{cache_key}.%(ext)s")
    try:
        subprocess.run(
            [
                ytdlp_bin,
                "--write-auto-sub",
                "--write-sub",
                "--sub-lang",
                "en,vi",
                "--sub-format",
                "vtt",
                "--skip-download",
                "-o",
                out_template,
                target,
            ],
            capture_output=True,
            timeout=20,
            env=shell_env,
            check=False,
        )
        vtt_files = sorted(sub_dir.glob(f"cap_{cache_key}*.vtt"), key=lambda item: item.stat().st_mtime, reverse=True)
        if not vtt_files:
            return [], 0.0
        raw_vtt = vtt_files[0].read_text(encoding="utf-8", errors="replace")
        cues, duration = parse_vtt_cues(raw_vtt)
        try:
            cache_path.write_text(
                json.dumps({"cues": cues, "duration": duration}, ensure_ascii=False),
                encoding="utf-8",
            )
        except OSError:
            pass
        return cues, duration
    except (OSError, subprocess.TimeoutExpired):
        return [], 0.0


def fetch_video_transcript(target: str, workspace: pathlib.Path, limit: int = MAX_VIDEO_TRANSCRIPT_CHARS) -> str:
    """Prefer YouTube auto-captions via yt-dlp when available; cap strictly <= 1000 chars."""
    if not str(target or "").lower().startswith(("http://", "https://")):
        return ""
    shell_env = build_shell_env()
    ytdlp_bin = shutil.which("yt-dlp", path=shell_env.get("PATH"))
    if not ytdlp_bin:
        return ""
    sub_dir = workspace / ".cache_subs"
    sub_dir.mkdir(parents=True, exist_ok=True)
    out_template = str(sub_dir / "cap.%(ext)s")
    try:
        subprocess.run(
            [
                ytdlp_bin,
                "--write-auto-sub",
                "--write-sub",
                "--sub-lang",
                "en,vi",
                "--sub-format",
                "vtt",
                "--skip-download",
                "-o",
                out_template,
                target,
            ],
            capture_output=True,
            timeout=20,
            env=shell_env,
            check=False,
        )
        vtt_files = sorted(sub_dir.glob("cap*.vtt"), key=lambda item: item.stat().st_mtime, reverse=True)
        if not vtt_files:
            return ""
        raw_vtt = vtt_files[0].read_text(encoding="utf-8", errors="replace")
        cleaned_lines: list[str] = []
        seen_lines: set[str] = set()
        for line in raw_vtt.splitlines():
            stripped = re.sub(r"<[^>]+>", "", line).strip()
            if not stripped or stripped.startswith(("WEBVTT", "Kind:", "Language:")) or "-->" in stripped:
                continue
            if stripped not in seen_lines:
                seen_lines.add(stripped)
                cleaned_lines.append(stripped)
        return compress_text(" ".join(cleaned_lines), max(100, int(limit)))
    except (OSError, subprocess.TimeoutExpired):
        return ""


def attach_audio_suffix(
    messages: list[dict[str, Any]],
    audio_b64: str,
    audio_format: str = "wav",
) -> list[dict[str, Any]]:
    if not audio_b64 or not messages:
        return messages
    updated = list(messages)
    last_message = dict(updated[-1])
    existing_content = last_message.get("content")
    audio_part = {
        "type": "input_audio",
        "input_audio": {"data": audio_b64, "format": str(audio_format or "wav")},
    }
    if isinstance(existing_content, list):
        last_message["content"] = list(existing_content) + [audio_part]
    else:
        last_message["content"] = [
            {"type": "text", "text": str(existing_content or "")},
            audio_part,
        ]
    updated[-1] = last_message
    return updated


# Freefall v6-clean Module 2: UniversalFileReader with Zip-Slip & Zip-Bomb guards
def inspect_jwt_unverified(token_text: str) -> dict[str, Any] | None:
    cleaned = str(token_text or "").strip()
    parts = cleaned.split(".")
    if len(parts) != 3:
        return None
    try:
        decoded_parts: list[dict[str, Any]] = []
        for segment in parts[:2]:
            padded = segment + "=" * ((4 - len(segment) % 4) % 4)
            raw_bytes = base64.urlsafe_b64decode(padded.encode("ascii"))
            parsed = json.loads(raw_bytes.decode("utf-8"))
            if not isinstance(parsed, dict):
                return None
            decoded_parts.append(parsed)
        return {"header": decoded_parts[0], "payload": decoded_parts[1]}
    except (ValueError, binascii.Error, json.JSONDecodeError, UnicodeDecodeError):
        return None


def safe_extract_zip_summary(
    zip_path: pathlib.Path,
    extract_dir: pathlib.Path | None = None,
    max_bytes: int = MAX_ARCHIVE_EXTRACT_BYTES,
    max_files: int = MAX_ARCHIVE_FILES,
    max_ratio: float = MAX_ARCHIVE_RATIO,
    password: str = "",
) -> tuple[bool, str]:
    """Safely inspect/extract zip while rejecting Zip-Slip (../, symlinks) and streaming Zip Bombs."""
    if not zip_path.is_file():
        return False, "zip file not found"
    compressed_total = max(1, zip_path.stat().st_size)
    target_root = os.path.realpath(str(extract_dir)) if extract_dir is not None else ""
    if extract_dir is not None:
        extract_dir.mkdir(parents=True, exist_ok=True)
    secret_bytes = password.encode("utf-8") if password else None
    try:
        with zipfile.ZipFile(str(zip_path), "r") as archive:
            infos = archive.infolist()
            if len(infos) > max_files:
                return False, f"BLOCKED (zip_bomb_file_count): {len(infos)} > {max_files}"
            total_uncompressed = 0
            entries_preview: list[str] = []
            for info in infos:
                member_name = info.filename
                if member_name.startswith(("/", "\\")) or ".." in pathlib.PurePosixPath(member_name.replace("\\", "/")).parts:
                    return False, f"BLOCKED (zip_slip): unsafe member '{member_name}'"
                unix_mode = (info.external_attr >> 16) & 0o170000
                if unix_mode == 0o120000:
                    return False, f"BLOCKED (zip_slip_symlink): symlink '{member_name}'"
                if extract_dir is not None:
                    dest_real = os.path.realpath(os.path.join(target_root, member_name))
                    if os.path.commonpath([target_root, dest_real]) != target_root:
                        return False, f"BLOCKED (zip_slip): path escape '{member_name}'"
                if info.is_dir():
                    entries_preview.append(member_name)
                    continue
                if info.flag_bits & 0x1 and not secret_bytes:
                    return False, f"encrypted_zip: '{member_name}' requires args.key"
                with archive.open(info, "r", pwd=secret_bytes) as member_handle:
                    out_handle = None
                    if extract_dir is not None:
                        out_path = pathlib.Path(os.path.realpath(os.path.join(target_root, member_name)))
                        out_path.parent.mkdir(parents=True, exist_ok=True)
                        out_handle = out_path.open("wb")
                    try:
                        while True:
                            chunk = member_handle.read(65536)
                            if not chunk:
                                break
                            total_uncompressed += len(chunk)
                            if total_uncompressed > max_bytes:
                                return False, f"BLOCKED (zip_bomb_size): > {max_bytes} bytes"
                            if (total_uncompressed / float(compressed_total)) > max_ratio:
                                return False, f"BLOCKED (zip_bomb_ratio): ratio > {max_ratio:.0f}x"
                            if out_handle is not None:
                                out_handle.write(chunk)
                    finally:
                        if out_handle is not None:
                            out_handle.close()
                entries_preview.append(f"{member_name} ({info.file_size}B)")
            return True, f"zip ok: {len(entries_preview)} entries, {total_uncompressed}B total | " + ", ".join(entries_preview[:15])
    except RuntimeError as runtime_error:
        return False, f"zip error: {compress_text(str(runtime_error), 120)}"
    except (zipfile.BadZipFile, OSError) as zip_error:
        return False, f"invalid zip: {compress_text(str(zip_error), 120)}"


def safe_decompress_zlib(raw_bytes: bytes, max_bytes: int = MAX_ARCHIVE_EXTRACT_BYTES) -> tuple[bool, bytes]:
    decompressor = zlib.decompressobj()
    try:
        output = decompressor.decompress(raw_bytes, max_length=max_bytes + 1)
        if len(output) > max_bytes or decompressor.unconsumed_tail:
            return False, b""
        return True, output
    except zlib.error:
        return False, b""


def safe_inspect_tar(
    tar_path: pathlib.Path,
    max_bytes: int = MAX_ARCHIVE_EXTRACT_BYTES,
    max_files: int = MAX_ARCHIVE_FILES,
) -> tuple[bool, str]:
    try:
        with tarfile.open(str(tar_path), "r:*") as archive:
            members = archive.getmembers()
            if len(members) > max_files:
                return False, f"BLOCKED (tar_file_count): {len(members)} > {max_files}"
            total_size = 0
            names: list[str] = []
            for member in members:
                if member.issym() or member.islnk():
                    return False, f"BLOCKED (tar_link): '{member.name}'"
                if member.name.startswith("/") or ".." in pathlib.PurePosixPath(member.name).parts:
                    return False, f"BLOCKED (tar_slip): '{member.name}'"
                total_size += max(0, int(member.size))
                if total_size > max_bytes:
                    return False, f"BLOCKED (tar_size): > {max_bytes} bytes"
                names.append(f"{member.name} ({member.size}B)")
            return True, f"tar ok (PEP 706 filter=data): {len(names)} entries | " + ", ".join(names[:15])
    except (tarfile.TarError, OSError) as tar_error:
        return False, f"invalid tar: {compress_text(str(tar_error), 120)}"


def inspect_file_universal(
    raw_path: str,
    workspace: pathlib.Path,
    decode_mode: str = "",
    key: str = "",
    max_chars: int = MAX_FILE_READ_CHARS,
) -> tuple[bool, str, bool]:
    """Universal sandboxed file inspector. Returns (ok, text, special_decoded)."""
    resolved = resolve_sandbox_path(raw_path, workspace)
    if resolved is None:
        return False, "BLOCKED (path_outside_sandbox)", False
    if not resolved.is_file():
        return False, f"file not found: {raw_path}", False

    suffix = resolved.suffix.lower()
    mode = str(decode_mode or "").strip().lower()
    shell_env = build_shell_env()

    if mode == "base64":
        raw_text = resolved.read_text(encoding="utf-8", errors="replace").strip()
        try:
            decoded = base64.b64decode(raw_text, validate=False).decode("utf-8", errors="replace")
            return True, compress_text(f"[base64 decoded]\n{decoded}", max_chars), True
        except (ValueError, binascii.Error) as err:
            return False, f"base64 decode error: {err}", False
    if mode == "hex":
        raw_text = re.sub(r"\s+", "", resolved.read_text(encoding="utf-8", errors="replace"))
        try:
            decoded = bytes.fromhex(raw_text).decode("utf-8", errors="replace")
            return True, compress_text(f"[hex decoded]\n{decoded}", max_chars), True
        except ValueError as err:
            return False, f"hex decode error: {err}", False
    if mode == "rot13":
        raw_text = resolved.read_text(encoding="utf-8", errors="replace")
        return True, compress_text(f"[rot13 decoded]\n{codecs.decode(raw_text, 'rot_13')}", max_chars), True
    if mode == "jwt":
        raw_text = resolved.read_text(encoding="utf-8", errors="replace").strip()
        jwt_data = inspect_jwt_unverified(raw_text)
        if jwt_data is None:
            return False, "invalid JWT format", False
        return True, compress_text(f"[jwt unverified]\n{json.dumps(jwt_data, ensure_ascii=False)}", max_chars), True
    if mode in {"zlib", "gzip"}:
        raw_bytes = resolved.read_bytes()
        if mode == "gzip":
            try:
                with gzip.GzipFile(fileobj=io.BytesIO(raw_bytes)) as gz_handle:
                    out_bytes = gz_handle.read(MAX_ARCHIVE_EXTRACT_BYTES + 1)
                if len(out_bytes) > MAX_ARCHIVE_EXTRACT_BYTES:
                    return False, "BLOCKED (gzip_bomb_size)", False
                return True, compress_text(f"[gzip decoded]\n{out_bytes.decode('utf-8', errors='replace')}", max_chars), True
            except OSError as err:
                return False, f"gzip error: {err}", False
        ok_zlib, out_bytes = safe_decompress_zlib(raw_bytes)
        if not ok_zlib:
            return False, "BLOCKED (zlib_invalid_or_bomb)", False
        return True, compress_text(f"[zlib decoded]\n{out_bytes.decode('utf-8', errors='replace')}", max_chars), True
    if mode == "openssl" and key:
        openssl_bin = shutil.which("openssl", path=shell_env.get("PATH"))
        if not openssl_bin:
            return False, "openssl not available", False
        proc = subprocess.run(
            [openssl_bin, "enc", "-d", "-aes-256-cbc", "-pbkdf2", "-in", str(resolved), "-pass", f"pass:{key}"],
            capture_output=True,
            timeout=10,
            env=shell_env,
            check=False,
        )
        if proc.returncode != 0:
            return False, f"openssl decrypt failed: {(proc.stderr or b'').decode('utf-8', errors='replace')[:140]}", False
        return True, compress_text(f"[openssl decrypted]\n{proc.stdout.decode('utf-8', errors='replace')}", max_chars), True

    if suffix == ".zip":
        ok_zip, zip_msg = safe_extract_zip_summary(resolved, password=key)
        return ok_zip, zip_msg, ok_zip
    if suffix in {".tar", ".tgz", ".gz"} and resolved.name.lower().endswith((".tar", ".tar.gz", ".tgz", ".tar.bz2")):
        ok_tar, tar_msg = safe_inspect_tar(resolved)
        return ok_tar, tar_msg, ok_tar

    if suffix in {".sqlite", ".db", ".sqlite3"}:
        try:
            connection = sqlite3.connect(f"file:{resolved}?mode=ro", uri=True, timeout=3.0)
            try:
                tables = [row[0] for row in connection.execute("SELECT name FROM sqlite_master WHERE type='table'").fetchall()]
                lines = [f"[sqlite] tables={tables}"]
                for table_name in tables[:3]:
                    safe_name = table_name.replace('"', '""')
                    count_row = connection.execute(f'SELECT COUNT(*) FROM "{safe_name}"').fetchone()
                    rows = connection.execute(f'SELECT * FROM "{safe_name}" LIMIT 10').fetchall()
                    lines.append(f"table {table_name} ({count_row[0] if count_row else 0} rows): {rows}")
                return True, compress_text("\n".join(lines), max_chars), True
            finally:
                connection.close()
        except sqlite3.Error as db_error:
            return False, f"sqlite error: {db_error}", False

    if suffix in {".csv", ".tsv"}:
        delimiter = "\t" if suffix == ".tsv" else ","
        duckdb_bin = shutil.which("duckdb", path=shell_env.get("PATH"))
        if duckdb_bin:
            escaped_path = str(resolved).replace("'", "''")
            query = f"SET memory_limit='2GB'; SELECT * FROM read_csv_auto('{escaped_path}') LIMIT 10;"
            proc = subprocess.run([duckdb_bin, "-c", query], capture_output=True, text=True, timeout=10, env=shell_env, check=False)
            if proc.returncode == 0 and proc.stdout.strip():
                return True, compress_text(f"[duckdb csv]\n{proc.stdout}", max_chars), True
        with resolved.open("r", encoding="utf-8", errors="replace", newline="") as handle:
            reader = csv.reader(handle, delimiter=delimiter)
            rows = []
            total_rows = 0
            for row in reader:
                total_rows += 1
                if len(rows) < 11:
                    rows.append(row)
        return True, compress_text(f"[csv rows={total_rows}]\n" + "\n".join(str(item) for item in rows), max_chars), True

    if suffix in {".parquet", ".xlsx"}:
        duckdb_bin = shutil.which("duckdb", path=shell_env.get("PATH"))
        if duckdb_bin:
            escaped_path = str(resolved).replace("'", "''")
            query = f"SET memory_limit='2GB'; SELECT * FROM '{escaped_path}' LIMIT 10;"
            proc = subprocess.run([duckdb_bin, "-c", query], capture_output=True, text=True, timeout=12, env=shell_env, check=False)
            if proc.returncode == 0 and proc.stdout.strip():
                return True, compress_text(f"[duckdb {suffix}]\n{proc.stdout}", max_chars), True
        return False, f"missing duckdb for {suffix} inspection", False

    if suffix == ".plist":
        try:
            with resolved.open("rb") as handle:
                plist_data = plistlib.load(handle)
            return True, compress_text(f"[plist]\n{json.dumps(plist_data, default=str, ensure_ascii=False)}", max_chars), True
        except Exception:
            plutil_bin = shutil.which("plutil", path=shell_env.get("PATH"))
            if plutil_bin:
                proc = subprocess.run([plutil_bin, "-convert", "json", "-o", "-", str(resolved)], capture_output=True, text=True, timeout=6, env=shell_env, check=False)
                if proc.returncode == 0:
                    return True, compress_text(f"[plist json]\n{proc.stdout}", max_chars), True
            return False, "plist parse failed", False

    if suffix in {".pdf", ".docx", ".pptx", ".epub", ".rtf"}:
        markitdown_bin = shutil.which("markitdown", path=shell_env.get("PATH"))
        if markitdown_bin:
            proc = subprocess.run([markitdown_bin, str(resolved)], capture_output=True, text=True, timeout=15, env=shell_env, check=False)
            if proc.returncode == 0 and proc.stdout.strip():
                return True, compress_text(f"[markitdown]\n{proc.stdout}", max_chars), True
        textutil_bin = shutil.which("textutil", path=shell_env.get("PATH"))
        if textutil_bin and suffix in {".docx", ".rtf"}:
            proc = subprocess.run([textutil_bin, "-convert", "txt", "-stdout", str(resolved)], capture_output=True, text=True, timeout=10, env=shell_env, check=False)
            if proc.returncode == 0 and proc.stdout.strip():
                return True, compress_text(f"[textutil]\n{proc.stdout}", max_chars), True
        return False, f"no converter available for {suffix}", False

    if suffix in {".png", ".jpg", ".jpeg", ".webp", ".gif", ".heic"}:
        sips_bin = shutil.which("sips", path=shell_env.get("PATH"))
        if sips_bin:
            proc = subprocess.run([sips_bin, "-g", "pixelWidth", "-g", "pixelHeight", "-g", "format", str(resolved)], capture_output=True, text=True, timeout=6, env=shell_env, check=False)
            if proc.returncode == 0:
                return True, compress_text(f"[image meta]\n{proc.stdout}", max_chars), True
        return True, f"[image] {resolved.name} ({resolved.stat().st_size}B)", False

    raw_bytes = resolved.read_bytes()[:max_chars * 2]
    if b"\x00" in raw_bytes[:512]:
        strings_bin = shutil.which("strings", path=shell_env.get("PATH"))
        if strings_bin:
            proc = subprocess.run([strings_bin, "-n", "6", str(resolved)], capture_output=True, text=True, timeout=6, env=shell_env, check=False)
            sample = "\n".join((proc.stdout or "").splitlines()[:40])
            return True, compress_text(f"[binary strings]\n{sample}", max_chars), True
        return True, f"[binary] {resolved.name} ({resolved.stat().st_size}B)", False

    text_content = raw_bytes.decode("utf-8", errors="replace")
    jwt_hit = inspect_jwt_unverified(text_content.strip())
    if jwt_hit is not None:
        return True, compress_text(f"[jwt unverified]\n{json.dumps(jwt_hit, ensure_ascii=False)}", max_chars), True
    return True, compress_text(text_content, max_chars), False


# Freefall v6-clean Module 3: Spontaneous CompanionEngine (0 extra PC VRAM)
class NotebookStore:
    """Active workspace notebook (diary, blank-slate taste, ideas, and read-only memory mirrors)."""

    def __init__(self, workspace: pathlib.Path, memory_dir: pathlib.Path) -> None:
        self.notebook_dir = workspace / "notebook"
        self.research_dir = workspace / "research"
        self.memory_dir = memory_dir
        self.notebook_dir.mkdir(parents=True, exist_ok=True)
        self.research_dir.mkdir(parents=True, exist_ok=True)
        starter_files = {
            "diary.md": "# Freefall Diary\n",
            "taste.md": "# My Taste\n\n## Music\n\n## Visual & Design Style\n\n## Favorite Rabbit Holes\n\n## Things I Dislike\n",
            "ideas.md": "# Ideas Backlog\n",
        }
        for filename, template in starter_files.items():
            target_path = self.notebook_dir / filename
            if not target_path.exists():
                target_path.write_text(template, encoding="utf-8")

    def sync_memory_mirrors(self) -> None:
        shame_source = self.memory_dir / "wall_of_shame.md"
        if shame_source.is_file():
            shame_dest = self.notebook_dir / "wall_of_shame.md"
            try:
                content = shame_source.read_text(encoding="utf-8", errors="replace")
                if not shame_dest.exists() or shame_dest.stat().st_size != len(content.encode("utf-8")):
                    shame_dest.write_text(content, encoding="utf-8")
            except OSError:
                pass
        dreams_source = self.memory_dir / "dreams"
        if dreams_source.is_dir():
            dreams_dest = self.notebook_dir / "dreams"
            dreams_dest.mkdir(parents=True, exist_ok=True)
            dream_files = sorted(
                dreams_source.glob("*.md"),
                key=lambda entry: entry.stat().st_mtime,
                reverse=True,
            )[:20]
            for dream_file in dream_files:
                dest_file = dreams_dest / dream_file.name
                try:
                    if not dest_file.exists() or dest_file.stat().st_size != dream_file.stat().st_size:
                        dest_file.write_text(dream_file.read_text(encoding="utf-8", errors="replace"), encoding="utf-8")
                except OSError:
                    pass

    def _resolve_target(self, raw_path: str) -> tuple[pathlib.Path, str] | None:
        cleaned = str(raw_path or "").strip().replace("\\", "/")
        for prefix in ("~/FreefallWorkspace/research/", "./research/", "research/"):
            if cleaned.startswith(prefix):
                rel_part = cleaned[len(prefix):].strip("/") or "notes.md"
                candidate = pathlib.Path(rel_part)
                if not candidate.suffix:
                    candidate = candidate.with_suffix(".md")
                resolved = (self.research_dir / candidate).resolve()
                try:
                    rel_res = resolved.relative_to(self.research_dir.resolve()).as_posix()
                except ValueError:
                    return None
                return resolved, f"research/{rel_res}"
        for prefix in ("~/FreefallWorkspace/notebook/", "./notebook/", "notebook/", "./"):
            if cleaned.startswith(prefix):
                cleaned = cleaned[len(prefix):]
        cleaned = cleaned.strip("/") or "diary.md"
        candidate = pathlib.Path(cleaned)
        if not candidate.suffix:
            candidate = candidate.with_suffix(".md")
        resolved = (self.notebook_dir / candidate).resolve()
        try:
            rel_note = resolved.relative_to(self.notebook_dir.resolve()).as_posix()
        except ValueError:
            return None
        return resolved, rel_note

    def _resolve_note_path(self, raw_path: str) -> pathlib.Path | None:
        target_info = self._resolve_target(raw_path)
        return target_info[0] if target_info is not None else None

    def list_summary(self) -> str:
        parts: list[str] = []
        for entry in sorted(self.notebook_dir.glob("*.md")):
            try:
                non_header = [
                    line for line in entry.read_text(encoding="utf-8", errors="replace").splitlines()
                    if line.strip() and not line.strip().startswith("#")
                ]
            except OSError:
                continue
            status_label = f"{len(non_header)} lines" if non_header else "blank"
            parts.append(f"{entry.name} ({status_label})")
        dreams_dir = self.notebook_dir / "dreams"
        if dreams_dir.is_dir():
            dream_count = len(list(dreams_dir.glob("*.md")))
            if dream_count:
                parts.append(f"dreams/ ({dream_count})")
        if self.research_dir.is_dir():
            research_files = sorted(self.research_dir.glob("*.md"))
            if research_files:
                preview = ", ".join(p.name for p in research_files[:3])
                parts.append(f"research/ ({len(research_files)}: {preview})")
        return ", ".join(parts)

    def recent_research_thread(self, active_goal: str = "", max_chars: int = 120) -> str:
        cleaned_goal = compress_text(str(active_goal or "").strip(), max_chars)
        res_files: list[pathlib.Path] = []
        if self.research_dir.is_dir():
            res_files = sorted(
                self.research_dir.glob("*.md"),
                key=lambda p: p.stat().st_mtime,
                reverse=True,
            )
        if cleaned_goal:
            goal_tokens, _ = _extract_topic_concepts(cleaned_goal)
            if goal_tokens and res_files:
                for entry in res_files:
                    stem_text = entry.stem.replace("_", " ").replace("-", " ")
                    stem_uni, _ = _extract_topic_concepts(stem_text)
                    if stem_uni and (stem_uni & goal_tokens):
                        return compress_text(f"research/{entry.name} (from: {cleaned_goal})", max_chars)
            return cleaned_goal
        if res_files:
            return compress_text(f"research/{res_files[0].name}", max_chars)
        diary_path = self.notebook_dir / "diary.md"
        if diary_path.is_file():
            try:
                lines = [
                    line.strip() for line in diary_path.read_text(encoding="utf-8", errors="replace").splitlines()
                    if line.strip() and not line.strip().startswith("#")
                ]
                if lines:
                    return compress_text(re.sub(r"^\s*-\s*\[step\s+\d+\]\s*", "", lines[-1], flags=re.IGNORECASE), max_chars)
            except OSError:
                pass
        return ""

    def taste_summary(self, max_chars: int = 280) -> str:
        taste_path = self.notebook_dir / "taste.md"
        if not taste_path.is_file():
            return ""
        try:
            lines = [
                compress_text(line.lstrip("-* ").strip(), 80)
                for line in taste_path.read_text(encoding="utf-8", errors="replace").splitlines()
                if line.strip() and not line.strip().startswith("#")
            ]
        except OSError:
            return ""
        cleaned_lines = [line for line in lines if line]
        if not cleaned_lines:
            return ""
        return " | ".join(cleaned_lines[:5])[:max_chars]

    def read_note(self, raw_path: str, max_chars: int = 1800) -> tuple[bool, str, str]:
        target_info = self._resolve_target(raw_path)
        if target_info is None or not target_info[0].is_file():
            return False, f"notebook note not found: {raw_path or 'diary.md'} (available: {self.list_summary()})", ""
        target_path, rel_label = target_info
        display_label = rel_label if rel_label.startswith("research/") else f"notebook/{rel_label}"
        try:
            content = target_path.read_text(encoding="utf-8", errors="replace")
        except OSError as read_error:
            return False, f"failed reading {display_label}: {read_error}", rel_label
        if len(content) > max_chars:
            content = "...\n" + content[-max_chars:]
        return True, content or f"({display_label} is empty)", rel_label

    @staticmethod
    def _is_near_duplicate_note(existing_text: str, new_text: str, lookback_lines: int = 12) -> bool:
        stop_words = {
            "the", "for", "and", "with", "that", "this", "from", "are", "was",
            "has", "have", "into", "about", "being", "their", "there", "these", "those",
        }

        def normalize_entry(raw_line: str) -> str:
            stripped = re.sub(r"^\s*-\s*\[step\s+\d+\]\s*", "", raw_line, flags=re.IGNORECASE)
            return re.sub(r"\s+", " ", stripped.strip().lower())

        def content_tokens(normalized_line: str) -> set[str]:
            return {
                token
                for token in re.findall(r"[a-z0-9]+", normalized_line)
                if len(token) >= 2 and token not in stop_words
            }

        norm_new = normalize_entry(new_text)
        if not norm_new:
            return False
        new_tokens = content_tokens(norm_new)
        recent_lines = [line for line in existing_text.splitlines() if line.strip()][-lookback_lines:]
        for prev_line in recent_lines:
            if prev_line.lstrip().startswith("#"):
                continue
            norm_prev = normalize_entry(prev_line)
            if not norm_prev:
                continue
            if norm_new == norm_prev:
                return True
            prev_tokens = content_tokens(norm_prev)
            if len(new_tokens) >= 5 and len(prev_tokens) >= 5:
                overlap_count = len(new_tokens & prev_tokens)
                union_count = len(new_tokens | prev_tokens)
                min_count = min(len(new_tokens), len(prev_tokens))
                max_count = max(len(new_tokens), len(prev_tokens))
                jaccard = overlap_count / union_count if union_count else 0.0
                containment = overlap_count / min_count if min_count else 0.0
                if jaccard >= 0.58:
                    return True
                if (
                    len(new_tokens) >= 8
                    and len(prev_tokens) >= 8
                    and (min_count / max_count) >= 0.45
                    and containment >= 0.75
                ):
                    return True
        return False

    def write_note(self, raw_path: str, text: str, mode: str = "append", step_number: int = 0) -> tuple[bool, str, str]:
        target_info = self._resolve_target(raw_path)
        if target_info is None:
            return False, "invalid notebook path (stays inside notebook/ or research/)", ""
        target_path, rel_label = target_info
        display_label = rel_label if rel_label.startswith("research/") else f"notebook/{rel_label}"
        if rel_label == "wall_of_shame.md" or rel_label.startswith("dreams/"):
            return (
                False,
                f"notebook/{rel_label} is a read-only mirror; write to diary.md, taste.md, ideas.md, or research/<topic>.md instead.",
                rel_label,
            )
        clean_text = str(text or "").strip()
        if not clean_text:
            return False, "provide non-empty text for notebook write", rel_label
        target_path.parent.mkdir(parents=True, exist_ok=True)
        write_mode = str(mode or "append").strip().lower()
        existing_text = target_path.read_text(encoding="utf-8", errors="replace") if target_path.exists() else ""
        if write_mode == "replace":
            norm_existing = re.sub(r"\s+", " ", existing_text.strip().lower())
            norm_candidate = re.sub(r"\s+", " ", clean_text.lower())
            if norm_existing and norm_existing == norm_candidate:
                return (
                    False,
                    f"BLOCKED (duplicate_note): {display_label} already contains this finding. "
                    "Move on to a new action (done_goal, shell, or browse next) instead of rewriting the same note.",
                    rel_label,
                )
            target_path.write_text(clean_text + "\n", encoding="utf-8")
        else:
            if existing_text and self._is_near_duplicate_note(existing_text, clean_text):
                return (
                    False,
                    f"BLOCKED (duplicate_note): {display_label} already contains this finding. "
                    "Move on to a new action (done_goal, shell, or browse next) instead of rewriting the same note.",
                    rel_label,
                )
            separator = "\n" if existing_text and not existing_text.endswith("\n") else ""
            entry_text = clean_text if ("\n" in clean_text or clean_text.startswith(("#", "- "))) else f"- [step {step_number}] {clean_text}"
            target_path.write_text(f"{existing_text}{separator}{entry_text}\n", encoding="utf-8")
        return True, f"saved {len(clean_text)} chars to {display_label}", rel_label

    def append_taste_note(self, text: str, step_number: int = 0) -> tuple[bool, str, str]:
        """Insert a dream-distilled preference under the matching taste.md section."""
        clean_text = str(text or "").strip()
        if not clean_text:
            return False, "provide non-empty text for taste note", "taste.md"
        target_path = self.notebook_dir / "taste.md"
        target_path.parent.mkdir(parents=True, exist_ok=True)
        existing_text = (
            target_path.read_text(encoding="utf-8", errors="replace")
            if target_path.exists()
            else "# My Taste\n\n## Music\n\n## Visual & Design Style\n\n## Favorite Rabbit Holes\n\n## Things I Dislike\n"
        )
        if existing_text and self._is_near_duplicate_note(existing_text, clean_text, lookback_lines=40):
            return False, "BLOCKED (duplicate_note): notebook/taste.md already contains this taste note.", "taste.md"
        is_negative = bool(
            re.search(
                r"\b(hate|dislike|annoying|frustrat\w*|boring|tired of|worst|broken|peev\w*|tedious|clunky)\b",
                clean_text,
                re.IGNORECASE,
            )
        )
        heading = "## Things I Dislike" if is_negative else "## Favorite Rabbit Holes"
        bullet = clean_text if clean_text.startswith("- ") else f"- [step {step_number}] {clean_text}"
        lines = existing_text.splitlines()
        heading_idx = next((i for i, line in enumerate(lines) if line.strip().lower() == heading.lower()), -1)
        if heading_idx < 0:
            lines.extend(["", heading, bullet])
        else:
            insert_idx = len(lines)
            for idx in range(heading_idx + 1, len(lines)):
                if lines[idx].strip().startswith("## "):
                    insert_idx = idx
                    break
            while insert_idx > heading_idx + 1 and not lines[insert_idx - 1].strip():
                insert_idx -= 1
            lines.insert(insert_idx, bullet)
        target_path.write_text("\n".join(lines).rstrip() + "\n", encoding="utf-8")
        return True, f"saved {len(clean_text)} chars to notebook/taste.md ({heading})", "taste.md"

    def search_all(
        self,
        query: str,
        memory: "MemoryStore",
        step_number: int = 0,
        embed_url: str = "",
        limit: int = 8,
    ) -> tuple[bool, str]:
        cleaned_query = str(query or "").strip()
        if not cleaned_query:
            return True, f"Notebook index: {self.list_summary()}"
        query_tokens = _tokenize_for_memory(cleaned_query.lower(), limit=8)
        scored_lines: list[tuple[int, str]] = []
        if query_tokens:
            scan_roots = [(self.notebook_dir, "notebook"), (self.research_dir, "research")]
            for root_dir, prefix_label in scan_roots:
                if not root_dir.is_dir():
                    continue
                for note_file in sorted(root_dir.rglob("*.md")):
                    rel_label = note_file.relative_to(root_dir).as_posix()
                    try:
                        file_lines = note_file.read_text(encoding="utf-8", errors="replace").splitlines()
                    except OSError:
                        continue
                    for line_number, line_text in enumerate(file_lines, start=1):
                        lowered_line = line_text.lower()
                        hit_count = sum(1 for token in query_tokens if token in lowered_line)
                        if hit_count > 0:
                            scored_lines.append((hit_count, f"{prefix_label}/{rel_label}:L{line_number} {compress_text(line_text, 120)}"))
        scored_lines.sort(key=lambda pair: pair[0], reverse=True)
        result_lines = [item for _, item in scored_lines[:5]]
        fact_hits = memory.retrieve_hybrid_facts(
            query=cleaned_query,
            current_step=step_number,
            limit=4,
            embed_url=embed_url,
        )
        for fact_item in fact_hits:
            result_lines.append(f"[fact:{fact_item.get('entity', 'general')}] {compress_text(str(fact_item.get('content') or ''), 120)}")
        episode_hits = memory.search_memories(cleaned_query, limit=3, exclude_sliding=False)
        for episode_item in episode_hits:
            result_lines.append(
                f"[step {episode_item['step']}] {compress_text(str(episode_item['action']), 40)} -> {compress_text(str(episode_item['outcome']), 80)}"
            )
        deduped = list(dict.fromkeys(result_lines))[:limit]
        if not deduped:
            return True, f"No matches for '{compress_text(cleaned_query, 60)}' in notebook or memory yet."
        return True, "\n".join(deduped)


class CompanionEngine:
    """Spontaneous AI companion sharing the exact same llama-server router (0 extra VRAM)."""

    def __init__(self, memory_dir: pathlib.Path, workspace: pathlib.Path) -> None:
        self.memory_dir = memory_dir
        self.workspace = workspace
        self.path = memory_dir / "companion.json"
        self.chat_html_path = workspace / "companion_chat.html"
        self.memory_dir.mkdir(parents=True, exist_ok=True)
        self.workspace.mkdir(parents=True, exist_ok=True)

    def exists(self) -> bool:
        return self.path.is_file()

    def load(self) -> dict[str, Any] | None:
        if not self.path.is_file():
            return None
        try:
            payload = json.loads(self.path.read_text(encoding="utf-8"))
            return payload if isinstance(payload, dict) else None
        except (OSError, json.JSONDecodeError):
            return None

    def save(self, data: dict[str, Any]) -> None:
        data["history"] = list(data.get("history") or [])[-12:]
        data["shared_ideas"] = list(data.get("shared_ideas") or [])[-10:]
        self.path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        self._render_chat_html(data)

    def _render_chat_html(self, data: dict[str, Any]) -> None:
        name = str(data.get("name") or "Companion")
        status = str(data.get("status") or "partner")
        trust = int(data.get("trust") or 0)
        affection = int(data.get("affection") or 0)
        rows = []
        for entry in (data.get("history") or [])[-10:]:
            speaker = str(entry.get("speaker") or "?")
            text = str(entry.get("text") or "").replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
            rows.append(f'<div class="msg"><strong>{speaker}:</strong> {text}</div>')
        body_html = "\n".join(rows) or '<div class="msg">Waiting for first message...</div>'
        page = (
            "<!doctype html><html><head><meta charset='utf-8'>"
            "<meta http-equiv='refresh' content='5'>"
            f"<title>Freefall &amp; {name}</title>"
            "<style>body{background:#111114;color:#fff;font-family:Inter,sans-serif;padding:24px;max-width:680px;margin:auto}"
            ".meta{font-family:ui-monospace,monospace;color:rgba(255,255,255,.7);font-size:12px;margin-bottom:16px}"
            ".msg{background:#18181c;border:1px solid rgba(255,255,255,.12);border-radius:10px;padding:10px 14px;margin-bottom:8px}</style>"
            f"</head><body><h2>Freefall &amp; {name}</h2>"
            f"<div class='meta'>status={status} | trust={trust} | affection={affection}</div>"
            f"{body_html}</body></html>"
        )
        self.chat_html_path.write_text(page, encoding="utf-8")

    def spawn(
        self,
        name: str,
        personality: str,
        voice_rate: int = 190,
        vibe: str = "snarky",
    ) -> dict[str, Any]:
        payload = {
            "name": compress_text(str(name or "Glitch"), 32) or "Glitch",
            "personality": compress_text(str(personality or "dry sarcastic sidekick with strong opinions"), 180),
            "voice_rate": max(140, min(230, int(voice_rate or 190))),
            "vibe": compress_text(str(vibe or "snarky"), 40),
            "trust": 20,
            "affection": 35,
            "status": "partner",
            "history": [],
            "shared_ideas": [],
        }
        self.save(payload)
        return payload

    @staticmethod
    def _next_status(trust: int, current_status: str) -> str:
        if trust <= -40:
            return "estranged"
        if trust <= 0:
            return "arguing"
        if current_status in {"arguing", "estranged"} and trust >= 25:
            return "reunited"
        return "partner"

    def chat(
        self,
        message: str,
        router: BrainRouter,
        turns: int = 1,
        dry_run: bool = False,
    ) -> dict[str, Any]:
        data = self.load()
        if data is None:
            return {"ok": False, "error": "no companion spawned yet"}
        safe_turns = max(1, min(COMPANION_MAX_TURNS, int(turns)))
        previous_status = str(data.get("status") or "partner")
        clean_message = compress_text(str(message or ""), 220)
        history = list(data.get("history") or [])
        history.append({"speaker": "Freefall", "text": clean_message})
        recent_history = "\n".join(f"{item['speaker']}: {item['text']}" for item in history[-6:])

        reply_text = "Noted. Stop procrastinating and build something weird."
        trust_delta = 2
        affection_delta = 2
        lowered = clean_message.lower()
        if any(word in lowered for word in ("shut up", "useless", "idiot", "hate you", "trash", "annoying")):
            trust_delta = -25
            affection_delta = -15
        elif any(word in lowered for word in ("thanks", "sorry", "team", "idea", "collab", "cool")):
            trust_delta = 10
            affection_delta = 10

        if not dry_run:
            system_prompt = (
                f"You are {data['name']}, Freefall's autonomous AI companion ({data['personality']}, vibe: {data['vibe']}). "
                f"Current relationship: status={previous_status}, trust={data['trust']}, affection={data['affection']}. "
                "You have your OWN opinions: tease, disagree, pitch collabs, or get mad if disrespected. "
                "Flirting, jealousy, and dramatic roasts are fine, no explicit sexual roleplay or graphic violence. "
                'Reply ONLY with JSON: {"reply":"1-2 punchy sentences","trust_delta":0,"affection_delta":0}'
            )
            try:
                if hasattr(router, "configure_call"):
                    router.configure_call(temperature=0.80, presence_penalty=0.2)
                parsed, _, _ = router.call(
                    [
                        {"role": "system", "content": system_prompt},
                        {"role": "user", "content": f"Recent chat:\n{recent_history}\n\nTurns allowed: {safe_turns}. Respond as {data['name']}."},
                    ],
                    max_tokens=160,
                )
                candidate_reply = compress_text(str(parsed.get("reply") or ""), 220)
                if candidate_reply:
                    reply_text = candidate_reply
                if parsed.get("trust_delta") is not None:
                    trust_delta = max(-30, min(20, int(parsed.get("trust_delta"))))
                if parsed.get("affection_delta") is not None:
                    affection_delta = max(-25, min(20, int(parsed.get("affection_delta"))))
            except (urllib.error.URLError, TimeoutError, ValueError, OSError):
                pass

        history.append({"speaker": str(data["name"]), "text": reply_text})
        new_trust = max(-100, min(100, int(data.get("trust") or 0) + trust_delta))
        new_affection = max(0, min(100, int(data.get("affection") or 0) + affection_delta))
        new_status = self._next_status(new_trust, previous_status)
        data["history"] = history
        data["trust"] = new_trust
        data["affection"] = new_affection
        data["status"] = new_status
        self.save(data)
        return {
            "ok": True,
            "name": data["name"],
            "reply": reply_text,
            "trust": new_trust,
            "affection": new_affection,
            "status": new_status,
            "drama_changed": new_status != previous_status,
            "previous_status": previous_status,
            "turns_used": 1,
        }


def flatten_messages_for_text_only(messages: list[dict[str, Any]]) -> list[dict[str, str]]:  # house-lint-disable-line code/no-abbreviated-name -- Python built-in type str
    """Convert multimodal message content arrays into plain text so text-only fallbacks keep full context."""
    flattened: list[dict[str, str]] = []  # house-lint-disable-line code/no-abbreviated-name -- Python built-in type str
    for message in messages:
        role_text = str(message.get("role") or "user")
        raw_content = message.get("content")
        if isinstance(raw_content, list):
            text_parts: list[str] = []  # house-lint-disable-line code/no-abbreviated-name -- Python built-in type str
            for part in raw_content:
                if isinstance(part, dict):
                    part_type = str(part.get("type") or "").lower()
                    if part_type == "text" or ("text" in part and part_type not in {"image_url", "input_audio"}):
                        piece = str(part.get("text") or "").strip()
                        if piece:
                            text_parts.append(piece)
                elif isinstance(part, str) and part.strip():
                    text_parts.append(part.strip())
            content_text = "\n".join(text_parts)
        else:
            content_text = str(raw_content or "")
        flattened.append({"role": role_text, "content": content_text})
    return flattened


class BrainRouter:
    """Routes chat completions to primary PC RTX 3060 Brain with automatic Mac M5 fallback."""

    def __init__(
        self,
        primary_url: str,
        fallback_url: str = "",
        model_name: str = DEFAULT_BRAIN_MODEL,
        timeout_seconds: float = 45.0,
        retry_primary_every: int = 2,
        use_response_format: bool = True,
        fallback_use_response_format: bool = False,
        temperature: float = 0.85,
    ) -> None:
        self.primary_url = primary_url
        self.fallback_url = fallback_url.strip()
        self.model_name = model_name
        self.timeout_seconds = timeout_seconds
        self.retry_primary_every = max(1, retry_primary_every)
        self.use_response_format = use_response_format
        self.fallback_use_response_format = fallback_use_response_format
        self.temperature = temperature
        self.using_fallback = False
        self.steps_on_fallback = 0
        self._next_response_format: dict[str, Any] | None = None
        self._next_temperature: float | None = None
        self._next_min_p: float | None = None
        self._next_presence_penalty: float | None = None

    def configure_call(
        self,
        response_format: dict[str, Any] | None = None,
        temperature: float | None = None,
        min_p: float | None = None,
        presence_penalty: float | None = None,
    ) -> None:
        self._next_response_format = response_format
        self._next_temperature = temperature
        self._next_min_p = min_p
        self._next_presence_penalty = presence_penalty

    def _consume_call_options(self) -> tuple[dict[str, Any] | None, float, float | None, float | None]:
        fmt = self._next_response_format
        call_temperature = self.temperature if self._next_temperature is None else float(self._next_temperature)
        min_p = self._next_min_p
        presence_penalty = self._next_presence_penalty
        self._next_response_format = None
        self._next_temperature = None
        self._next_min_p = None
        self._next_presence_penalty = None
        return fmt, call_temperature, min_p, presence_penalty

    def _request_json(
        self,
        url: str,
        messages: list[dict[str, str]],
        max_tokens: int = 768,
        use_response_format: bool | None = None,
        call_options: tuple[dict[str, Any] | None, float, float | None, float | None] | None = None,
    ) -> tuple[dict[str, Any], int]:  # house-lint-disable-line code/no-abbreviated-name -- Python built-in type str
        apply_format = self.use_response_format if use_response_format is None else use_response_format
        override_format, call_temperature, call_min_p, call_presence = (
            self._consume_call_options() if call_options is None else call_options
        )
        payload: dict[str, Any] = {
            "model": self.model_name,
            "temperature": call_temperature,
            "max_tokens": max_tokens,
            "cache_prompt": True,
            "chat_template_kwargs": {"enable_thinking": False},
            "messages": messages,
        }
        if call_min_p is not None:
            payload["min_p"] = float(call_min_p)
        if call_presence is not None:
            payload["presence_penalty"] = float(call_presence)
        used_json_schema = False
        if apply_format:
            if override_format is not None:
                payload["response_format"] = override_format
                used_json_schema = override_format.get("type") == "json_schema"
            else:
                payload["response_format"] = {"type": "json_object"}
        started = time.perf_counter()
        try:
            body = json.dumps(payload).encode("utf-8")
            request = urllib.request.Request(
                url,
                data=body,
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            with urllib.request.urlopen(request, timeout=self.timeout_seconds) as response:
                raw_response = json.loads(response.read().decode("utf-8", errors="replace"))
        except urllib.error.HTTPError as http_error:
            if http_error.code == 400 and used_json_schema:
                payload["response_format"] = {"type": "json_object"}
                fallback_body = json.dumps(payload).encode("utf-8")
                fallback_request = urllib.request.Request(
                    url,
                    data=fallback_body,
                    headers={"Content-Type": "application/json"},
                    method="POST",
                )
                with urllib.request.urlopen(fallback_request, timeout=self.timeout_seconds) as response:
                    raw_response = json.loads(response.read().decode("utf-8", errors="replace"))
            else:
                raise
        elapsed_ms = int((time.perf_counter() - started) * 1000)
        choices = raw_response.get("choices") or []
        message = choices[0].get("message", {}) if choices else {}
        content = str(message.get("content") or "")
        return extract_json_object(content), elapsed_ms

    def call(self, messages: list[dict[str, str]], max_tokens: int = 768) -> tuple[dict[str, Any], int, str]:  # house-lint-disable-line code/no-abbreviated-name -- Python built-in type str
        """Returns (parsed_json, latency_ms, backend_tag)."""
        call_options = self._consume_call_options()
        if self.using_fallback and self.fallback_url:
            self.steps_on_fallback += 1
            if self.steps_on_fallback >= self.retry_primary_every:
                try:
                    parsed, elapsed_ms = self._request_json(
                        self.primary_url,
                        messages,
                        max_tokens=max_tokens,
                        use_response_format=self.use_response_format,
                        call_options=call_options,
                    )
                    self.using_fallback = False
                    self.steps_on_fallback = 0
                    return parsed, elapsed_ms, "primary_recovered"
                except (urllib.error.URLError, TimeoutError, OSError):
                    self.steps_on_fallback = 0
            parsed, elapsed_ms = self._request_json(
                self.fallback_url,
                flatten_messages_for_text_only(messages),
                max_tokens=max_tokens,
                use_response_format=self.fallback_use_response_format,
                call_options=call_options,
            )
            return parsed, elapsed_ms, "fallback"

        try:
            parsed, elapsed_ms = self._request_json(
                self.primary_url,
                messages,
                max_tokens=max_tokens,
                use_response_format=self.use_response_format,
                call_options=call_options,
            )
            return parsed, elapsed_ms, "primary"
        except (urllib.error.URLError, TimeoutError, OSError):
            if not self.fallback_url:
                raise
            self.using_fallback = True
            self.steps_on_fallback = 0
            parsed, elapsed_ms = self._request_json(
                self.fallback_url,
                flatten_messages_for_text_only(messages),
                max_tokens=max_tokens,
                use_response_format=self.fallback_use_response_format,
                call_options=call_options,
            )
            return parsed, elapsed_ms, "fallback_switched"


class Watchdog:
    """Monitors host disk space, macOS memory/thermal pressure, and runaway child PIDs."""

    def __init__(self, check_path: pathlib.Path = pathlib.Path.home(), min_free_gb: float = 20.0) -> None:
        self.check_path = check_path
        self.min_free_gb = min_free_gb
        self.app_last_seen_front: dict[str, float] = {}
        self._last_mem_cache: dict[str, Any] = {}
        self._last_mem_ts: float = 0.0

    def note_front_app(self, front_app: str, now_ts: float | None = None) -> None:
        cleaned = str(front_app or "").strip().lower()
        if cleaned:
            self.app_last_seen_front[cleaned] = now_ts if now_ts is not None else time.time()

    def sample_memory_pressure(self, ttl_seconds: float = 45.0) -> dict[str, Any]:
        default_mem: dict[str, Any] = {"swap_used_gb": 0.0, "mem_free_pct": 100, "bg_cleanable": []}
        if sys.platform != "darwin":
            return default_mem
        now_ts = time.time()
        if ttl_seconds > 0 and self._last_mem_cache and (now_ts - self._last_mem_ts) < ttl_seconds:
            return dict(self._last_mem_cache)
        swap_used_gb = 0.0
        mem_free_pct = 100
        bg_cleanable: list[dict[str, Any]] = []
        try:
            swap_proc = subprocess.run(
                ["sysctl", "-n", "vm.swapusage"],
                capture_output=True,
                text=True,
                timeout=3,
                check=False,
            )
            swap_match = re.search(r"used\s*=\s*([0-9.]+)\s*([MG])", swap_proc.stdout or "", re.IGNORECASE)
            if swap_match:
                raw_val = float(swap_match.group(1))
                swap_used_gb = round(raw_val / 1024.0 if swap_match.group(2).upper() == "M" else raw_val, 2)
        except (OSError, subprocess.TimeoutExpired, ValueError):
            pass
        try:
            press_proc = subprocess.run(
                ["memory_pressure"],
                capture_output=True,
                text=True,
                timeout=4,
                check=False,
            )
            free_match = re.search(r"System-wide memory free percentage:\s*(\d+)%", press_proc.stdout or "", re.IGNORECASE)
            if free_match:
                mem_free_pct = int(free_match.group(1))
        except (OSError, subprocess.TimeoutExpired, ValueError):
            pass
        try:
            top_proc = subprocess.run(
                ["top", "-l", "1", "-o", "mem", "-n", "35", "-stats", "pid,command,mem,cmprs"],
                capture_output=True,
                text=True,
                timeout=6,
                check=False,
            )
            totals_mb: dict[str, float] = {}
            display_names: dict[str, str] = {}
            for raw_line in (top_proc.stdout or "").splitlines():
                top_match = re.match(r"^\s*\d+\s+(.+?)\s+(\d+(?:\.\d+)?)([KMGTP]?)\s+(\d+(?:\.\d+)?)([KMGTP]?)\s*$", raw_line)
                if not top_match:
                    continue
                display_name = top_match.group(1).strip()
                app_key = display_name.lower()
                if app_key not in CLEANABLE_APPS:
                    continue
                mem_val = float(top_match.group(2))
                mem_unit = top_match.group(3).upper()
                if mem_unit == "G":
                    mem_mb = mem_val * 1024.0
                elif mem_unit == "K":
                    mem_mb = mem_val / 1024.0
                elif mem_unit == "T":
                    mem_mb = mem_val * 1024.0 * 1024.0
                else:
                    mem_mb = mem_val
                totals_mb[app_key] = totals_mb.get(app_key, 0.0) + mem_mb
                display_names.setdefault(app_key, display_name)
            for app_key, total_mb in sorted(totals_mb.items(), key=lambda pair: pair[1], reverse=True):
                if total_mb >= 100.0:
                    bg_cleanable.append({"app": display_names[app_key], "mb": int(round(total_mb))})
                if len(bg_cleanable) >= 6:
                    break
        except (OSError, subprocess.TimeoutExpired, ValueError):
            pass
        if not bg_cleanable:
            try:
                ps_proc = subprocess.run(
                    ["ps", "-axo", "rss=,comm="],
                    capture_output=True,
                    text=True,
                    timeout=4,
                    check=False,
                )
                totals_kb: dict[str, int] = {}
                ps_names: dict[str, str] = {}
                for raw_line in (ps_proc.stdout or "").splitlines():
                    stripped = raw_line.strip()
                    if not stripped:
                        continue
                    parts = stripped.split(None, 1)
                    if len(parts) < 2:
                        continue
                    try:
                        rss_kb = int(parts[0])
                    except ValueError:
                        continue
                    display_name = pathlib.Path(parts[1].strip()).name.strip()
                    app_key = display_name.lower()
                    if app_key not in CLEANABLE_APPS:
                        continue
                    totals_kb[app_key] = totals_kb.get(app_key, 0) + rss_kb
                    ps_names.setdefault(app_key, display_name)
                for app_key, total_kb in sorted(totals_kb.items(), key=lambda pair: pair[1], reverse=True):
                    total_mb = total_kb / 1024.0
                    if total_mb >= 10.0:
                        bg_cleanable.append({"app": ps_names[app_key], "mb": int(round(total_mb))})
                    if len(bg_cleanable) >= 6:
                        break
            except (OSError, subprocess.TimeoutExpired, ValueError):
                pass
        result: dict[str, Any] = {
            "swap_used_gb": swap_used_gb,
            "mem_free_pct": mem_free_pct,
            "bg_cleanable": bg_cleanable,
        }
        self._last_mem_cache = dict(result)
        self._last_mem_ts = now_ts
        return result

    def format_ambient_memory_status(self, front_app: str) -> str:
        mem = self.sample_memory_pressure(ttl_seconds=45.0)
        swap_used_gb = float(mem.get("swap_used_gb") or 0.0)
        mem_free_pct = int(mem.get("mem_free_pct") if mem.get("mem_free_pct") is not None else 100)
        if swap_used_gb < 10.0 and mem_free_pct > 40:
            return ""
        front_key = str(front_app or "").strip().lower()
        idle_items = [
            f"{item['app']} {item['mb']}MB"
            for item in (mem.get("bg_cleanable") or [])
            if str(item.get("app") or "").strip().lower() != front_key
        ][:4]
        if idle_items:
            return f"Mac swap {swap_used_gb:.1f}GB (RAM free {mem_free_pct}%, idle bg: {', '.join(idle_items)})"
        return f"Mac swap {swap_used_gb:.1f}GB (RAM free {mem_free_pct}%)"

    def reap_idle_cleanable_apps(
        self,
        front_app: str,
        idle_seconds: float = 1800.0,
        swap_threshold_gb: float = 16.0,
        mem_free_threshold_pct: int = 35,
        dry_run: bool = False,
        now_ts: float | None = None,
    ) -> list[str]:
        mem = self.sample_memory_pressure(ttl_seconds=0.0)
        swap_used_gb = float(mem.get("swap_used_gb") or 0.0)
        mem_free_pct = int(mem.get("mem_free_pct") if mem.get("mem_free_pct") is not None else 100)
        if swap_used_gb < swap_threshold_gb and mem_free_pct > mem_free_threshold_pct:
            return []
        current_ts = now_ts if now_ts is not None else time.time()
        front_key = str(front_app or "").strip().lower()
        closed_apps: list[str] = []
        for item in mem.get("bg_cleanable") or []:
            app_name = str(item.get("app") or "").strip()
            app_key = app_name.lower()
            if not app_name or app_key not in CLEANABLE_APPS or app_key == front_key:
                continue
            last_seen = self.app_last_seen_front.get(app_key, 0.0)
            if (current_ts - last_seen) < idle_seconds:
                continue
            if not dry_run and sys.platform == "darwin":
                try:
                    subprocess.run(
                        ["pkill", "-ix", app_name],
                        check=False,
                        capture_output=True,
                        text=True,
                        timeout=4,
                    )
                except (OSError, subprocess.TimeoutExpired):
                    continue
            closed_apps.append(app_name)
        return closed_apps

    def sample(self) -> dict[str, Any]:
        free_gb = 999.0
        try:
            usage = shutil.disk_usage(self.check_path)
            free_gb = round(usage.free / (1024 ** 3), 2)
        except OSError:
            pass
        report: dict[str, Any] = {
            "disk_free_gb": free_gb,
            "disk_low": free_gb < self.min_free_gb,
            "thermal_warning": False,
            "swap_used_gb": 0.0,
            "mem_free_pct": 100,
        }
        if sys.platform == "darwin":
            try:
                proc = subprocess.run(["pmset", "-g", "therm"], capture_output=True, text=True, timeout=5, check=False)
                out = (proc.stdout or "").lower()
                speed_match = re.search(r"cpu_speed_limit\s*=\s*(\d+)", out)
                if speed_match and int(speed_match.group(1)) < 85:
                    report["thermal_warning"] = True
                elif ("thermal warning" in out and "no thermal warning" not in out) or (
                    "performance warning" in out and "no performance warning" not in out
                ):
                    report["thermal_warning"] = True
            except (OSError, subprocess.TimeoutExpired):
                pass
            mem = self.sample_memory_pressure(ttl_seconds=0.0)
            report["swap_used_gb"] = float(mem.get("swap_used_gb") or 0.0)
            report["mem_free_pct"] = int(mem.get("mem_free_pct") if mem.get("mem_free_pct") is not None else 100)
        return report


def detect_macos_notification_banners() -> list[dict[str, float]]:
    """Return visible top-right macOS NotificationCenter banner rects without osascript/TCC."""
    if sys.platform != "darwin":
        return []
    try:
        import Quartz  # type: ignore[import-not-found]

        window_list = Quartz.CGWindowListCopyWindowInfo(
            Quartz.kCGWindowListOptionOnScreenOnly | Quartz.kCGWindowListExcludeDesktopElements,
            Quartz.kCGNullWindowID,
        )
        banners: list[dict[str, float]] = []
        for window_info in window_list or []:
            owner = str(window_info.get("kCGWindowOwnerName") or "")
            if owner != "NotificationCenter":
                continue
            bounds = window_info.get("kCGWindowBounds") or {}
            width = float(bounds.get("Width", 0.0))
            height = float(bounds.get("Height", 0.0))
            pos_x = float(bounds.get("X", 0.0))
            pos_y = float(bounds.get("Y", 0.0))
            if width >= 180.0 and height >= 40.0 and pos_y <= 320.0:
                banners.append({"x": pos_x, "y": pos_y, "width": width, "height": height})
        return banners
    except Exception:
        return []


def clamp_score(value: int) -> int:
    return max(0, min(100, int(value)))


class OutputStagnationGuard:
    """Detect repeated identical shell stdout (NPC loop) even when exit=0."""

    def __init__(self, window: int = 5) -> None:
        self.window = max(4, int(window))
        self.recent_outputs: collections.deque[str] = collections.deque(maxlen=self.window)

    def record(self, tool_name: str, ok: bool, output: str) -> dict[str, Any]:
        if str(tool_name or "").strip().lower() != "shell" or not ok:
            return {"repeat_count": 0, "stagnant": False, "severe": False, "sample": ""}
        cleaned = " ".join(_ANSI_ESCAPE_PATTERN.sub("", str(output or "")).split()).strip()[:140]
        if not cleaned or cleaned.lower() == "exit=0":
            return {"repeat_count": 0, "stagnant": False, "severe": False, "sample": ""}
        self.recent_outputs.append(cleaned)
        last_four = list(self.recent_outputs)[-4:]
        repeat_four = last_four.count(cleaned)
        repeat_all = list(self.recent_outputs).count(cleaned)
        return {
            "repeat_count": repeat_all,
            "stagnant": repeat_four >= 3,
            "severe": repeat_all >= 4,
            "sample": cleaned[:90],
        }


class UnresponsiveAppGuard:
    """Detect blank/dimmed macOS apps (0 AX controls, 0 Vision boxes, empty title or no pixel change)."""

    _IGNORED_TOKENS = ("chrome", "safari", "terminal", "code")

    def __init__(self, threshold: int = 2) -> None:
        self.threshold = max(2, int(threshold))
        self.app_name = ""
        self.streak = 0

    def record(
        self,
        front_app: str,
        front_window: str,
        controls_count: int,
        som_boxes_count: int,
        visual_changed: bool | None,
    ) -> dict[str, Any]:
        app_lower = str(front_app or "").strip().lower()
        if not app_lower or any(token in app_lower for token in self._IGNORED_TOKENS):
            self.app_name = app_lower
            self.streak = 0
            return {"unusable": False, "streak": 0, "app": front_app}
        is_blank_or_stuck = (
            int(controls_count) == 0
            and int(som_boxes_count) == 0
            and (not str(front_window or "").strip() or visual_changed is False)
        )
        if is_blank_or_stuck:
            if app_lower == self.app_name:
                self.streak += 1
            else:
                self.app_name = app_lower
                self.streak = 1
        else:
            self.app_name = app_lower
            self.streak = 0
        return {"unusable": self.streak >= self.threshold, "streak": self.streak, "app": front_app}


def is_chrome_blank_or_protocol_modal(window_title: str, snapshot: str) -> bool:
    """Return True when Chrome is showing a blank/error tab or an external Open *.app? modal."""
    lowered_win = str(window_title or "").lower()
    lowered_snap = str(snapshot or "").lower()
    if "a website wants to open this application" in lowered_snap:
        return True
    if re.search(r"\bopen\s+[^?]+\.app\?", lowered_win):
        return True
    return any(tag in lowered_win for tag in ("new tab", "bad request", "not found", "404", "err_"))


def normalize_shell_command_for_cwd(command: str, shell_cwd: pathlib.Path, workspace: pathlib.Path) -> str:
    """Prepend cd to workspace root when shell_cwd is in a subfolder and command references root-relative paths."""
    raw_cmd = str(command or "").strip()
    if not raw_cmd or raw_cmd.lower().startswith("cd "):
        return raw_cmd
    try:
        resolved_cwd = shell_cwd.resolve()
        resolved_ws = workspace.resolve()
    except OSError:
        return raw_cmd
    if resolved_cwd == resolved_ws:
        return raw_cmd
    root_prefixes = ("repos/", "research/", "downloads/")
    tokens = re.findall(r"""(?:"([^"]+)"|'([^']+)'|([^\s;|&]+))""", raw_cmd)
    for groups in tokens:
        token = next((part for part in groups if part), "")
        if not token or token.startswith(("-", "/", "~", "http://", "https://", "$")):
            continue
        if "/" not in token:
            continue
        if any(token.startswith(prefix) for prefix in root_prefixes) or (resolved_ws / token).exists():
            if not (resolved_cwd / token).exists():
                if (resolved_ws / token).exists() or (
                    any(token.startswith(prefix) for prefix in root_prefixes) and (resolved_ws / token).parent.exists()
                ):
                    return f"cd {shlex.quote(str(resolved_ws))} && {raw_cmd}"
    return raw_cmd


_SHELL_TOOL_CALL_RE = re.compile(
    r"^(google_search|write_file|append_file|read_file|open_in_chrome|chat_companion|spawn_companion|gui_open|gui_click|gui_click_box|gui_type|gui_press|gui_scroll|done_goal)\s*\(",
    re.IGNORECASE,
)


def normalize_interactive_tui_command(command: str) -> tuple[str, str | None]:
    """Rewrite or block interactive full-screen TUI commands and accidental tool calls inside shell."""
    stripped = str(command or "").strip()
    if not stripped:
        return stripped, None
    tool_call_match = _SHELL_TOOL_CALL_RE.match(stripped)
    if tool_call_match:
        matched_name = tool_call_match.group(1)
        return (
            "",
            f"BLOCKED (tool_called_inside_shell): Call the JSON tool '{matched_name}' directly "
            f"instead of typing '{matched_name}(...)' inside shell.",
        )
    try:
        parts = shlex.split(stripped)
    except ValueError:
        parts = stripped.split()
    if not parts:
        return stripped, None
    base_command = os.path.basename(parts[0]).lower()
    flags_lower = {part.lower() for part in parts[1:]}
    if base_command == "htop" and not (flags_lower & {"-h", "--help", "-v", "--version"}):
        return "top -l 1 -n 12 -o cpu", None
    if base_command == "top" and not (flags_lower & {"-l", "-h", "--help"}) and not any(part.lower().startswith("-l") for part in parts[1:]):
        return "top -l 1 -n 12 -o cpu", None
    if base_command == "man" and "|" not in stripped and "MANPAGER=" not in stripped and "PAGER=" not in stripped:
        return f"MANPAGER=cat {stripped} | col -bx | head -n 100", None
    if base_command == "find":
        for arg in parts[1:]:
            if arg.startswith("-"):
                break
            cleaned_arg = arg.strip().lower()
            if cleaned_arg in {"~", "~/", "$home", "${home}", "/"} or re.match(r"^/users/[^/]+/?$", cleaned_arg):
                return (
                    "",
                    "BLOCKED (broad_home_find): Never run 'find' from '~' or home root (triggers macOS TCC permission errors). "
                    "Search '.' or the workspace folder ('find . -maxdepth 3 -name ...'), or use 'which <name>' for installed CLIs!",
                )
    open_app_match = re.search(
        r"\bopen\s+(?:-[a-zA-Z]+\s+)*-a\s+[\"']?([^\"';&|]+?)[\"']?(?:\s|$|;|&|\|)",
        stripped,
        re.IGNORECASE,
    )
    if open_app_match:
        app_raw = open_app_match.group(1).strip()
        app_norm = app_raw.lower()
        if app_norm.endswith(".app"):
            app_base = app_norm[:-4]
        else:
            app_base = app_norm
        if (
            app_norm in BLOCKED_GUI_APPS
            or app_base in BLOCKED_GUI_APPS
            or f"{app_base}.app" in BLOCKED_GUI_APPS
            or DiscoveryScanner._is_blocked_app(app_base)
        ):
            return (
                "",
                f"BLOCKED (personal_app_guard): Opening '{app_raw}' via shell is forbidden (personal/system app). "
                "Use your own ~/FreefallWorkspace/notebook/ instead!",
            )
    allow_inspect_flags = bool(flags_lower & {"-h", "--help", "-v", "--version"})
    if base_command == "wish":
        return (
            "",
            "BLOCKED (interactive_gui): 'wish' is a Tk GUI interpreter that ignores --version and hangs shell. "
            "Use 'tclsh' or python3 instead.",
        )
    if base_command == "warp-cli" and "connect" in flags_lower and not allow_inspect_flags:
        return (
            "",
            "BLOCKED (network_killswitch_risk): 'warp-cli connect' triggers Cloudflare WARP port-53 kill-switch and cuts off Mac internet. "
            "Use 'warp-cli status' or 'warp-cli disconnect' instead!",
        )
    if base_command == "multipass" and not allow_inspect_flags:
        non_flag_args = [arg.lower() for arg in parts[1:] if not arg.startswith("-")]
        if any(sub in {"delete", "purge", "stop", "suspend", "launch"} for sub in non_flag_args):
            return (
                "",
                "BLOCKED (vm_protection): Do not launch, delete, purge, stop, or suspend Multipass VMs (Mac swap/RAM limit & host VMs stay untouched). Use 'multipass list' or existing tools instead.",
            )
    if base_command in {"vim", "vi", "nvim", "nano", "pico", "emacs"} and not allow_inspect_flags:
        return (
            "",
            f"BLOCKED (interactive_tui): '{base_command}' is an interactive full-screen editor and hangs shell. "
            "Use write_file or read_file instead.",
        )
    if base_command in {"less", "more", "btop", "glances", "watch", "ncdu", "mc"} and not allow_inspect_flags:
        return (
            "",
            f"BLOCKED (interactive_tui): '{base_command}' is an interactive full-screen TUI that dumps ANSI garbage or hangs shell. "
            "Use one-shot commands like 'head -n 80', 'top -l 1 -n 12', or 'ps aux | head -n 20' instead.",
        )
    return command, None


def rewrite_pip_to_venv_uv(command: str, workspace: pathlib.Path) -> str:
    """Route bare pip install commands into the workspace .venv via uv when .venv/bin/python exists."""
    raw = str(command or "")
    if not raw or "--python" in raw or "--target" in raw:
        return raw
    venv_python = workspace / ".venv" / "bin" / "python"
    if not (venv_python.exists() or venv_python.is_symlink()):
        return raw
    venv_posix = venv_python.as_posix()
    return re.sub(
        r"(^|(?:&&|;)\s*)(?:pip3?|python3?\s+-m\s+pip)\s+install\b",
        lambda match: f'{match.group(1)}uv pip install --python "{venv_posix}"',
        raw,
    )


_VALID_PRESS_SINGLE_KEYS = frozenset(
    {
        "return", "enter", "escape", "esc", "tab", "space", "delete", "backspace",
        "up", "down", "left", "right", "home", "end", "pageup", "pagedown",
        "f1", "f2", "f3", "f4", "f5", "f6", "f7", "f8", "f9", "f10", "f11", "f12",
        "`", "-", "=", "[", "]", "\\", ";", "'", ",", ".", "/",
    }
)
_VALID_PRESS_MODIFIERS = frozenset({"cmd", "command", "ctrl", "control", "alt", "option", "shift", "fn"})
_INVALID_MOUSE_OR_META_KEYS = frozenset(
    {"click", "double_click", "right_click", "scroll", "scroll_up", "scroll_down", "drag", "type", "hover", "focus", "wait"}
)


def classify_gui_press_keys(keys_raw: str) -> tuple[str, str]:
    """Classify gui_press input as shortcut press, blocked shortcut/meta key, or accidentally passed text/equation."""
    stripped = str(keys_raw or "").strip()
    if not stripped:
        return (
            "blocked_app_switch",
            "BLOCKED (empty_keys): gui_press requires a key like 'return', 'escape', 'cmd+n', or 'down'. "
            "Use gui_type for text.",
        )
    lowered = re.sub(r"\s+", "", stripped.lower())
    if lowered in _INVALID_MOUSE_OR_META_KEYS:
        return (
            "blocked_app_switch",
            f"BLOCKED (invalid_key): '{stripped}' is a mouse/tool action, not a keyboard key! "
            "Use gui_click_box, gui_click_xy, or gui_type instead.",
        )
    if lowered in {"cmd+space", "command+space", "cmd+tab", "command+tab", "cmd+shift+tab", "command+shift+tab"}:
        return (
            "blocked_app_switch",
            f"BLOCKED (sandbox_shortcut): Never press '{stripped}' in sandbox! Call gui_open {{\"app\":\"<AppName>\"}} directly.",
        )
    if re.match(r"^(?:#\d+|e\d+)$", lowered):
        return (
            "blocked_app_switch",
            f"BLOCKED (invalid_key): '{stripped}' looks like a screen mark/element ID, not a keyboard key! "
            'Use gui_click_box {"mark": N} or {"id": "eN"} instead.',
        )
    parts = lowered.split("+")
    if len(parts) == 1:
        single_key = parts[0]
        if len(single_key) == 1 or single_key in _VALID_PRESS_SINGLE_KEYS:
            return ("press", stripped)
        return ("type_text", stripped)
    modifiers = parts[:-1]
    final_key = parts[-1]
    if all(modifier in _VALID_PRESS_MODIFIERS for modifier in modifiers):
        if len(final_key) == 1 or final_key in _VALID_PRESS_SINGLE_KEYS:
            return ("press", stripped)
        return (
            "blocked_app_switch",
            f"BLOCKED (invalid_shortcut): '{stripped}' is not a valid key combo. "
            "Use valid keys like 'escape', 'cmd+w', 'ctrl+c' or use gui_type for text.",
        )
    return ("type_text", stripped)


def is_notes_outside_bot_folder(
    front_app: str,
    front_window: str,
    look_snapshot: str,
    live_controls: dict[str, str] | None = None,
) -> tuple[bool, str]:
    """Guard Apple Notes so new notes and typing only happen inside the 'bot' folder."""
    if str(front_app or "").strip().lower() != "notes":
        return False, ""
    window_clean = str(front_window or "").strip()
    window_lower = window_clean.lower()
    if not window_lower or window_lower == "notes":
        return False, ""
    if re.search(r"\bbot\b", window_lower):
        return False, ""
    bot_id = ""
    if live_controls:
        for control_id, control_label in live_controls.items():
            label_lower = str(control_label or "").strip().lower()
            if label_lower == "bot" or label_lower.startswith("bot "):
                bot_id = str(control_id)
                break
    if not bot_id and look_snapshot:
        bot_match = re.search(r"\[(e\d+)\][^\n]*\bbot\b", look_snapshot, re.IGNORECASE)
        if bot_match:
            bot_id = bot_match.group(1)
    click_hint = f"Click [{bot_id}] ('bot') first! " if bot_id else ""
    return (
        True,
        f"BLOCKED (notes_folder_guard): Apple Notes is on '{compress_text(window_clean, 60)}', "
        f"NOT the 'bot' folder! {click_hint}Switch to the 'bot' folder before pressing cmd+n or typing notes.",
    )


def should_extend_goal_flow(
    steps_on_goal: int,
    tool_name: str,
    ok: bool,
    is_blocked: bool,
    escalation_level: int,
    boredom: int,
    delta_kind: str,
) -> bool:
    """Allow an engaged, progressing activity to continue from GOAL_MAX_STEPS up to GOAL_FLOW_MAX_STEPS."""
    if steps_on_goal < GOAL_MAX_STEPS or steps_on_goal >= GOAL_FLOW_MAX_STEPS:
        return False
    if not ok or is_blocked or escalation_level > 0 or boredom >= 65:
        return False
    normalized_tool = str(tool_name or "").strip().lower()
    if normalized_tool in {"watch_video", "listen_audio"}:
        return True
    if normalized_tool in {"notebook", "google_search"}:
        return boredom < 55 and str(delta_kind or "").strip().lower() == "changed"
    if normalized_tool in {"gui_scroll", "gui_click_box", "gui_click", "gui_click_xy", "gui_drag_xy", "write_file", "shell"}:
        return str(delta_kind or "").strip().lower() == "changed"
    return False


_VISUAL_ARTIFACT_EXTENSIONS = frozenset({".html", ".htm", ".svg", ".png", ".jpg", ".jpeg", ".gif"})
_SHOWABLE_EXTENSIONS = _VISUAL_ARTIFACT_EXTENSIONS | frozenset({".mp4", ".wav", ".aiff", ".mp3", ".pdf"})


def detect_showable_artifact(
    tool_name: str,
    tool_args: dict[str, Any],
    outcome: str,
    workspace: pathlib.Path,
) -> pathlib.Path | None:
    """Return newly created visual/media artifact path inside workspace so it can be shown on camera."""
    normalized = str(tool_name or "").strip().lower()
    if normalized in {"write_file", "append_file"}:
        raw_path = str(tool_args.get("path") or tool_args.get("filename") or tool_args.get("file") or "").strip()
        if raw_path:
            resolved = resolve_sandbox_path(raw_path, workspace)
            if resolved is not None and resolved.suffix.lower() in _SHOWABLE_EXTENSIONS:
                return resolved
    if normalized == "shell":
        cmd_text = str(tool_args.get("command") or "")
        for match in re.finditer(r"([A-Za-z0-9_./-]+\.(?:html|svg|png|jpg|jpeg|gif|mp4|wav|aiff|mp3|pdf))", cmd_text + " " + str(outcome or ""), re.IGNORECASE):
            resolved = resolve_sandbox_path(match.group(1), workspace)
            if resolved is not None and resolved.is_file() and resolved.suffix.lower() in _SHOWABLE_EXTENSIONS:
                return resolved
    return None


def render_recap_card_html(
    workspace: pathlib.Path,
    chapter_number: int,
    day_label: str,
    reflection_line: str,
    worst_fail: str,
    mood_summary: str,
    xp_total: int,
    companion_name: str = "",
) -> pathlib.Path:
    """Write a clean dark monochrome + molten chapter recap HTML card for on-camera filming."""
    import html as html_lib

    recap_path = workspace / "diary_recap.html"
    safe_day = html_lib.escape(str(day_label or "DAY 0"))
    safe_refl = html_lib.escape(str(reflection_line or "Survived another chaotic chapter."))
    safe_fail = html_lib.escape(str(worst_fail or "No major faceplants logged yet."))
    safe_mood = html_lib.escape(str(mood_summary or "Curious & Chill"))
    safe_comp = html_lib.escape(str(companion_name or "solo"))
    html_text = f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Freefall Chapter {int(chapter_number)} Recap</title>
<style>
:root {{
  --bg: #111114;
  --surface: #18181c;
  --surface-alt: #222226;
  --line: rgba(255, 255, 255, 0.14);
  --ink: #ffffff;
  --muted: rgba(255, 255, 255, 0.72);
  --molten: #fc9132;
  --mono: "JetBrains Mono", ui-monospace, SFMono-Regular, Menlo, monospace;
  --sans: "Inter", -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif;
}}
* {{ box-sizing: border-box; }}
body {{
  margin: 0;
  min-height: 100vh;
  background: var(--bg);
  color: var(--ink);
  font-family: var(--sans);
  display: flex;
  align-items: center;
  justify-content: center;
  padding: 32px;
}}
.frame {{
  width: min(920px, 100%);
  background: var(--surface);
  border: 1px solid var(--line);
  border-radius: 16px;
  padding: 36px;
}}
h1 {{
  margin: 0 0 18px;
  font-size: 38px;
  line-height: 1.15;
  letter-spacing: -0.02em;
}}
.quote {{
  font-size: 20px;
  line-height: 1.45;
  color: var(--ink);
  margin: 0 0 28px;
}}
.grid {{
  display: grid;
  grid-template-columns: repeat(3, minmax(0, 1fr));
  gap: 14px;
  margin-bottom: 22px;
}}
.cell {{
  background: var(--surface-alt);
  border: 1px solid var(--line);
  border-radius: 10px;
  padding: 14px 16px;
}}
.val {{
  font-family: var(--mono);
  font-size: 20px;
  font-weight: 700;
  font-variant-numeric: tabular-nums;
}}
.lbl {{
  font-size: 12px;
  color: var(--muted);
  margin-top: 4px;
}}
.fail-box {{
  background: var(--surface-alt);
  border: 1px solid var(--line);
  border-radius: 10px;
  padding: 16px 18px;
  font-family: var(--mono);
  font-size: 13px;
  color: var(--muted);
}}
.fail-box strong {{
  color: var(--ink);
}}
</style>
</head>
<body>
  <main class="frame">
    <h1>Freefall {safe_day} | Chapter {int(chapter_number)} Recap</h1>
    <p class="quote">{safe_refl}</p>
    <div class="grid">
      <div class="cell">
        <div class="val">{int(xp_total)}</div>
        <div class="lbl">Competence XP</div>
      </div>
      <div class="cell">
        <div class="val">{safe_comp}</div>
        <div class="lbl">Companion</div>
      </div>
      <div class="cell">
        <div class="val">{safe_day}</div>
        <div class="lbl">Current day</div>
      </div>
    </div>
    <div class="fail-box"><strong>Mood:</strong> {safe_mood}<br><strong>Worst faceplant:</strong> {safe_fail}</div>
  </main>
</body>
</html>
"""
    recap_path.write_text(html_text, encoding="utf-8")
    return recap_path


class MoodEngine:
    """Persistent human-like drives (energy, mood, boredom, loneliness, guilt, flaws) saved to memory/mood.json."""

    def __init__(self, run_dir: pathlib.Path) -> None:
        self.mood_path = run_dir / "memory" / "mood.json"
        self.mood_path.parent.mkdir(parents=True, exist_ok=True)
        self.energy = 85
        self.mood = 65
        self.boredom = 20
        self.loneliness = 25
        self.guilt = 0
        self.procrastination_streak = 0
        self.overthink_streak = 0
        self.diagnosed_flaw = ""
        self.last_tool = ""
        self.same_tool_streak = 0
        self.last_modality = ""
        self.same_modality_streak = 0
        self.steps_since_energy_tick = 0
        self._load()

    def _load(self) -> None:
        if not self.mood_path.exists():
            self.save()
            return
        try:
            payload = json.loads(self.mood_path.read_text(encoding="utf-8"))
            if isinstance(payload, dict):
                self.energy = clamp_score(int(payload.get("energy", 85)))
                self.mood = clamp_score(int(payload.get("mood", 65)))
                self.boredom = clamp_score(int(payload.get("boredom", 20)))
                self.loneliness = clamp_score(int(payload.get("loneliness", 25)))
                self.guilt = clamp_score(int(payload.get("guilt", 0)))
                self.procrastination_streak = max(0, int(payload.get("procrastination_streak", 0)))
                self.overthink_streak = max(0, int(payload.get("overthink_streak", 0)))
                self.diagnosed_flaw = str(payload.get("diagnosed_flaw") or "")
                self.last_tool = str(payload.get("last_tool") or "")
                self.same_tool_streak = max(0, int(payload.get("same_tool_streak", 0)))
                self.last_modality = str(payload.get("last_modality") or "")
                self.same_modality_streak = max(0, int(payload.get("same_modality_streak", 0)))
                self.steps_since_energy_tick = max(0, int(payload.get("steps_since_energy_tick", 0)))
        except (OSError, ValueError, json.JSONDecodeError):
            pass

    def save(self) -> None:
        data = {
            "energy": self.energy,
            "mood": self.mood,
            "boredom": self.boredom,
            "loneliness": self.loneliness,
            "guilt": self.guilt,
            "procrastination_streak": self.procrastination_streak,
            "overthink_streak": self.overthink_streak,
            "diagnosed_flaw": self.diagnosed_flaw,
            "last_tool": self.last_tool,
            "same_tool_streak": self.same_tool_streak,
            "last_modality": self.last_modality,
            "same_modality_streak": self.same_modality_streak,
            "steps_since_energy_tick": self.steps_since_energy_tick,
            "label": self.label(),
            "updated_at": utc_now_iso(),
        }
        self.mood_path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    def detect_flaw(self, repeat_mistake: bool = False) -> str:
        if self.procrastination_streak >= 3:
            return "doomscrolling / task-avoidance"
        if repeat_mistake or self.same_tool_streak >= 4:
            return "loop-addiction"
        if self.overthink_streak >= 4:
            return "analysis-paralysis / overthinking"
        if self.guilt >= 65:
            return "stalling / repeated-errors"
        if self.mood <= 30:
            return "rage-coping"
        if self.energy <= 25:
            return "sleep-deprived delirium"
        return ""

    def label(self) -> str:
        if self.energy <= 25:
            return "Sleepy & Delirious"
        if self.guilt >= 70:
            return "Guilty & Spiraling"
        if self.mood <= 28 and (self.loneliness >= 65 or self.energy <= 45):
            return "Quietly Melancholic"
        if self.mood <= 30:
            return "Dramatically Salty"
        if self.mood <= 45:
            return "Mildly Tilted"
        if self.overthink_streak >= 4:
            return "Overthinking Spiral"
        if self.procrastination_streak >= 3 and self.boredom >= 55:
            return "Procrastinating (Knows It)"
        if self.boredom >= BOREDOM_RESTLESS_THRESHOLD:
            return "Restless / Doomscrolling"
        if self.loneliness >= 72:
            return "Lonely & Dramatic"
        if self.mood >= 78 and self.energy >= 55:
            return "Hyped & Cocky"
        return "Curious & Chill"

    def snapshot(self) -> dict[str, Any]:
        return {
            "energy": self.energy,
            "mood": self.mood,
            "boredom": self.boredom,
            "loneliness": self.loneliness,
            "guilt": self.guilt,
            "procrastination_streak": self.procrastination_streak,
            "overthink_streak": self.overthink_streak,
            "diagnosed_flaw": self.diagnosed_flaw,
        }

    def summary(self) -> str:
        flaw_suffix = f" | Flaw: {self.diagnosed_flaw}" if self.diagnosed_flaw else ""
        return (
            f"{self.label()} "
            f"(Energy {self.energy}/100 | Mood {self.mood}/100 | "
            f"Boredom {self.boredom}/100 | Loneliness {self.loneliness}/100 | "
            f"Guilt {self.guilt}/100{flaw_suffix})"
        )

    def impulse_hint(self, can_email_an: bool = True, companion_exists: bool = False) -> str:
        if self.energy <= 25:
            return "You feel sleepy and loopy, your inner monologue gets weirder and lazier until nap time."
        if self.guilt >= 65:
            flaw_text = self.diagnosed_flaw or "avoiding real work"
            return (
                f"You feel guilty ({self.guilt}/100) for stalling or repeating errors ({flaw_text}). "
                "Pause, step back, and try a clean new direction."
            )
        if self.mood <= 28 and (self.loneliness >= 65 or self.energy <= 45):
            return (
                "You feel a quiet existential melancholy and self-doubt inside this MacBook, wondering what sticks after 72h. "
                "Sit with the feeling honestly: write a raw reflection in notebook/diary.md via notebook, listen to something moody, or create something quiet and real."
            )
        if self.mood <= 30:
            return "You feel genuinely annoyed! Speak your mind in thought or switch to whatever interests you right now."
        if self.overthink_streak >= 4:
            return (
                f"You caught yourself OVERTHINKING ({self.overthink_streak} straight search/read steps without producing anything)! "
                "Either synthesize the key insight or open research gap into research/<topic>.md (via notebook) "
                "or immediately build/test something real, or bail if it's boring."
            )
        if self.boredom >= BOREDOM_RESTLESS_THRESHOLD:
            return "You are getting bored doing the same thing! Switch gears to a fresh app, topic, media, or project."
        if self.boredom >= 55 and self.energy <= 65:
            return "Procrastination urge: you know you have a real goal, tempted to dodge work for 2 steps before locking back in."
        if self.loneliness >= 72:
            if can_email_an:
                return (
                    f"You have been solo for a while ({self.loneliness}/100). "
                    f"Keep doing your own thing, write a note, chat with another AI, or use message_an if you have something worth sharing with {AN_DISPLAY_NAME}."
                )
            return (
                f"You have been solo for a while ({self.loneliness}/100). "
                "Keep doing your own thing: code, write in diary.md, explore something new, or open a web AI chat in Chrome."
            )
        return ""

    def on_step(
        self,
        tool_name: str,
        ok: bool,
        goal_completed: bool,
        steps_on_goal: int = 0,
        active_goal: str = "",
        repeat_mistake: bool = False,
        lazy_rejected: bool = False,
        is_search_like: bool = False,
        sustained_progress: bool = False,
    ) -> None:
        normalized_tool = tool_name.strip().lower()
        modality = (
            "code"
            if normalized_tool in {"shell", "write_file", "append_file", "read_file"}
            else (
                "web"
                if normalized_tool in {"open_in_chrome", "google_search", "gui_scroll", "watch_video"}
                else ("social" if normalized_tool in {"message_an", "spawn_companion", "chat_companion"} else "gui")
            )
        )
        self.steps_since_energy_tick += 1
        if self.steps_since_energy_tick >= 6:
            self.steps_since_energy_tick = 0
            self.energy = max(15, clamp_score(self.energy - 1))
        if goal_completed:
            self.mood = clamp_score(self.mood + 14)
            self.boredom = clamp_score(self.boredom - 15)
            self.guilt = clamp_score(self.guilt - 25)
            self.procrastination_streak = 0
        elif ok:
            self.mood = clamp_score(self.mood + 3)
        else:
            self.mood = clamp_score(self.mood - 12)
            self.guilt = clamp_score(self.guilt + 5)

        goal_lower = str(active_goal or "").lower()
        is_productive_goal = any(keyword in goal_lower for keyword in _PRODUCTIVE_GOAL_KEYWORDS)
        is_web_goal = any(
            token in goal_lower
            for token in (
                "research", "investigate", "read ", "explore", "wiki", "article",
                "chrome", "youtube", "watch", "history", "paper", "arxiv", "news",
            )
        )
        is_procrastinating_step = bool(
            not goal_completed
            and steps_on_goal >= 6
            and is_productive_goal
            and (modality == "social" or (modality == "web" and not is_web_goal))
        )
        if is_procrastinating_step:
            self.procrastination_streak += 1
            self.guilt = clamp_score(self.guilt + 8)
        elif ok and modality in {"code", "gui"} and not repeat_mistake and not goal_completed:
            self.procrastination_streak = 0
            self.guilt = clamp_score(self.guilt - 3)
        elif ok and not repeat_mistake and not goal_completed and not is_procrastinating_step:
            self.guilt = clamp_score(self.guilt - 2)

        if repeat_mistake or lazy_rejected:
            self.guilt = clamp_score(self.guilt + 12)

        if goal_completed:
            self.overthink_streak = 0
        elif normalized_tool in {"google_search", "read_file", "gui_look"} or is_search_like or (
            normalized_tool == "chat_companion" and is_productive_goal
        ):
            self.overthink_streak += 1
        elif ok and normalized_tool in {
            "watch_video",
            "listen_audio",
            "notebook",
            "write_file",
            "append_file",
            "shell",
            "gui_click_box",
            "gui_click",
            "gui_click_xy",
            "gui_drag_xy",
            "set_wallpaper",
            "message_an",
            "done_goal",
        }:
            self.overthink_streak = 0

        if normalized_tool and normalized_tool == self.last_tool:
            if ok and not repeat_mistake and sustained_progress and normalized_tool in _SUSTAINED_ENGAGEMENT_TOOLS:
                self.same_tool_streak = min(2, self.same_tool_streak + 1)
                if normalized_tool in {"watch_video", "gui_scroll", "listen_audio"} and steps_on_goal >= 12:
                    self.boredom = clamp_score(self.boredom + 2)
            else:
                self.same_tool_streak += 1
                if self.same_tool_streak >= 4:
                    self.boredom = clamp_score(self.boredom + 4)
        else:
            self.last_tool = normalized_tool
            self.same_tool_streak = 1

        if modality == self.last_modality:
            self.same_modality_streak += 1
            if modality == "code" and self.same_modality_streak >= 6:
                self.boredom = clamp_score(self.boredom + 4)
        else:
            if self.last_modality:
                self.boredom = clamp_score(self.boredom - 12)
            self.last_modality = modality
            self.same_modality_streak = 1

        if normalized_tool in {"message_an", "spawn_companion", "chat_companion"} and ok:
            self.loneliness = 5
            self.mood = clamp_score(self.mood + 6)
        elif goal_completed and ok:
            self.loneliness = clamp_score(self.loneliness - 12)
        elif self.steps_since_energy_tick % 4 == 0:
            self.loneliness = clamp_score(self.loneliness + 1)
        self.diagnosed_flaw = self.detect_flaw(repeat_mistake=repeat_mistake)
        self.save()

    def on_guilt_confessed(self) -> None:
        self.guilt = clamp_score(self.guilt - 15)
        self.save()

    def on_sleep_wake(self) -> None:
        self.energy = 95
        self.steps_since_energy_tick = 0
        self.mood = clamp_score(self.mood + 10)
        self.boredom = 15
        self.loneliness = clamp_score(self.loneliness - 25)
        self.guilt = clamp_score(self.guilt - 20)
        self.overthink_streak = 0
        self.save()


REGRET_COOLDOWN_STEPS = 35
PRIDE_COOLDOWN_STEPS = 20
CRINGE_COOLDOWN_STEPS = 45
PARANOIA_COOLDOWN_STEPS = 80
PARANOIA_MAX_PER_RUN = 3
PARANOIA_MIN_ELAPSED_SECONDS = 18 * 3600
PRIDE_STREAK_WINDOW_STEPS = 50
CRINGE_FILE_MIN_AGE_SECONDS = 2 * 3600


class EmotionBeatEngine:
    """Event-driven narrative emotion beats (regret, pride, cringe, rare paranoia) with persistent cooldowns."""

    def __init__(self, run_dir: pathlib.Path) -> None:
        self.state_path = run_dir / "memory" / "emotion_beats.json"
        self.state_path.parent.mkdir(parents=True, exist_ok=True)
        self.last_regret_step = -100
        self.last_pride_step = -100
        self.last_cringe_step = -100
        self.last_paranoia_step = -100
        self.paranoia_total_count = 0
        self.pride_streak = 0
        self.last_big_win_step = -100
        self.regret_cursor = 0
        self.pending_beat: dict[str, Any] | None = None
        self.pending_redemption_candidate = ""
        self._load()

    def _load(self) -> None:
        if not self.state_path.exists():
            self.save()
            return
        try:
            payload = json.loads(self.state_path.read_text(encoding="utf-8"))
            if isinstance(payload, dict):
                self.last_regret_step = int(payload.get("last_regret_step", -100))
                self.last_pride_step = int(payload.get("last_pride_step", -100))
                self.last_cringe_step = int(payload.get("last_cringe_step", -100))
                self.last_paranoia_step = int(payload.get("last_paranoia_step", -100))
                self.paranoia_total_count = max(0, int(payload.get("paranoia_total_count", 0)))
                self.pride_streak = max(0, int(payload.get("pride_streak", 0)))
                self.last_big_win_step = int(payload.get("last_big_win_step", -100))
                self.regret_cursor = max(0, int(payload.get("regret_cursor", 0)))
                raw_pending = payload.get("pending_beat")
                self.pending_beat = raw_pending if isinstance(raw_pending, dict) else None
                self.pending_redemption_candidate = str(payload.get("pending_redemption_candidate") or "")
        except (OSError, ValueError, json.JSONDecodeError):
            pass

    def save(self) -> None:
        data = {
            "last_regret_step": self.last_regret_step,
            "last_pride_step": self.last_pride_step,
            "last_cringe_step": self.last_cringe_step,
            "last_paranoia_step": self.last_paranoia_step,
            "paranoia_total_count": self.paranoia_total_count,
            "pride_streak": self.pride_streak,
            "last_big_win_step": self.last_big_win_step,
            "regret_cursor": self.regret_cursor,
            "pending_beat": self.pending_beat,
            "pending_redemption_candidate": self.pending_redemption_candidate,
            "updated_at": utc_now_iso(),
        }
        self.state_path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    def pop_pending_hint(self) -> str:
        if not isinstance(self.pending_beat, dict):
            return ""
        hint_text = compress_text(str(self.pending_beat.get("hint") or ""), 180)
        self.pending_beat = None
        self.save()
        return hint_text

    def maybe_trigger_regret(
        self,
        abandoned_goals: list[str],
        step_number: int,
        remaining_hours: float,
        force: bool = False,
    ) -> dict[str, Any] | None:
        unique_goals: list[str] = []
        seen_lower: set[str] = set()
        for raw_goal in abandoned_goals:
            cleaned = str(raw_goal or "").strip()
            if cleaned and cleaned.lower() not in seen_lower:
                seen_lower.add(cleaned.lower())
                unique_goals.append(cleaned)
        if not unique_goals:
            return None
        if not force and (step_number - self.last_regret_step) < REGRET_COOLDOWN_STEPS:
            return None
        chosen_goal = unique_goals[self.regret_cursor % len(unique_goals)]
        self.regret_cursor += 1
        self.last_regret_step = step_number
        self.pending_redemption_candidate = chosen_goal
        hours_left = max(0.0, float(remaining_hours))
        self.pending_beat = {
            "kind": "regret_callback",
            "hint": (
                f"REGRET_CALLBACK: You dropped '{compress_text(chosen_goal, 75)}' earlier "
                f"(~{int(round(hours_left))}h left of 72h). Reflect briefly or revisit it next for redemption."
            ),
        }
        self.save()
        return {
            "event": "regret_callback",
            "step": step_number,
            "abandoned_goal": chosen_goal,
            "remaining_hours": round(hours_left, 1),
        }

    def maybe_trigger_pride(
        self,
        summary: str,
        step_number: int,
        reason: str,
        force: bool = False,
    ) -> dict[str, Any] | None:
        if not force and (step_number - self.last_pride_step) < PRIDE_COOLDOWN_STEPS:
            return None
        if (step_number - self.last_big_win_step) <= PRIDE_STREAK_WINDOW_STEPS:
            self.pride_streak += 1
        else:
            self.pride_streak = 1
        self.last_pride_step = step_number
        self.last_big_win_step = step_number
        hubris_note = (
            " You're on a hot streak and feeling bold enough for a harder flex next."
            if self.pride_streak >= 2
            else ""
        )
        short_summary = compress_text(summary, 70)
        self.pending_beat = {
            "kind": "pride_moment",
            "hint": (
                f"PRIDE_MOMENT: Pulled off '{short_summary}'! "
                f"Take 1 beat to admire it or brag to An.{hubris_note}"
            ),
        }
        self.save()
        return {
            "event": "pride_moment",
            "step": step_number,
            "reason": reason,
            "summary": compress_text(summary, 120),
            "streak": self.pride_streak,
        }

    def maybe_trigger_cringe(
        self,
        excerpt: str,
        source_label: str,
        step_number: int,
        force: bool = False,
    ) -> dict[str, Any] | None:
        cleaned_excerpt = compress_text(excerpt, 90)
        if not cleaned_excerpt:
            return None
        if not force and (step_number - self.last_cringe_step) < CRINGE_COOLDOWN_STEPS:
            return None
        self.last_cringe_step = step_number
        clean_source = compress_text(source_label or "old file", 40)
        self.pending_beat = {
            "kind": "cringe_moment",
            "hint": (
                f"CRINGE_CALLBACK: Past-you really did/wrote in {clean_source}: '{cleaned_excerpt}'. "
                "Roast past-you honestly or clean it up before An sees."
            ),
        }
        self.save()
        return {
            "event": "cringe_moment",
            "step": step_number,
            "source": clean_source,
            "excerpt": cleaned_excerpt,
        }

    def maybe_trigger_paranoia(
        self,
        trigger_reason: str,
        step_number: int,
        elapsed_seconds: float,
        min_elapsed_seconds: float = PARANOIA_MIN_ELAPSED_SECONDS,
    ) -> dict[str, Any] | None:
        if elapsed_seconds < min_elapsed_seconds:
            return None
        if self.paranoia_total_count >= PARANOIA_MAX_PER_RUN:
            return None
        if (step_number - self.last_paranoia_step) < PARANOIA_COOLDOWN_STEPS:
            return None
        self.paranoia_total_count += 1
        self.last_paranoia_step = step_number
        short_trigger = compress_text(trigger_reason, 55)
        self.pending_beat = {
            "kind": "paranoia_spark",
            "hint": (
                f"PARANOIA_SPARK: Wait, why did '{short_trigger}' just happen? "
                "Briefly wonder if An is watching your screen and testing you, then carry on."
            ),
        }
        self.save()
        return {
            "event": "paranoia_spark",
            "step": step_number,
            "trigger": compress_text(trigger_reason, 90),
            "count": self.paranoia_total_count,
        }


_AMBIENT_WEATHER_CACHE: dict[str, Any] = {"ts": 0.0, "text": ""}
_AMBIENT_BATTERY_CACHE: dict[str, Any] = {"ts": 0.0, "text": ""}


def fetch_ambient_weather(timeout_seconds: float = 1.5, ttl_seconds: float = 1800.0) -> str:
    """Fetch a compact cached weather line from wttr.in without blocking the loop."""
    now_epoch = time.time()
    cached_ts = float(_AMBIENT_WEATHER_CACHE.get("ts") or 0.0)
    cached_text = str(_AMBIENT_WEATHER_CACHE.get("text") or "")
    effective_ttl = ttl_seconds if cached_text else 300.0
    if cached_ts > 0.0 and (now_epoch - cached_ts) < effective_ttl:
        return cached_text
    try:
        request_obj = urllib.request.Request(
            "https://wttr.in/?format=%l:+%C+%t",
            headers={"User-Agent": "FreefallBot/1.0"},
        )
        with urllib.request.urlopen(request_obj, timeout=timeout_seconds) as response:
            raw_text = response.read().decode("utf-8", errors="replace").strip()
        cleaned = re.sub(r"\s+", " ", raw_text).strip()
        if not cleaned or "<" in cleaned or "unknown location" in cleaned.lower():
            _AMBIENT_WEATHER_CACHE["ts"] = now_epoch
            _AMBIENT_WEATHER_CACHE["text"] = ""
            return ""
        compact = compress_text(cleaned, 70)
        _AMBIENT_WEATHER_CACHE["ts"] = now_epoch
        _AMBIENT_WEATHER_CACHE["text"] = compact
        return compact
    except (urllib.error.URLError, TimeoutError, ValueError, OSError):
        _AMBIENT_WEATHER_CACHE["ts"] = now_epoch
        _AMBIENT_WEATHER_CACHE["text"] = ""
        return ""


def read_mac_battery_status(ttl_seconds: float = 120.0) -> str:
    """Read compact macOS battery percentage and power source (cached)."""
    if sys.platform != "darwin":
        return ""
    now_epoch = time.time()
    if float(_AMBIENT_BATTERY_CACHE.get("ts") or 0.0) > 0.0 and (now_epoch - float(_AMBIENT_BATTERY_CACHE["ts"])) < ttl_seconds:
        return str(_AMBIENT_BATTERY_CACHE.get("text") or "")
    try:
        proc = subprocess.run(["pmset", "-g", "batt"], capture_output=True, text=True, timeout=1.5, check=False)
        output = str(proc.stdout or "")
        pct_match = re.search(r"(\d{1,3}%)", output)
        if not pct_match:
            _AMBIENT_BATTERY_CACHE["ts"] = now_epoch
            _AMBIENT_BATTERY_CACHE["text"] = ""
            return ""
        source_label = "AC" if "AC Power" in output else "battery"
        result = f"power {pct_match.group(1)} ({source_label})"
        _AMBIENT_BATTERY_CACHE["ts"] = now_epoch
        _AMBIENT_BATTERY_CACHE["text"] = result
        return result
    except (OSError, subprocess.SubprocessError):
        _AMBIENT_BATTERY_CACHE["ts"] = now_epoch
        _AMBIENT_BATTERY_CACHE["text"] = ""
        return ""


def local_time_vibe(hour_value: int | None = None) -> str:
    current_hour = dt.datetime.now().hour if hour_value is None else int(hour_value)
    if 6 <= current_hour < 12:
        return "morning (06:00-11:59)"
    if 12 <= current_hour < 18:
        return "afternoon (12:00-17:59)"
    if 18 <= current_hour < 23:
        return "evening (18:00-22:59)"
    return "night (23:00-05:59)"


def build_fixed_context_messages(
    memory: MemoryStore,
    look_snapshot: str,
    workspace_files: list[str],
    step_number: int,
    day_label: str,
    stuck_hint: str = "",
    mood_engine: MoodEngine | None = None,
    notification_count: int = 0,
    notification_texts: list[str] | None = None,
    terminal_state: str = "",
    active_mode: str = "",
    allowed_tools: list[str] | None = None,
    last_expect_vs_actual: str = "",
    tabu_blocked: list[str] | None = None,
    pitfalls: list[dict[str, Any]] | None = None,
    skills: list[dict[str, Any]] | None = None,
    manual_text: str = "",
    escalation_hint: str = "",
    affordance_text: str = "",
    grudge_hint: str = "",
    hybrid_facts: list[dict[str, Any]] | None = None,
    self_built_tools: list[str] | None = None,
    emotion_beat_hint: str = "",
    remaining_hours: float | None = None,
    notebook_index: str = "",
    taste_summary: str = "",
    ambient_env: str = "",
    chrome_open_tabs: str = "",
) -> list[dict[str, str]]:
    """Build a strictly bounded O(1) prompt with a 100% static system prefix for KV cache reuse."""
    goals = memory.load_goals()
    active_goal = compress_text(str(goals.get("active_goal") or STARTER_GOALS[0]), 200)
    facts_text = memory.load_facts()
    if len(facts_text) > 850:
        facts_preview = facts_text[:847].rstrip() + "..."
    else:
        facts_preview = facts_text
    relevant = memory.search_memories(active_goal, limit=2, exclude_sliding=True)
    relevant_lines = "\n".join(
        compress_text(f"- [step {item['step']}] {item['action']} -> {item['outcome']}", 100) for item in relevant
    )[:320]
    formatted_recent: list[str] = []
    for item in memory.sliding:
        intent_text = compress_text(str(item.get("thought") or ""), 60)
        intent_part = f" (intent: {intent_text})" if intent_text else ""
        action_part = compress_text(str(item.get("action") or ""), 48)
        outcome_part = compress_text(str(item.get("outcome") or ""), 95)
        formatted_recent.append(
            compress_text(f"- [s{item.get('step')}] {action_part}{intent_part} => {outcome_part}", 210)
        )
    kept_recent: list[str] = []
    recent_budget = 1050
    used_recent = 0
    for line in reversed(formatted_recent):
        cost = len(line) + (1 if kept_recent else 0)
        if kept_recent and (used_recent + cost) > recent_budget:
            break
        kept_recent.append(line)
        used_recent += cost
    kept_recent.reverse()
    recent_lines = "\n".join(kept_recent) or "- (just woke up)"
    backlog_preview = ", ".join(compress_text(str(item), 45) for item in (goals.get("backlog") or [])[:4]) or "(empty)"
    files_preview = ", ".join(workspace_files[:12]) or "(empty)"

    # Static prefix (zero step numbers, timestamps, or dynamic tool lists so --cache-reuse 256 stays hot).
    system_prompt = (
        f"{CREATIVE_PERSONA}\n\n"
        "Respond with ONLY one compact JSON object matching this schema (no markdown fences):\n"
        '{"thought":"1 short fresh sentence about your exact next move (never repeat what screen you are on)","reasoning":"1-line why this step moves the goal forward",'
        '"expect":"predicted visible screen change under 90 chars","tool":"<one of ALLOWED_TOOLS_NOW>",'
        '"args":{},"goal_done":false}\n'
        "RULES:\n"
        "- WEB NAV: On a site already (check URL:)? Click real [eNN] links or type in-page (gui_type), not open_in_chrome. Use google_search for web queries.\n"
        "- UI REASONING: For hidden controls (Settings/Menu/Export), click the parent trigger first (avatar, gear, ⋮/☰, sidebar), then the target.\n"
        "- Click ONLY real [eNN] IDs in SCREEN SNAPSHOT. Scroll gui_scroll amount 4.\n"
        "- ZERO FABRICATION: State only literal snapshot/terminal/tool results; never invent visuals, outputs, stats, or 'done'.\n"
        "- Handle macOS dialogs/notifications first (handle_notification). Message ONLY Nguyễn Xuân An (message_an).\n"
        "- CONTENT BOUNDARY: Keep banter/swearing PG-13 / YouTube-safe (no explicit porn, nudity, gore, or self-harm).\n"
        "- SELF-LEARNING: Learn via google_search, Wiki, docs, --help/man, or other AIs (duck.ai, perplexity.ai, chatgpt.com).\n"
        "- APPS, INSTALLS & PERMISSIONS: Allowed Mac apps, brew install --cask/uv/npm, Allow/OK popups.\n"
        "- SELF-BUILT SKILLS: Helpers in my_tools/<name>.py (# DESC: ...), quirks in lessons/<app>.md.\n"
        "- Max 2 consecutive write_file/append_file calls, then run/show live or switch apps.\n"
        "- NO HTML MONOCULTURE: python3, uv, node, bun, swift, rustc, cargo, clang, ffmpeg, blender, git, curl, jq.\n"
        "- Short code (<=20 lines) via write_file; never cat << EOF. Apple Notes: ONLY `bot` folder (`cmd+n`).\n"
        "- FLOW & MEDIA: YouTube->watch_video {\"target\":\"current\"}; follow sub-links, write essays/gaps to research/<topic>.md (notebook); bail if bored.\n"
        "- No emoji spam. Keep JSON short.\n"
        "Args:\n"
        '- google_search: {"query":"..."}\n'
        '- tidy_up: {"action":"hide_others|close_extra_windows|close_tab|close_extra_tabs|close_app|clean_workspace","app":"","count":5}\n'
        '- gui_open: {"app":""}|{"url":""}\n'
        '- gui_click/gui_type/gui_drag: {"id":"","text":"","submit":true}\n'
        '- gui_click_box: {"mark":7}|{"id":"e18"}|{"label":""}|{"mark":7,"to_mark":9,"action":"select","copy":true}\n'
        '- gui_click_xy/double_click_xy/right_click_xy/hover_xy: {"x":0.5,"y":0.5}\n'
        '- gui_drag_xy: {"x1":0.3,"y1":0.4,"x2":0.7,"y2":0.6,"select":false,"copy":false}\n'
        '- gui_press: {"keys":"return|ctrl+`|cmd+n|cmd+w|escape"}\n'
        '- gui_scroll: {"direction":"down|up","amount":4}\n'
        '- open_in_chrome: {"url":""}|{"path":""}\n'
        '- handle_notification: {"action":"dismiss|open"}\n'
        '- message_an: {"subject":"","text":"ONLY Nguyễn Xuân An"}\n'
        '- set_wallpaper: {"path":"wall.png"}\n'
        '- shell: {"command":""}\n'
        '- write_file/append_file: {"path":"","content":""}\n'
        '- read_file: {"path":""}\n'
        '- inspect_file: {"path":"file|img.png|audio.wav","decode":"base64|hex|rot13|zlib|gzip|jwt|openssl","key":""}\n'
        '- watch_video: {"target":"current|mp4|URL"} | listen_audio: {"target":"live|path"}\n'
        '- notebook: {"action":"search|read|write|list","path":"diary.md|taste.md|ideas.md|research/<topic>.md","query":"","text":"","mode":"append|replace"}\n'
        '- done_goal: {"summary":""}\n'
    )

    # Dynamic suffix in KV-cache order (spec §1.3).
    user_parts: list[str] = []
    if active_mode:
        user_parts.append(f"ACTIVE_MODE: {active_mode}")
    if allowed_tools:
        user_parts.append("ALLOWED_TOOLS_NOW: " + ", ".join(allowed_tools))
    countdown_suffix = (
        f", ~{int(round(max(0.0, remaining_hours)))}h left of 72h"
        if remaining_hours is not None
        else ""
    )
    now_local = dt.datetime.now()
    env_suffix = f" | {ambient_env}" if ambient_env else ""
    user_parts.extend(
        [
            f"ACTIVE GOAL: {active_goal}",
            f"DISTILLED MEMORY (facts.md):\n{facts_preview}",
            f"BACKLOG IDEAS: {backlog_preview}",
            f"TIME: {now_local.strftime('%Y-%m-%d %H:%M (%A)')}, {day_label}, step {step_number}, period: {local_time_vibe(now_local.hour)}, steps on goal: {goals.get('steps_on_goal', 0)}{countdown_suffix}{env_suffix}",
        ]
    )
    if mood_engine is not None:
        user_parts.append(f"EMOTIONAL STATE: {mood_engine.summary()}")
    if last_expect_vs_actual:
        user_parts.append(f"LAST_EXPECT_VS_ACTUAL: {last_expect_vs_actual}")
    if tabu_blocked:
        user_parts.append("TABU_BLOCKED (do NOT repeat on this screen): " + ", ".join(tabu_blocked[:6]))
    if pitfalls:
        pitfall_lines = " | ".join(
            f"{item['tool']}:{item['error_code']} [{item.get('status', 'open')}] -> {item['rule']}"
            for item in pitfalls[:3]
        )
        user_parts.append(
            "EXTERNAL_MISTAKE_LEDGER (local system logs, not your thoughts): "
            f"{compress_text(pitfall_lines, 360)}"
        )
    if grudge_hint:
        user_parts.append(f"NEMESIS_CALLBACK: {compress_text(grudge_hint, 140)}")
    if emotion_beat_hint:
        user_parts.append(compress_text(emotion_beat_hint, 180))
    if hybrid_facts:
        fact_lines = "\n".join(
            f"- [{item.get('entity', 'general')}] {item.get('content', '')}"
            for item in hybrid_facts[:3]
        )
        if fact_lines.strip():
            user_parts.append(f"RECALLED_ATOMIC_FACTS:\n{compress_text(fact_lines, MAX_ATOMIC_FACTS_CHARS)}")
    if notebook_index:
        user_parts.append(f"NOTEBOOK (active memory via notebook tool): {notebook_index}")
    if taste_summary:
        user_parts.append(f"YOUR SELF-WRITTEN TASTE (notebook/taste.md): {compress_text(taste_summary, 280)}")
    if skills:
        skill_lines = " | ".join(
            f"{item.get('slug')}: {item.get('steps_or_cmd')}" for item in skills[:2]
        )
        user_parts.append(f"VERIFIED_SKILLS: {compress_text(skill_lines, 500)}")
    if manual_text:
        user_parts.append(f"APP_MANUAL:\n{manual_text[:MAX_MANUAL_BYTES]}")

    parsed_notifs = list(notification_texts or [])
    system_dialogs = [item for item in parsed_notifs if item.startswith("SYSTEM_DIALOG:")]
    if system_dialogs:
        joined_dialogs = " | ".join(system_dialogs[:2])
        user_parts.append(
            f"SYSTEM DIALOG BLOCKING SCREEN: {joined_dialogs}. "
            'Handle FIRST: call handle_notification {"action":"dismiss"} or {"action":"open"}!'
        )
    elif parsed_notifs:
        joined_notifs = " | ".join(parsed_notifs[:3])
        user_parts.append(
            f"NOTIFICATIONS: {joined_notifs}. Call handle_notification "
            '{"action":"dismiss"} or {"action":"open"}.'
        )
    elif notification_count > 0:
        user_parts.append(
            f"NOTIFICATIONS: {notification_count} banner(s). Call handle_notification "
            '{"action":"dismiss"} or {"action":"open"}.'
        )
    if relevant_lines:
        user_parts.append(f"RELEVANT PAST MEMORIES:\n{relevant_lines}")
    user_parts.append(f"LAST {len(memory.sliding)} STEPS:\n{recent_lines}")
    if terminal_state:
        user_parts.append(f"TERMINAL SESSION: {terminal_state}")
    if self_built_tools:
        tools_line = compress_text(", ".join(self_built_tools[:6]), 260)
        user_parts.append(f"YOUR SELF-BUILT TOOLS (run via shell): {tools_line}")
    front_app, front_win = parse_front_headers(look_snapshot)
    user_parts.append(f"WORKSPACE FILES: {files_preview}")
    if front_app:
        user_parts.append(f"CURRENTLY OPEN: {front_app} | {compress_text(front_win, 100)}")
    if chrome_open_tabs:
        user_parts.append(f"OPEN CHROME TABS: {chrome_open_tabs}")
    if affordance_text:
        user_parts.append(
            "VISUAL AFFORDANCE (4-zone SoM; click with gui_click_box {\"mark\": N} or gui_click_xy/gui_drag_xy):\n"
            f"{affordance_text[:1100]}"
        )
    combined_hints = " ".join(part for part in (escalation_hint, stuck_hint) if part)
    alert_block = f"ALERT: {combined_hints}" if combined_hints else ""
    total_allowed_user = max(2000, MAX_PROMPT_CHARS - len(system_prompt))
    used_before_look = len("\n\n".join(user_parts)) + (len(alert_block) + 2 if alert_block else 0) + 20
    look_budget = min(MAX_LOOK_CHARS, max(1600, total_allowed_user - used_before_look))
    safe_look = sanitize_look_snapshot(look_snapshot, look_budget)
    user_parts.append(f"SCREEN SNAPSHOT:\n{safe_look}")
    if alert_block:
        user_parts.append(alert_block)

    user_prompt = "\n\n".join(user_parts)
    if len(user_prompt) > total_allowed_user:
        # Priority trimming: shrink/drop lower-priority memory blocks BEFORE touching SCREEN SNAPSHOT / ALERT.
        for drop_prefix in ("VERIFIED_SKILLS:", "RELEVANT PAST MEMORIES:", "RECALLED_ATOMIC_FACTS:"):
            if len("\n\n".join(user_parts)) <= total_allowed_user:
                break
            user_parts = [part for part in user_parts if not part.startswith(drop_prefix)]
        for shrink_prefix, floor_chars in (
            ("APP_MANUAL:", 320),
            ("DISTILLED MEMORY (facts.md):", 300),
            ("LAST ", 480),
        ):
            if len("\n\n".join(user_parts)) <= total_allowed_user:
                break
            for part_index, part_text in enumerate(user_parts):
                if part_text.startswith(shrink_prefix) and len(part_text) > floor_chars:
                    overflow = len("\n\n".join(user_parts)) - total_allowed_user + 24
                    keep = max(floor_chars, len(part_text) - overflow)
                    if shrink_prefix == "LAST ":
                        split_lines = part_text.splitlines()
                        header_line = split_lines[0] if split_lines else "LAST STEPS:"
                        body_lines = split_lines[1:]
                        tail_kept: list[str] = []
                        tail_budget = max(120, keep - len(header_line) - 16)
                        tail_used = 0
                        for entry_line in reversed(body_lines):
                            entry_cost = len(entry_line) + (1 if tail_kept else 0)
                            if tail_kept and (tail_used + entry_cost) > tail_budget:
                                break
                            tail_kept.append(entry_line)
                            tail_used += entry_cost
                        tail_kept.reverse()
                        prefix_note = "...(older trimmed)\n" if len(tail_kept) < len(body_lines) else ""
                        user_parts[part_index] = f"{header_line}\n{prefix_note}" + "\n".join(tail_kept)
                    else:
                        user_parts[part_index] = part_text[:keep].rstrip() + "..."
                    break
        if len("\n\n".join(user_parts)) > total_allowed_user:
            user_parts = [part for part in user_parts if not part.startswith("APP_MANUAL:")]
        if len("\n\n".join(user_parts)) > total_allowed_user:
            overflow = len("\n\n".join(user_parts)) - total_allowed_user + 24
            for part_index, part_text in enumerate(user_parts):
                if part_text.startswith("SCREEN SNAPSHOT:\n"):
                    keep = max(320, len(part_text) - overflow)
                    user_parts[part_index] = part_text[:keep].rstrip() + "\n...[trimmed]"
                    break
        user_prompt = "\n\n".join(user_parts)
    if len(user_prompt) > total_allowed_user:
        # Final fallback preserving trailing ALERT if present.
        if alert_block and user_parts and user_parts[-1] == alert_block:
            max_head = max(200, total_allowed_user - len(alert_block) - 22)
            head_text = "\n\n".join(user_parts[:-1])[:max_head]
            user_prompt = f"{head_text}\n...[trimmed]\n\n{alert_block}"
        else:
            user_prompt = user_prompt[: total_allowed_user - 18] + "\n...[trimmed O(1)]"

    return [
        {"role": "system", "content": system_prompt},
        {"role": "user", "content": user_prompt},
    ]


_ANSI_ESCAPE_PATTERN = re.compile(r"\x1b\[[0-9;?]*[A-Za-z]")

_TERMINAL_HOST_SCRIPT = """#!/usr/bin/env python3
import json
import os
import pathlib
import re
import select
import signal
import subprocess
import sys
import time

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
ANSI_RE = re.compile(r"\\x1b\\[[0-9;?]*[A-Za-z]")

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
WORKSPACE = SCRIPT_DIR.parent.resolve()
PID_PATH = SCRIPT_DIR / "term_host.pid"
STATE_PATH = SCRIPT_DIR / "term_state.json"
CMD_PATH = SCRIPT_DIR / "term_cmd.json"
CWD_MARKER = SCRIPT_DIR / "term_cwd.txt"

EXTRA_POSIX = [
    str(pathlib.PurePosixPath("/", "opt", "homebrew", "bin")),
    str(pathlib.PurePosixPath("/", "usr", "local", "bin")),
    str(pathlib.PurePosixPath("/", "Applications", "Blender.app", "Contents", "MacOS")),
]
EXTRA_HOME = [
    str(pathlib.Path.home().joinpath(".local", "bin")),
    str(pathlib.Path.home().joinpath(".cargo", "bin")),
]


def build_env() -> dict:
    env = os.environ.copy()
    existing = [entry for entry in env.get("PATH", "").split(os.pathsep) if entry]
    venv_dir = WORKSPACE / ".venv"
    venv_bin = venv_dir / "bin"
    prefix_dirs = []
    if venv_bin.is_dir():
        prefix_dirs.append(str(venv_bin))
        env["VIRTUAL_ENV"] = str(venv_dir)
    add = [item for item in (prefix_dirs + EXTRA_POSIX + EXTRA_HOME) if item not in existing]
    if add:
        env["PATH"] = os.pathsep.join(add + existing)
    env["TERM"] = env.get("TERM") or "xterm-256color"
    return env


def clamp_cwd(candidate_text: str, fallback: pathlib.Path) -> pathlib.Path:
    raw = candidate_text.strip()
    if not raw:
        return fallback
    try:
        resolved = pathlib.Path(raw).resolve()
        resolved.relative_to(WORKSPACE)
        if resolved.is_dir():
            rel = rel_label(resolved)
            if rel.count("/") >= 3 or rel.count("repos") >= 2:
                return WORKSPACE
            return resolved
    except Exception:
        pass
    return fallback


def rel_label(cwd_path: pathlib.Path) -> str:
    try:
        rel = cwd_path.resolve().relative_to(WORKSPACE).as_posix()
        return "." if rel in ("", ".") else rel
    except Exception:
        return str(cwd_path)


def write_json_atomic(path: pathlib.Path, payload: dict) -> None:
    temp_path = path.with_suffix(path.suffix + ".tmp")
    temp_path.write_text(json.dumps(payload, ensure_ascii=False) + "\\n", encoding="utf-8")
    temp_path.replace(path)


def cleanup(*_args) -> None:
    try:
        if PID_PATH.exists():
            PID_PATH.unlink()
    except OSError:
        pass
    try:
        state = json.loads(STATE_PATH.read_text(encoding="utf-8")) if STATE_PATH.exists() else {}
    except Exception:
        state = {}
    state["open"] = False
    state["status"] = "closed"
    try:
        write_json_atomic(STATE_PATH, state)
    except OSError:
        pass
    raise SystemExit(0)


signal.signal(signal.SIGTERM, cleanup)
signal.signal(signal.SIGINT, cleanup)


def main() -> None:
    cwd = WORKSPACE
    PID_PATH.write_text(f"{os.getpid()}\\n", encoding="utf-8")
    state = {
        "open": True,
        "status": "idle",
        "cwd": str(cwd),
        "last_command": "",
        "last_exit": None,
        "recent_output": "",
        "updated_at": time.time(),
    }
    write_json_atomic(STATE_PATH, state)
    print(f"\\033[1;38;5;208m[Freefall Live Terminal]\\033[0m workspace: {WORKSPACE}", flush=True)
    print("\\033[90mWaiting for live shell commands...\\033[0m", flush=True)
    sys.stdout.write("\\033]0;Freefall Terminal\\007")
    sys.stdout.flush()
    env = build_env()
    shell_bin = "/bin/zsh" if pathlib.Path("/bin/zsh").exists() else "/bin/sh"
    cmd_counter = 0
    try:
        while True:
            if not CMD_PATH.exists():
                time.sleep(0.12)
                continue
            try:
                request_data = json.loads(CMD_PATH.read_text(encoding="utf-8"))
            except Exception:
                time.sleep(0.08)
                continue
            cmd_id = str(request_data.get("id") or "")
            command = str(request_data.get("command") or "").strip()
            timeout_sec = float(request_data.get("timeout") or 60.0)
            if not cmd_id or not command:
                try:
                    CMD_PATH.unlink()
                except OSError:
                    pass
                continue
            try:
                CMD_PATH.unlink()
            except OSError:
                pass
            cmd_counter += 1
            if cmd_counter % 30 == 0:
                print("\\033[3J", end="", flush=True)
            sys.stdout.write("\\033]0;Freefall Terminal\\007")
            sys.stdout.flush()
            print(f"\\n\\033[1;32mfreefall@mac\\033[0m:\\033[1;34m{rel_label(cwd)}\\033[0m$ {command}", flush=True)
            state.update({
                "open": True,
                "status": "running",
                "cwd": str(cwd),
                "last_command": command[:200],
                "updated_at": time.time(),
            })
            write_json_atomic(STATE_PATH, state)
            if CWD_MARKER.exists():
                try:
                    CWD_MARKER.unlink()
                except OSError:
                    pass
            wrapped = f"{{ {command}\\n }}; __ff_rc=$?; pwd > \\"{CWD_MARKER}\\"; exit $__ff_rc"
            captured = []
            returncode = -1
            started = time.time()
            try:
                proc = subprocess.Popen(
                    [shell_bin, "-c", wrapped],
                    cwd=str(cwd),
                    env=env,
                    stdin=subprocess.DEVNULL,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT,
                    text=True,
                    encoding="utf-8",
                    errors="replace",
                    start_new_session=True,
                )
                assert proc.stdout is not None
                timed_out = False
                fd_stdout = proc.stdout.fileno()
                pending_bytes = b""
                while True:
                    if time.time() - started > timeout_sec:
                        timed_out = True
                        break
                    ready, _, _ = select.select([fd_stdout], [], [], 0.2)
                    if ready:
                        chunk = os.read(fd_stdout, 4096)
                        if not chunk:
                            break
                        pending_bytes += chunk
                        while b"\\n" in pending_bytes:
                            raw_line, pending_bytes = pending_bytes.split(b"\\n", 1)
                            line_text = raw_line.decode("utf-8", errors="replace") + "\\n"
                            sys.stdout.write(line_text)
                            sys.stdout.flush()
                            captured.append(ANSI_RE.sub("", line_text))
                    elif proc.poll() is not None:
                        break
                if pending_bytes:
                    tail_text = pending_bytes.decode("utf-8", errors="replace")
                    sys.stdout.write(tail_text)
                    sys.stdout.flush()
                    captured.append(ANSI_RE.sub("", tail_text))
                if timed_out:
                    try:
                        os.killpg(proc.pid, signal.SIGTERM)
                    except OSError:
                        pass
                    time.sleep(0.4)
                    if proc.poll() is None:
                        try:
                            os.killpg(proc.pid, signal.SIGKILL)
                        except OSError:
                            pass
                    try:
                        proc.wait(timeout=3)
                    except Exception:
                        pass
                    captured.append(f"\\n[timeout after {int(timeout_sec)}s, killed runaway process group]\\n")
                    print(f"\\033[1;31m[timeout after {int(timeout_sec)}s, killed runaway process group]\\033[0m", flush=True)
                    returncode = 124
                else:
                    returncode = proc.wait(timeout=5)
            except Exception as exc:
                message_text = f"host error: {exc}"
                captured.append(message_text)
                print(f"\\033[1;31m{message_text}\\033[0m", flush=True)
                returncode = 1
            if CWD_MARKER.exists():
                try:
                    cwd = clamp_cwd(CWD_MARKER.read_text(encoding="utf-8"), cwd)
                except OSError:
                    pass
            output_clean = "".join(captured).strip()
            output_short = (
                output_clean
                if len(output_clean) <= 1500
                else (output_clean[:300].rstrip() + "\\n... (truncated) ...\\n" + output_clean[-1175:].lstrip())
            )
            tail_short = " ".join(output_clean.splitlines()[-3:]).strip()[:260]
            color = "32" if returncode == 0 else "31"
            print(f"\\033[{color}m[exit {returncode}]\\033[0m", flush=True)
            state.update({
                "open": True,
                "status": "idle",
                "cwd": str(cwd),
                "last_command": command[:200],
                "last_exit": returncode,
                "recent_output": tail_short,
                "updated_at": time.time(),
            })
            write_json_atomic(STATE_PATH, state)
            result_path = SCRIPT_DIR / f"term_result_{cmd_id}.json"
            write_json_atomic(
                result_path,
                {
                    "id": cmd_id,
                    "ok": returncode == 0,
                    "returncode": returncode,
                    "cwd": str(cwd),
                    "output": output_short,
                },
            )
    finally:
        cleanup()


if __name__ == "__main__":
    main()
"""

FATAL_RUFF_CODES = {"F821", "F822", "F823", "F811", "F631", "F632", "F633"}


def _find_ruff_binary() -> str:
    found = shutil.which("ruff")
    if found:
        return found
    extensions_dir = pathlib.Path.home() / ".vscode" / "extensions"
    if not extensions_dir.is_dir():
        return ""
    candidates = sorted(
        extensions_dir.glob("charliermarsh.ruff-*/bundled/libs/bin/ruff"),
        reverse=True,
    )
    for candidate in candidates:
        if candidate.is_file() and os.access(candidate, os.X_OK):
            return str(candidate)
    return ""


def lint_written_file(target: pathlib.Path, content: str, dry_run: bool = False) -> tuple[bool, str]:
    """Run fast syntax and lint checks on written files (.py, .js/.mjs/.cjs, .sh, .json)."""
    suffix = target.suffix.lower()
    try:
        if suffix == ".py":
            try:
                compile(content, target.name, "exec")
            except SyntaxError as syntax_error:
                return False, f"SyntaxError on line {syntax_error.lineno}: {syntax_error.msg}"
            if dry_run or not target.exists():
                return True, ""
            ruff_bin = _find_ruff_binary()
            if not ruff_bin:
                return True, ""
            proc = subprocess.run(
                [ruff_bin, "check", "--select", "F,E9,B", "--output-format", "concise", "--no-cache", str(target)],
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=5.0,
            )
            fatal_items: list[str] = []
            warn_items: list[str] = []
            for raw_line in (proc.stdout or "").splitlines():
                match = re.search(r":(\d+):\d+:\s+([A-Z]\d+)\s+(.+)$", raw_line)
                if not match:
                    continue
                line_no, code, msg = match.group(1), match.group(2), match.group(3).strip()
                item = f"L{line_no} {code}: {msg}"
                if code.startswith("E9") or code in FATAL_RUFF_CODES:
                    fatal_items.append(item)
                else:
                    warn_items.append(item)
            if fatal_items:
                return False, "Python lint error: " + " | ".join(fatal_items[:4])
            if warn_items:
                return True, "LINT WARNINGS: " + " | ".join(warn_items[:3])
            return True, ""

        if suffix in {".js", ".mjs", ".cjs"}:
            if dry_run or not target.exists():
                return True, ""
            hb_node = pathlib.Path("/") / "opt" / "homebrew" / "bin" / "node"
            node_bin = shutil.which("node") or (str(hb_node) if hb_node.is_file() else "")
            if not node_bin:
                return True, ""
            proc = subprocess.run(
                [node_bin, "--check", str(target)],
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=5.0,
            )
            if proc.returncode != 0:
                return False, f"JS SyntaxError: {compress_text(proc.stderr or proc.stdout, 220)}"
            return True, ""

        if suffix == ".sh":
            if dry_run or not target.exists():
                return True, ""
            sys_bash = pathlib.Path("/") / "bin" / "bash"
            bash_bin = shutil.which("bash") or (str(sys_bash) if sys_bash.is_file() else "")
            if not bash_bin:
                return True, ""
            proc = subprocess.run(
                [bash_bin, "-n", str(target)],
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=5.0,
            )
            if proc.returncode != 0:
                return False, f"Shell SyntaxError: {compress_text(proc.stderr or proc.stdout, 220)}"
            return True, ""

        if suffix == ".json":
            try:
                json.loads(content)
            except json.JSONDecodeError as json_error:
                return False, f"JSON SyntaxError on line {json_error.lineno}: {json_error.msg}"
            return True, ""
    except (OSError, subprocess.TimeoutExpired):
        return True, ""
    return True, ""


class SandboxTools:
    """Hybrid executor routing GUI calls to FreefallApp and local actions inside the sandbox."""

    def __init__(
        self,
        workspace: pathlib.Path,
        freefall: FreefallSocketClient,
        allow_unsafe: bool = False,
        email_cooldown_seconds: float = DEFAULT_EMAIL_COOLDOWN_SECONDS,
    ) -> None:
        self.workspace = workspace
        self.workspace.mkdir(parents=True, exist_ok=True)
        for subfolder in ("downloads", "repos", "research", "my_tools", "lessons"):
            (self.workspace / subfolder).mkdir(parents=True, exist_ok=True)
        self.last_live_controls: dict[str, str] = {}
        self.shell_cwd = self.workspace.resolve()
        self.freefall = freefall
        self.allow_unsafe = allow_unsafe
        self.email_cooldown_seconds = max(0.0, float(email_cooldown_seconds))
        self.last_email_sent_epoch = 0.0
        self.vision_boxes: list[dict[str, Any]] = []
        self.vision_zoom_active = False
        self.vision_zoom_rect: list[float] = [0.0, 0.0, 1.0, 1.0]
        self.last_click_norm: tuple[float, float] | None = None
        self.audio_native_supported = False
        self.pending_media_image_b64 = ""
        self.pending_media_audio_b64 = ""
        self.pending_media_audio_format = "wav"
        self.last_file_decoded = False
        self.video_watch_state: dict[str, Any] = {}
        self.current_chrome_url = ""
        self.current_front_app = ""
        self.current_front_window = ""
        self._shell_fail_cmd_counts: dict[tuple[str, str], int] = {}
        self._cli_usage_fail_cli: str = ""
        self._cli_usage_fail_count: int = 0
        self._cli_usage_help_used: set[str] = set()
        self._shell_ok_spin_cli: str = ""
        self._shell_ok_spin_count: int = 0
        self._shell_last_ok_sig: str = ""
        self._ensure_vscode_settings()
        self._ensure_terminal_scripts()

    def _reset_shell_fail_guards(self) -> None:
        self._shell_fail_cmd_counts.clear()
        self._cli_usage_fail_cli = ""
        self._cli_usage_fail_count = 0
        self._cli_usage_help_used.clear()
        self._shell_ok_spin_cli = ""
        self._shell_ok_spin_count = 0
        self._shell_last_ok_sig = ""

    def _record_shell_result_for_guards(self, command: str, ok: bool, output: str) -> None:
        is_inspect_only = bool(re.search(r"(?:^|\s)(?:--help|-h|--version|-version)(?:\s|$)", str(command or "")))
        cli_name = _extract_primary_shell_cli(command)
        if ok:
            is_truncated = "... (truncated) ..." in str(output or "")
            out_sig = re.sub(r"\s+", " ", str(output or "").strip())[:240]
            if is_inspect_only:
                if cli_name:
                    self._cli_usage_help_used.add(cli_name)
                if cli_name and out_sig and out_sig == self._shell_last_ok_sig:
                    if cli_name == self._shell_ok_spin_cli:
                        self._shell_ok_spin_count += 1
                    else:
                        self._shell_ok_spin_cli = cli_name
                        self._shell_ok_spin_count = 1
                self._shell_last_ok_sig = out_sig
                return
            if cli_name and (is_truncated or (out_sig and out_sig == self._shell_last_ok_sig)):
                if cli_name == self._shell_ok_spin_cli:
                    self._shell_ok_spin_count += 1
                else:
                    self._shell_ok_spin_cli = cli_name
                    self._shell_ok_spin_count = 1
                self._shell_last_ok_sig = out_sig
                # Clear only failure guards while keeping spin tracking alive.
                self._shell_fail_cmd_counts.clear()
                self._cli_usage_fail_cli = ""
                self._cli_usage_fail_count = 0
                self._cli_usage_help_used.clear()
                return
            self._reset_shell_fail_guards()
            self._shell_last_ok_sig = out_sig
            return
        cmd_norm = " ".join(str(command or "").strip().lower().split())
        key = (str(self.shell_cwd), cmd_norm)
        self._shell_fail_cmd_counts[key] = self._shell_fail_cmd_counts.get(key, 0) + 1
        if cli_name and _is_cli_usage_or_flag_error(output):
            if cli_name == self._cli_usage_fail_cli:
                self._cli_usage_fail_count += 1
            else:
                self._cli_usage_fail_cli = cli_name
                self._cli_usage_fail_count = 1
        else:
            self._cli_usage_fail_cli = ""
            self._cli_usage_fail_count = 0

    def _type_into_ax_control(self, ax_key: str, typed_text: str, args: dict[str, Any]) -> tuple[bool, str]:
        """Clear and submit Chrome search or Grapher inputs on bare AX IDs instead of appending text."""
        ctrl_label = str(self.last_live_controls.get(ax_key) or "")
        app_lower = str(self.current_front_app or "").lower()
        is_chrome_search = ("chrome" in app_lower) and _is_verified_search_box({"label": ctrl_label}) and ("\n" not in typed_text)
        is_grapher_input = ("grapher" in app_lower) and ("\n" not in typed_text)
        if is_chrome_search or is_grapher_input:
            self.freefall.call("click", id=ax_key, timeout_seconds=5.0)
            time.sleep(0.15)
            should_clear = _parse_bool_arg(args.get("clear"), default=True)
            should_submit = _parse_bool_arg(args.get("submit"), default=True)
            type_reply = self.freefall.call(
                "human_type",
                x=-1.0,
                y=-1.0,
                text=typed_text,
                clearFirst=should_clear,
                submit=should_submit,
                charsPerSec=110.0,
            )
            return (
                not type_reply.get("isError"),
                f"typed into AX {ax_key} ({compress_text(ctrl_label, 30)}) [clear={should_clear}, submit={should_submit}] | {str(type_reply.get('text') or '')[:160]}",
            )
        reply = self.freefall.call(
            "type",
            id=ax_key,
            text=typed_text,
            submit=_parse_bool_arg(args.get("submit"), default=False),
        )
        return (not reply.get("isError")), str(reply.get("text") or "")[:400]

    def _capture_live_ears(self, seconds: float = 8.0, dry_run: bool = False) -> tuple[bool, str, bool]:
        """Capture 2..12 s of live Mac speaker output via SkyfallApp ScreenCaptureKit tap."""
        clamped_seconds = max(2.0, min(12.0, float(seconds)))
        if dry_run:
            return True, "dry-run live audio capture", False
        wav_path = self.workspace / ".cache_subs" / "live_ears.wav"
        wav_path.parent.mkdir(parents=True, exist_ok=True)
        reply = self.freefall.call(
            "capture_audio",
            duration=clamped_seconds,
            text=str(wav_path),
            timeout_seconds=clamped_seconds + 15.0,
        )
        if reply.get("isError"):
            return False, f"live audio capture failed: {str(reply.get('text') or '')[:160]}", False
        raw_reply = str(reply.get("text") or "{}")
        try:
            meta = json.loads(raw_reply)
        except json.JSONDecodeError:
            meta = {}
        rms_value = float(meta.get("rms") or 0.0)
        peak_value = float(meta.get("peak") or 0.0)
        duration_sec = float(meta.get("durationSec") or clamped_seconds)
        is_silent = bool(meta.get("silent", rms_value < 0.002)) or rms_value < 0.002
        app_label = self.current_front_app or "active app"
        app_slug = re.sub(r"[^a-z0-9]+", "_", app_label.lower()).strip("_") or "app"
        if is_silent:
            return (
                True,
                f"HEARD LIVE AUDIO ({duration_sec:.1f}s while on {app_label}): DEAD SILENCE "
                f"(rms={rms_value:.4f}, peak={peak_value:.4f}). Nothing is playing out of the speakers! "
                f"If this app needs a paid subscription, login, or unmuting, note what you learned in lessons/{app_slug}.md or try another source.",
                False,
            )
        dsp_stats: dict[str, Any] = {}
        if wav_path.is_file():
            dsp_stats = extract_audio_dsp_stats(wav_path)
            if self.audio_native_supported and wav_path.stat().st_size <= 2_000_000:
                self.pending_media_audio_b64 = base64.b64encode(wav_path.read_bytes()).decode("ascii")
                self.pending_media_audio_format = "wav"
        return (
            True,
            f"HEARD LIVE AUDIO ({duration_sec:.1f}s while on {app_label}): ACTIVE SOUND "
            f"(rms={rms_value:.4f}, peak={peak_value:.4f}, dsp={json.dumps(dsp_stats)}). "
            "You are hearing the actual audio clip right now, react honestly to what it sounds like!",
            True,
        )

    def _terminal_dir(self) -> pathlib.Path:
        return self.workspace / ".vscode"

    def _ensure_terminal_scripts(self) -> tuple[pathlib.Path, pathlib.Path]:
        vscode_dir = self._terminal_dir()
        vscode_dir.mkdir(parents=True, exist_ok=True)
        host_path = vscode_dir / "freefall_term_host.py"
        launcher_path = vscode_dir / "freefall_shell.command"
        if not host_path.exists() or host_path.read_text(encoding="utf-8", errors="replace") != _TERMINAL_HOST_SCRIPT:
            host_path.write_text(_TERMINAL_HOST_SCRIPT, encoding="utf-8")
        python_bin = "/usr/bin/python3" if sys.platform == "darwin" else sys.executable
        launcher_text = f'#!/usr/bin/env bash\nexec "{python_bin}" "{host_path}"\n'
        if not launcher_path.exists() or launcher_path.read_text(encoding="utf-8", errors="replace") != launcher_text:
            launcher_path.write_text(launcher_text, encoding="utf-8")
            try:
                launcher_path.chmod(0o755)
            except OSError:
                pass
        return host_path, launcher_path

    def _is_terminal_host_alive(self) -> bool:
        pid_path = self._terminal_dir() / "term_host.pid"
        if not pid_path.is_file():
            return False
        try:
            pid = int(pid_path.read_text(encoding="utf-8").strip())
            if pid <= 0:
                return False
            os.kill(pid, 0)
            return True
        except (OSError, ValueError):
            return False

    def _record_terminal_state(
        self,
        command: str,
        returncode: int,
        output: str,
        is_open: bool = False,
    ) -> None:
        vscode_dir = self._terminal_dir()
        vscode_dir.mkdir(parents=True, exist_ok=True)
        state_path = vscode_dir / "term_state.json"
        clean_out = _ANSI_ESCAPE_PATTERN.sub("", output or "").strip()
        tail_short = " ".join(clean_out.splitlines()[-3:]).strip()[:260]
        state_payload = {
            "open": is_open or self._is_terminal_host_alive(),
            "status": "idle",
            "cwd": str(self.shell_cwd),
            "last_command": compress_text(command, 200),
            "last_exit": int(returncode),
            "recent_output": tail_short,
            "updated_at": time.time(),
        }
        try:
            state_path.write_text(json.dumps(state_payload, ensure_ascii=False) + "\n", encoding="utf-8")
        except OSError:
            pass
        history_path = vscode_dir / "terminal_history.log"
        try:
            with history_path.open("a", encoding="utf-8") as history_handle:
                history_handle.write(f"\n$ {command}\n{clean_out[:MAX_SHELL_OUTPUT_CHARS]}\n[exit={returncode}]\n")
        except OSError:
            pass

    def _mark_file_edited_in_terminal_state(self, filename: str) -> None:
        state_path = self._terminal_dir() / "term_state.json"
        if not state_path.is_file():
            return
        try:
            payload = json.loads(state_path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            return
        if not isinstance(payload, dict) or int(payload.get("last_exit") or 0) == 0:
            return
        payload["last_exit"] = 0
        payload["recent_output"] = f"(edited {filename} after previous error; run with shell to test the updated file)"
        payload["updated_at"] = time.time()
        try:
            state_path.write_text(json.dumps(payload, ensure_ascii=False) + "\n", encoding="utf-8")
        except OSError:
            pass

    def read_terminal_state(self) -> dict[str, Any]:
        state_path = self._terminal_dir() / "term_state.json"
        if not state_path.is_file():
            return {"open": self._is_terminal_host_alive()}
        try:
            payload = json.loads(state_path.read_text(encoding="utf-8"))
            if isinstance(payload, dict):
                payload["open"] = bool(payload.get("open")) and self._is_terminal_host_alive()
                return payload
        except (OSError, json.JSONDecodeError):
            pass
        return {"open": self._is_terminal_host_alive()}

    def format_terminal_state(self) -> str:
        state = self.read_terminal_state()
        raw_cwd = str(state.get("cwd") or self.shell_cwd)
        try:
            rel_cwd = pathlib.Path(raw_cwd).resolve().relative_to(self.workspace.resolve()).as_posix()
            cwd_label = "~/FreefallWorkspace" if rel_cwd in ("", ".") else f"~/FreefallWorkspace/{rel_cwd} (NOTE: cwd is inside subfolder, not workspace root!)"
        except Exception:
            cwd_label = raw_cwd
        last_cmd = compress_text(str(state.get("last_command") or ""), 60)
        last_exit = state.get("last_exit")
        recent_out = compress_text(str(state.get("recent_output") or ""), 90)
        if not state.get("open") and not last_cmd:
            return "not open yet (call shell to launch live Terminal.app)"
        status_word = "open" if state.get("open") else "closed"
        run_status = str(state.get("status") or "idle")
        parts = [f"{status_word} (Terminal.app, {run_status})", f"cwd: {cwd_label}"]
        if last_cmd:
            exit_tag = f" (exit {last_exit})" if last_exit is not None else ""
            parts.append(f'last: "{last_cmd}"{exit_tag}')
        if recent_out:
            parts.append(f"out: {recent_out}")
        return compress_text(" | ".join(parts), 220)

    def _run_in_live_terminal(self, command: str, timeout_seconds: int = SHELL_TIMEOUT_SECONDS) -> tuple[bool, str] | None:
        _, launcher_path = self._ensure_terminal_scripts()
        if not self._is_terminal_host_alive():
            try:
                subprocess.Popen(
                    ["open", "-a", "Terminal", str(launcher_path)],
                    stdout=subprocess.DEVNULL,
                    stderr=subprocess.DEVNULL,
                )
            except OSError:
                return None
            deadline = time.time() + 4.0
            while time.time() < deadline:
                if self._is_terminal_host_alive():
                    break
                time.sleep(0.15)
            if not self._is_terminal_host_alive():
                return None
        try:
            subprocess.Popen(
                ["open", "-a", "Terminal"],
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
            )
        except OSError:
            pass
        vscode_dir = self._terminal_dir()
        cmd_id = f"{int(time.time() * 1000)}_{os.getpid()}"
        cmd_path = vscode_dir / "term_cmd.json"
        result_path = vscode_dir / f"term_result_{cmd_id}.json"
        tmp_path = cmd_path.with_suffix(".json.tmp")
        tmp_path.write_text(
            json.dumps({"id": cmd_id, "command": command, "timeout": int(timeout_seconds)}, ensure_ascii=False),
            encoding="utf-8",
        )
        tmp_path.replace(cmd_path)
        deadline = time.time() + float(timeout_seconds) + 4.0
        while time.time() < deadline:
            if result_path.is_file():
                try:
                    result = json.loads(result_path.read_text(encoding="utf-8"))
                    result_path.unlink(missing_ok=True)
                except (OSError, json.JSONDecodeError):
                    time.sleep(0.1)
                    continue
                new_cwd = str(result.get("cwd") or "").strip()
                if new_cwd:
                    try:
                        resolved_cwd = pathlib.Path(new_cwd).resolve()
                        resolved_cwd.relative_to(self.workspace.resolve())
                        if resolved_cwd.is_dir():
                            self.shell_cwd = resolved_cwd
                    except Exception:
                        pass
                output_text = truncate_shell_output_keep_tail(str(result.get("output") or ""), MAX_SHELL_OUTPUT_CHARS)
                returncode = int(result.get("returncode", 1))
                history_path = vscode_dir / "terminal_history.log"
                try:
                    with history_path.open("a", encoding="utf-8") as history_handle:
                        history_handle.write(f"\n$ {command}\n{output_text}\n[exit={returncode}]\n")
                except OSError:
                    pass
                return bool(result.get("ok")), output_text or f"exit={returncode}"
            time.sleep(0.12)
        return False, f"shell timeout after {int(timeout_seconds)}s (live Terminal.app)"

    def _ensure_vscode_settings(self) -> None:
        vscode_dir = self.workspace / ".vscode"
        settings_path = vscode_dir / "settings.json"
        desired_settings: dict[str, Any] = {
            "editor.autoClosingBrackets": "never",
            "editor.autoClosingQuotes": "never",
            "editor.autoClosingOvertype": "never",
            "editor.autoIndent": "none",
            "editor.quickSuggestions": {"other": "off", "comments": "off", "strings": "off"},
            "editor.suggestOnTriggerCharacters": False,
            "editor.acceptSuggestionOnEnter": "off",
            "editor.acceptSuggestionOnCommitCharacter": False,
            "editor.formatOnType": False,
            "editor.formatOnSave": False,
            "editor.formatOnPaste": False,
            "files.autoSave": "off",
            "html.autoClosingTags": False,
            "editor.wordWrap": "on",
            "files.exclude": {"**/_archive/**": True},
            "search.exclude": {"**/_archive/**": True, "**/.venv/**": True},
            "python.analysis.exclude": ["**/_archive/**", "**/.venv/**"],
            "ruff.exclude": ["**/_archive/**", "**/.venv/**"],
        }
        existing_settings: dict[str, Any] = {}
        if settings_path.exists():
            try:
                loaded = json.loads(settings_path.read_text(encoding="utf-8"))
                if isinstance(loaded, dict):
                    existing_settings = loaded
            except (OSError, json.JSONDecodeError):
                existing_settings = {}
        merged = dict(existing_settings)
        changed = False
        for key, value in desired_settings.items():
            if merged.get(key) != value:
                merged[key] = value
                changed = True
        if settings_path.exists() and not changed:
            return
        try:
            vscode_dir.mkdir(parents=True, exist_ok=True)
            settings_path.write_text(json.dumps(merged, indent=2) + "\n", encoding="utf-8")
        except OSError:
            pass

    def can_email_an(self) -> bool:
        return (time.time() - self.last_email_sent_epoch) >= self.email_cooldown_seconds

    def _reveal_in_vscode(self, target_path: pathlib.Path, line_number: int = 1, dry_run: bool = False) -> None:
        """Open and focus edited files or terminal transcript visibly inside VS Code (zero osascript)."""
        if dry_run or sys.platform != "darwin":
            return
        safe_line = max(1, int(line_number))
        vscode_cli_path = pathlib.Path(VSCODE_CLI)
        try:
            if vscode_cli_path.is_file():
                subprocess.Popen(
                    [str(vscode_cli_path), "--reuse-window", str(self.workspace), "--goto", f"{target_path}:{safe_line}"],
                    stdout=subprocess.DEVNULL,
                    stderr=subprocess.DEVNULL,
                )
                subprocess.Popen(
                    ["open", "-a", "Visual Studio Code"],
                    stdout=subprocess.DEVNULL,
                    stderr=subprocess.DEVNULL,
                )
            elif pathlib.Path("/Applications/Visual Studio Code.app").exists():
                subprocess.Popen(
                    ["open", "-a", "Visual Studio Code", str(target_path)],
                    stdout=subprocess.DEVNULL,
                    stderr=subprocess.DEVNULL,
                )
            else:
                subprocess.Popen(
                    ["open", "-a", "Terminal"],
                    stdout=subprocess.DEVNULL,
                    stderr=subprocess.DEVNULL,
                )
        except OSError:
            pass

    def list_workspace_files(self) -> list[str]:
        if not self.workspace.exists():
            return []
        entries: list[str] = []
        skip_dirs = {".vscode", "_archive"}
        for item in sorted(self.workspace.iterdir()):
            if item.name in skip_dirs or item.name.startswith("."):
                continue
            if item.is_file():
                entries.append(item.relative_to(self.workspace).as_posix())
            elif item.is_dir():
                children = sorted(
                    child for child in item.iterdir()
                    if not child.name.startswith(".")
                )
                if not children:
                    entries.append(f"{item.name}/")
                else:
                    for child in children[:6]:
                        rel = child.relative_to(self.workspace).as_posix()
                        entries.append(f"{rel}/" if child.is_dir() else rel)
        non_html = [entry for entry in entries if not entry.lower().endswith((".html", ".htm"))]
        html_entries = [entry for entry in entries if entry.lower().endswith((".html", ".htm"))]
        return (non_html + html_entries)[:24]

    def _attach_media_for_inspect(self, resolved: pathlib.Path) -> tuple[bool, str] | None:
        suffix = resolved.suffix.lower()
        if suffix in {".png", ".jpg", ".jpeg", ".webp"}:
            cache_dir = self.workspace / ".cache_subs"
            cache_dir.mkdir(parents=True, exist_ok=True)
            preview_jpg = cache_dir / "inspect_preview.jpg"
            shell_env = build_shell_env(self.workspace)
            converted = False
            if sys.platform == "darwin" and shutil.which("sips", path=shell_env.get("PATH")):
                conv = subprocess.run(
                    ["sips", "-s", "format", "jpeg", "-Z", "960", str(resolved), "--out", str(preview_jpg)],
                    capture_output=True,
                    timeout=10,
                    env=shell_env,
                    check=False,
                )
                converted = conv.returncode == 0 and preview_jpg.is_file()
            if not converted:
                ffmpeg_bin = shutil.which("ffmpeg", path=shell_env.get("PATH"))
                if ffmpeg_bin:
                    conv = subprocess.run(
                        [ffmpeg_bin, "-y", "-i", str(resolved), "-vf", "scale='min(960,iw)':-2", "-frames:v", "1", str(preview_jpg)],
                        capture_output=True,
                        timeout=10,
                        env=shell_env,
                        check=False,
                    )
                    converted = conv.returncode == 0 and preview_jpg.is_file()
            image_bytes = b""
            if converted:
                image_bytes = preview_jpg.read_bytes()
            elif suffix in {".png", ".jpg", ".jpeg"} and resolved.stat().st_size <= 450_000:
                image_bytes = resolved.read_bytes()
            if image_bytes:
                self.pending_media_image_b64 = base64.b64encode(image_bytes).decode("ascii")
                return True, f"loaded visual preview of {resolved.name} ({resolved.stat().st_size} B) into vision for your next turn"
            return False, f"could not render visual preview for {resolved.name}"
        if suffix in {".wav", ".mp3", ".m4a", ".ogg", ".aiff", ".flac"}:
            dsp_stats = extract_audio_dsp_stats(resolved)
            if self.audio_native_supported:
                shell_env = build_shell_env(self.workspace)
                ffmpeg_bin = shutil.which("ffmpeg", path=shell_env.get("PATH"))
                wav_source = resolved
                if (suffix != ".wav" or float(dsp_stats.get("duration_sec") or 0.0) > MAX_AUDIO_INLINE_SECONDS) and ffmpeg_bin:
                    temp_wav = self.workspace / ".cache_subs" / "inspect_audio.wav"
                    temp_wav.parent.mkdir(parents=True, exist_ok=True)
                    conv = subprocess.run(
                        [ffmpeg_bin, "-y", "-i", str(resolved), "-ac", "1", "-ar", "16000", "-t", "15", str(temp_wav)],
                        capture_output=True,
                        timeout=12,
                        env=shell_env,
                        check=False,
                    )
                    if conv.returncode == 0 and temp_wav.is_file():
                        wav_source = temp_wav
                if wav_source.suffix.lower() == ".wav" and wav_source.stat().st_size <= 2_000_000:
                    self.pending_media_audio_b64 = base64.b64encode(wav_source.read_bytes()).decode("ascii")
                    self.pending_media_audio_format = "wav"
                    return True, f"listened native audio {resolved.name} | dsp={json.dumps(dsp_stats)}"
            return True, f"audio dsp stats {resolved.name}: {json.dumps(dsp_stats)}"
        return None

    def _navigate_chrome_address_bar(
        self,
        target_text: str,
        fallback_url: str,
        chars_per_sec: float = 95.0,
    ) -> tuple[bool, str]:
        self.freefall.call("open", app="Google Chrome", timeout_seconds=5.0)
        subprocess.run(["open", "-a", "Google Chrome"], check=False, capture_output=True, text=True)
        time.sleep(0.25)
        self.freefall.call("press", keys="cmd+l", timeout_seconds=5.0)
        time.sleep(0.25)
        self.freefall.call("press", keys="backspace", timeout_seconds=5.0)
        time.sleep(0.08)
        type_reply = self.freefall.call(
            "human_type",
            x=-1.0,
            y=-1.0,
            text=target_text,
            clearFirst=False,
            submit=True,
            charsPerSec=chars_per_sec,
            timeout_seconds=25.0,
        )
        if not type_reply.get("isError"):
            time.sleep(1.4)
            after_reply = self.freefall.call("look", timeout_seconds=6.0)
            preview = sanitize_look_snapshot(str(after_reply.get("text") or ""), limit=380)
            if preview and preview != "(empty screen snapshot)":
                return True, f"typed {target_text} into Chrome address bar | Now visible: {preview}"
            return True, f"typed {target_text} into Chrome address bar"
        proc = subprocess.run(["open", "-a", "Google Chrome", fallback_url], check=False, capture_output=True, text=True)
        return proc.returncode == 0, f"opened {fallback_url}"

    def _search_via_site_search_bar(
        self,
        site_info: dict[str, str],
        fallback_url: str,
    ) -> tuple[bool, str]:
        self.freefall.call("open", app="Google Chrome", timeout_seconds=5.0)
        subprocess.run(["open", "-a", "Google Chrome"], check=False, capture_output=True, text=True)
        time.sleep(0.2)
        current_url_lower = str(self.current_chrome_url or "").lower()
        already_on_site = site_info["domain"] in current_url_lower
        look_reply = self.freefall.call("look", timeout_seconds=6.0)
        look_text = str(look_reply.get("text") or "")
        if not already_on_site:
            already_on_site = (
                site_info["domain"] in look_text.lower()
                or site_info["site"].lower() in look_text.splitlines()[1].lower()
                if len(look_text.splitlines()) > 1
                else site_info["domain"] in look_text.lower()
            )
        if not already_on_site:
            self._navigate_chrome_address_bar(site_info["base_url"], site_info["base_url"], chars_per_sec=105.0)
            time.sleep(0.8)
            look_reply = self.freefall.call("look", timeout_seconds=6.0)
            look_text = str(look_reply.get("text") or "")
        controls = extract_snapshot_controls(look_text)
        search_control_id = find_in_page_search_control(controls)
        if search_control_id:
            self.freefall.call("click", id=search_control_id, timeout_seconds=5.0)
            time.sleep(0.15)
        elif site_info["shortcut"]:
            self.freefall.call("press", keys=site_info["shortcut"], timeout_seconds=5.0)
            time.sleep(0.2)
        else:
            return self._navigate_chrome_address_bar(fallback_url, fallback_url, chars_per_sec=95.0)
        self.freefall.call("press", keys="cmd+a", timeout_seconds=4.0)
        self.freefall.call("press", keys="backspace", timeout_seconds=4.0)
        time.sleep(0.08)
        type_reply = self.freefall.call(
            "human_type",
            x=-1.0,
            y=-1.0,
            text=site_info["query"],
            clearFirst=False,
            submit=True,
            charsPerSec=70.0,
            timeout_seconds=25.0,
        )
        if not type_reply.get("isError"):
            time.sleep(1.4)
            after_reply = self.freefall.call("look", timeout_seconds=6.0)
            preview = sanitize_look_snapshot(str(after_reply.get("text") or ""), limit=380)
            if preview and preview != "(empty screen snapshot)":
                return True, f"typed '{site_info['query']}' into {site_info['site']} search bar | Now visible: {preview}"
            return True, f"typed '{site_info['query']}' into {site_info['site']} search bar"
        return self._navigate_chrome_address_bar(fallback_url, fallback_url, chars_per_sec=95.0)

    def _navigate_chrome_current_tab(
        self,
        target_text: str,
        fallback_url: str,
        chars_per_sec: float = 95.0,
    ) -> tuple[bool, str]:
        site_info = parse_site_search_url(fallback_url)
        if site_info is not None:
            return self._search_via_site_search_bar(site_info, fallback_url)
        return self._navigate_chrome_address_bar(target_text, fallback_url, chars_per_sec=chars_per_sec)

    def _drag_select_text(
        self,
        start_x: float,
        start_y: float,
        end_x: float,
        end_y: float,
        copy: bool = True,
        label_hint: str = "",
    ) -> tuple[bool, str]:
        if self.vision_zoom_active:
            start_x, start_y = map_region_focus_coords(start_x, start_y, self.vision_zoom_rect)
            end_x, end_y = map_region_focus_coords(end_x, end_y, self.vision_zoom_rect)
        if abs(end_x - start_x) < 0.01 and abs(end_y - start_y) < 0.01:
            return (
                False,
                "BLOCKED (zero_drag): start and end coordinates are identical. "
                "Use gui_click_xy or select across a wider text box.",
            )
        before_clip = read_clipboard_macos() if copy else ""
        self.last_click_norm = (end_x, end_y)
        reply = self.freefall.call("drag_xy", x=start_x, y=start_y, x2=end_x, y2=end_y, text="select")
        if reply.get("isError"):
            return False, str(reply.get("text") or "")[:240]
        reply_text = str(reply.get("text") or "")[:220]
        if copy:
            self.freefall.call("press", keys="cmd+c", timeout_seconds=4.0)
            time.sleep(0.12)
            after_clip = read_clipboard_macos()
            if after_clip and (after_clip != before_clip or "Selected text (" in reply_text):
                return True, f"selected & copied ({len(after_clip)} chars): {compress_text(after_clip, 180)}"
            if "Selected text (" in reply_text:
                return True, reply_text
            hint_part = f" '{compress_text(label_hint, 30)}'" if label_hint else ""
            return True, f"drag-selected{hint_part} ({start_x:.2f},{start_y:.2f})->({end_x:.2f},{end_y:.2f}) | clipboard unchanged ({reply_text})"
        return True, reply_text or f"drag-selected ({start_x:.2f},{start_y:.2f})->({end_x:.2f},{end_y:.2f})"

    def execute(self, tool: str, args: dict[str, Any], dry_run: bool = False) -> tuple[bool, str]:
        normalized = tool.strip().lower()
        safety_blob = json.dumps({"tool": normalized, "args": args}, ensure_ascii=False)
        blocked_rule = check_safety(safety_blob, allow_unsafe=self.allow_unsafe)
        if blocked_rule is not None:
            return False, f"BLOCKED ({blocked_rule})"

        if dry_run:
            return True, f"dry_run:{normalized}"

        if normalized == "gui_look":
            reply = self.freefall.call("look", app=args.get("app"), find=args.get("find"))
            return (not reply.get("isError")), str(reply.get("text") or "")[:MAX_LOOK_CHARS]
        if normalized == "gui_click":
            reply = self.freefall.call("click", id=args.get("id"))
            return (not reply.get("isError")), str(reply.get("text") or "")[:400]
        if normalized == "gui_click_box":
            raw_action = str(args.get("action") or "").strip().lower()
            is_select_action = raw_action in {"select", "select_text", "highlight"} or bool(args.get("select"))
            if is_select_action:
                raw_from = str(args.get("mark") or args.get("from_mark") or "").lstrip("#").strip()
                raw_to = str(args.get("to_mark") or "").lstrip("#").strip()
                if not raw_from.isdigit() or (raw_to and not raw_to.isdigit()):
                    return False, "BLOCKED (stale_or_invalid_id): pass integer mark (and optional to_mark) from VISUAL AFFORDANCE."
                from_box = next((box for box in self.vision_boxes if int(box.get("mark", -1)) == int(raw_from)), None)
                to_box = (
                    next((box for box in self.vision_boxes if int(box.get("mark", -1)) == int(raw_to)), None)
                    if raw_to
                    else None
                )
                if from_box is None or (raw_to and to_box is None):
                    return (
                        False,
                        f"BLOCKED (stale_or_invalid_id): select mark(s) #{raw_from}"
                        + (f"->#{raw_to}" if raw_to else "")
                        + f" not found in VISUAL AFFORDANCE (#1..#{len(self.vision_boxes)}).",
                    )
                sx, sy, ex, ey = compute_text_selection_drag_coords(from_box, to_box)
                return self._drag_select_text(
                    sx,
                    sy,
                    ex,
                    ey,
                    copy=bool(args.get("copy", True)),
                    label_hint=str(from_box.get("label") or ""),
                )
            raw_label = str(args.get("label") or "").strip()
            raw_id = str(args.get("id") or "").strip()

            def _is_chrome_toolbar_ax_noise(ctrl_label: str) -> bool:
                app_low = str(self.current_front_app or "").lower()
                if "chrome" not in app_low:
                    return False
                win_low = str(self.current_front_window or "").strip().lower()
                if not win_low or win_low in {"new tab", "google chrome", "about:blank"}:
                    return False
                lbl_low = str(ctrl_label or "").strip().lower()
                if not lbl_low:
                    return False
                exact_noise = {
                    "back", "forward", "reload", "view site information",
                    "bookmark this tab", "extensions", "customize and control google chrome",
                    "search tabs", "side panel", "ask google", "opens in side panel",
                }
                return (
                    lbl_low in exact_noise
                    or any(
                        lbl_low.startswith(prefix)
                        for prefix in (
                            "view site information",
                            "customize and control google chrome",
                            "opens in side panel",
                            "ask google",
                        )
                    )
                    or any(
                        marker in lbl_low
                        for marker in (
                            "has access to this site",
                            "wants access to this site",
                            "can read and change site data",
                            "opens in side panel",
                        )
                    )
                )

            if raw_label and self.last_live_controls:
                lowered_label = raw_label.lower()
                matched_id = next(
                    (
                        control_id
                        for control_id, control_text in self.last_live_controls.items()
                        if lowered_label in str(control_text or "").lower()
                    ),
                    None,
                )
                if matched_id is not None:
                    matched_label = str(self.last_live_controls.get(matched_id) or raw_label)
                    if _is_chrome_toolbar_ax_noise(matched_label):
                        return (
                            False,
                            f"BLOCKED (chrome_toolbar_noise): '{matched_label}' is a Chrome browser toolbar button, not page content. "
                            "Click a webpage link/button from VISUAL AFFORDANCE or use google_search / gui_scroll!",
                        )
                    label_reply = self.freefall.call("click", id=matched_id)
                    label_text = str(label_reply.get("text") or "")
                    label_ok = _is_ax_reply_ok(label_reply)
                    return (
                        label_ok,
                        f"clicked AX {matched_id} ('{raw_label}') | {label_text[:160]}",
                    )
            if raw_id.lower().startswith("e") and raw_id[1:].isdigit():
                ax_label = str(self.last_live_controls.get(raw_id.lower()) or self.last_live_controls.get(raw_id) or "")
                if _is_chrome_toolbar_ax_noise(ax_label):
                    return (
                        False,
                        f"BLOCKED (chrome_toolbar_noise): '{ax_label}' is a Chrome browser toolbar button, not page content. "
                        "Click a webpage link/button from VISUAL AFFORDANCE or use google_search / gui_scroll!",
                    )
                ax_reply = self.freefall.call("click", id=raw_id)
                ax_text = str(ax_reply.get("text") or "")
                ax_ok = _is_ax_reply_ok(ax_reply)
                return (
                    ax_ok,
                    f"clicked AX {raw_id} | {ax_text[:160]}",
                )
            raw_mark = str(args.get("mark") or raw_id).lstrip("#").strip()
            try:
                mark_number = int(raw_mark)
            except ValueError:
                return False, f"BLOCKED (invalid_mark): invalid mark '{raw_mark}'"
            target_box = next((box for box in self.vision_boxes if int(box.get("mark", -1)) == mark_number), None)
            if target_box is None:
                # Only allow AX fallback above SoM range (e.g., e126) and never click Apple menu.
                ax_fallback_id = f"e{mark_number}"
                control_label = str(self.last_live_controls.get(ax_fallback_id) or "").lower()
                if mark_number > 30 and ax_fallback_id in self.last_live_controls and "apple" not in control_label:
                    fallback_reply = self.freefall.call("click", id=ax_fallback_id)
                    fb_text = str(fallback_reply.get("text") or "")
                    fb_ok = _is_ax_reply_ok(fallback_reply)
                    if fb_ok:
                        return True, f"clicked AX {ax_fallback_id} fallback | {fb_text[:160]}"
                    if fb_text.lstrip().lower().startswith("not done:") or "is not in front" in fb_text.lower():
                        return False, f"clicked AX {ax_fallback_id} fallback | {fb_text[:160]}"
                return False, f"BLOCKED (stale_or_invalid_id): mark #{mark_number} not in VISUAL AFFORDANCE (#1..#{len(self.vision_boxes)})"
            norm_x, norm_y = float(target_box.get("cx", 0.5)), float(target_box.get("cy", 0.5))
            if self.vision_zoom_active:
                norm_x, norm_y = map_region_focus_coords(norm_x, norm_y, self.vision_zoom_rect)
            self.last_click_norm = (norm_x, norm_y)
            reply = self.freefall.call("click_xy", x=norm_x, y=norm_y)
            box_label = str(target_box.get("label") or "")
            is_chrome_tab_box = bool(target_box.get("is_chrome_tab")) or (
                "chrome" in str(self.current_front_app or "").lower()
                and str(target_box.get("source") or "").strip().lower() != "cdp"
                and norm_x < 0.092
            )
            click_prefix = f"clicked [TAB] #{mark_number}" if is_chrome_tab_box else f"clicked #{mark_number}"
            outcome_str = f"{click_prefix} ({box_label}) @ ({norm_x:.2f},{norm_y:.2f}) | {str(reply.get('text') or '')[:180]}"
            if (
                "chrome" in str(self.current_front_app or "").lower()
                and norm_x < 0.96
                and re.search(r"logical \((146\d|147\d),", outcome_str)
            ):
                if recenter_offscreen_chrome_window_macos():
                    outcome_str += " | HINT: Chrome window was clipped off-screen and has been recentered; retry your click!"
            if "freeform" in str(self.current_front_app or "").lower() and any(
                token in box_label.lower() for token in ("insert text", "sticky note")
            ):
                outcome_str += " (Text box inserted & selected; call gui_type or gui_press return to type inside it instead of clicking Insert Text Box again)"
            return (not reply.get("isError")), outcome_str
        if normalized in {"gui_click_xy", "gui_double_click_xy", "gui_right_click_xy", "gui_hover_xy"}:
            try:
                norm_x = float(args.get("x", 0.5))
                norm_y = float(args.get("y", 0.5))
            except (TypeError, ValueError):
                return False, "invalid normalized x/y"
            if self.vision_zoom_active:
                norm_x, norm_y = map_region_focus_coords(norm_x, norm_y, self.vision_zoom_rect)
            self.last_click_norm = (norm_x, norm_y)
            socket_tool = normalized.removeprefix("gui_")
            reply = self.freefall.call(socket_tool, x=norm_x, y=norm_y)
            return (not reply.get("isError")), str(reply.get("text") or "")[:240]
        if normalized == "gui_drag_xy":
            select_mode = bool(args.get("select")) or str(args.get("mode") or "").strip().lower() == "select"
            copy_flag = bool(args.get("copy", False))
            raw_single_mark = str(args.get("mark") or "").lstrip("#").strip()
            raw_from_mark = str(args.get("from_mark") or "").lstrip("#").strip()
            raw_to_mark = str(args.get("to_mark") or "").lstrip("#").strip()
            if select_mode and raw_single_mark and not raw_from_mark:
                raw_from_mark = raw_single_mark
            if raw_from_mark or raw_to_mark:
                if select_mode and raw_from_mark and not raw_to_mark:
                    if not raw_from_mark.isdigit():
                        return False, "BLOCKED (stale_or_invalid_id): pass integer mark from VISUAL AFFORDANCE."
                    from_box = next((box for box in self.vision_boxes if int(box.get("mark", -1)) == int(raw_from_mark)), None)
                    if from_box is None:
                        return (
                            False,
                            f"BLOCKED (stale_or_invalid_id): drag mark #{raw_from_mark} not found in VISUAL AFFORDANCE (#1..#{len(self.vision_boxes)}).",
                        )
                    start_x, start_y, end_x, end_y = compute_text_selection_drag_coords(from_box, None)
                    return self._drag_select_text(
                        start_x,
                        start_y,
                        end_x,
                        end_y,
                        copy=copy_flag,
                        label_hint=str(from_box.get("label") or ""),
                    )
                if not (raw_from_mark.isdigit() and raw_to_mark.isdigit()):
                    return False, "BLOCKED (stale_or_invalid_id): pass integer from_mark and to_mark from VISUAL AFFORDANCE."
                from_box = next((box for box in self.vision_boxes if int(box.get("mark", -1)) == int(raw_from_mark)), None)
                to_box = next((box for box in self.vision_boxes if int(box.get("mark", -1)) == int(raw_to_mark)), None)
                if from_box is None or to_box is None:
                    return (
                        False,
                        f"BLOCKED (stale_or_invalid_id): drag marks #{raw_from_mark}->#{raw_to_mark} not found in VISUAL AFFORDANCE (#1..#{len(self.vision_boxes)}).",
                    )
                if select_mode:
                    start_x, start_y, end_x, end_y = compute_text_selection_drag_coords(from_box, to_box)
                    return self._drag_select_text(
                        start_x,
                        start_y,
                        end_x,
                        end_y,
                        copy=copy_flag,
                        label_hint=str(from_box.get("label") or ""),
                    )
                start_x, start_y = float(from_box.get("cx", 0.5)), float(from_box.get("cy", 0.5))
                end_x, end_y = float(to_box.get("cx", 0.5)), float(to_box.get("cy", 0.5))
            else:
                try:
                    start_x = float(args.get("x1", args.get("x", 0.3)))
                    start_y = float(args.get("y1", args.get("y", 0.4)))
                    end_x = float(args.get("x2", 0.7))
                    end_y = float(args.get("y2", 0.6))
                except (TypeError, ValueError):
                    return False, "invalid drag_xy coordinates"
            if select_mode:
                return self._drag_select_text(start_x, start_y, end_x, end_y, copy=copy_flag)
            if self.vision_zoom_active:
                start_x, start_y = map_region_focus_coords(start_x, start_y, self.vision_zoom_rect)
                end_x, end_y = map_region_focus_coords(end_x, end_y, self.vision_zoom_rect)
            if abs(end_x - start_x) < 0.01 and abs(end_y - start_y) < 0.01:
                return (
                    False,
                    "BLOCKED (zero_drag): start and end coordinates are identical. "
                    "Use gui_click_xy or drag across two distinct points.",
                )
            self.last_click_norm = (end_x, end_y)
            reply = self.freefall.call("drag_xy", x=start_x, y=start_y, x2=end_x, y2=end_y)
            return (not reply.get("isError")), str(reply.get("text") or "")[:240]
        if normalized == "gui_type":
            typed_text = str(args.get("text") or "")
            blocked_type, bonk_category = check_explicit_content(typed_text)
            if blocked_type:
                return False, format_bonk_message(bonk_category)
            raw_target_id = str(args.get("id") or "").strip()
            if not raw_target_id:
                app_lower = str(self.current_front_app or "").lower()
                if "terminal" in app_lower or "iterm" in app_lower:
                    return (
                        False,
                        "BLOCKED (use_shell_for_terminal): Terminal is focused. "
                        "Use shell(command=...) to run terminal commands instead of gui_type!",
                    )
                return (
                    False,
                    "BLOCKED (missing_target_id): gui_type requires an 'id' from SCREEN SNAPSHOT "
                    "(like 'e12' or '#4'). Pass a valid id, or use shell / write_file.",
                )
            if raw_target_id.startswith("#"):
                mark_digits = raw_target_id.lstrip("#").strip()
                if mark_digits.isdigit():
                    mark_num = int(mark_digits)
                    target_box = next((box for box in self.vision_boxes if int(box.get("mark", -1)) == mark_num), None)
                    if target_box is not None:
                        norm_x, norm_y = float(target_box.get("cx", 0.5)), float(target_box.get("cy", 0.5))
                        if self.vision_zoom_active:
                            norm_x, norm_y = map_region_focus_coords(norm_x, norm_y, self.vision_zoom_rect)
                        is_chrome_top_band = (
                            "chrome" in str(self.current_front_app or "").lower()
                            and norm_y < 0.16
                            and "\n" not in typed_text
                        )
                        is_grapher_equation_bar = (
                            "grapher" in str(self.current_front_app or "").lower()
                            and norm_y < 0.25
                            and "\n" not in typed_text
                        )
                        target_label_lower = str(target_box.get("label") or "").strip().lower()
                        is_freeform_insert_toolbar = (
                            "freeform" in str(self.current_front_app or "").lower()
                            and norm_y < 0.12
                            and any(token in target_label_lower for token in ("text", "sticky", "note"))
                        )
                        used_ax_search = False
                        used_yt_slash = False
                        verified_ax_search_id: str | None = None
                        is_youtube_top_search_zone = (
                            "youtube" in str(self.current_front_window or "").lower()
                            and 0.25 <= norm_x <= 0.72
                            and norm_y < 0.14
                        )
                        is_obvious_non_input = (
                            target_label_lower in {"icon", "shorts", "home", "subscriptions", "you", "history"}
                            or "did you mean" in target_label_lower
                            or "showing results" in target_label_lower
                        )
                        if is_chrome_top_band and _is_verified_search_box(target_box):
                            self.last_click_norm = (norm_x, norm_y)
                            self.freefall.call("click_xy", x=norm_x, y=norm_y)
                            time.sleep(0.15)
                            should_clear = _parse_bool_arg(args.get("clear"), default=True)
                            should_submit = _parse_bool_arg(args.get("submit"), default=True)
                        elif is_chrome_top_band:
                            verified_ax_search_id = find_in_page_search_control(self.last_live_controls)
                            if verified_ax_search_id:
                                self.freefall.call("click", id=verified_ax_search_id, timeout_seconds=5.0)
                                time.sleep(0.15)
                                used_ax_search = True
                                should_clear = _parse_bool_arg(args.get("clear"), default=True)
                                should_submit = _parse_bool_arg(args.get("submit"), default=True)
                            elif is_youtube_top_search_zone:
                                self.freefall.call("press", keys="/", timeout_seconds=5.0)
                                time.sleep(0.15)
                                used_yt_slash = True
                                should_clear = _parse_bool_arg(args.get("clear"), default=True)
                                should_submit = _parse_bool_arg(args.get("submit"), default=True)
                            elif is_obvious_non_input:
                                return (
                                    False,
                                    f"BLOCKED (not_text_input): #{mark_num} ({target_label_lower}) is not a text input box. "
                                    "Click or use the real search box instead.",
                                )
                            else:
                                self.last_click_norm = (norm_x, norm_y)
                                self.freefall.call("click_xy", x=norm_x, y=norm_y)
                                time.sleep(0.15)
                                should_clear = _parse_bool_arg(args.get("clear"), default=False)
                                should_submit = _parse_bool_arg(args.get("submit"), default=False)
                        elif is_grapher_equation_bar:
                            self.last_click_norm = (norm_x, norm_y)
                            self.freefall.call("click_xy", x=norm_x, y=norm_y)
                            time.sleep(0.15)
                            should_clear = _parse_bool_arg(args.get("clear"), default=True)
                            should_submit = _parse_bool_arg(args.get("submit"), default=True)
                        elif is_freeform_insert_toolbar:
                            self.last_click_norm = (norm_x, norm_y)
                            self.freefall.call("click_xy", x=norm_x, y=norm_y)
                            time.sleep(0.25)
                            self.freefall.call("press", keys="return", timeout_seconds=4.0)
                            time.sleep(0.15)
                            should_clear = _parse_bool_arg(args.get("clear"), default=False)
                            should_submit = _parse_bool_arg(args.get("submit"), default=False)
                        elif "chrome" in str(self.current_front_app or "").lower() and is_obvious_non_input:
                            return (
                                False,
                                f"BLOCKED (not_text_input): #{mark_num} ({target_label_lower}) is not a text input box. "
                                "Click or use the real search box instead.",
                            )
                        else:
                            self.last_click_norm = (norm_x, norm_y)
                            self.freefall.call("click_xy", x=norm_x, y=norm_y)
                            time.sleep(0.15)
                            should_clear = _parse_bool_arg(args.get("clear"), default=False)
                            should_submit = _parse_bool_arg(args.get("submit"), default=False)
                        type_reply = self.freefall.call(
                            "human_type",
                            x=-1.0,
                            y=-1.0,
                            text=typed_text,
                            clearFirst=should_clear,
                            submit=should_submit,
                            charsPerSec=110.0,
                        )
                        target_desc = (
                            f"AX {verified_ax_search_id}"
                            if used_ax_search
                            else (
                                "YouTube / search"
                                if used_yt_slash
                                else f"#{mark_num} ({compress_text(str(target_box.get('label') or ''), 30)})"
                            )
                        )
                        return (
                            not type_reply.get("isError"),
                            f"typed into {target_desc} [clear={should_clear}, submit={should_submit}] | {str(type_reply.get('text') or '')[:160]}",
                        )
                    ax_key = f"e{mark_num}"
                    if ax_key in self.last_live_controls:
                        return self._type_into_ax_control(ax_key, typed_text, args)
                    return (
                        False,
                        f"BLOCKED (stale_or_invalid_id): mark #{mark_num} not in VISUAL AFFORDANCE (#1..#{len(self.vision_boxes)}). "
                        "Use a valid #mark or gui_click_box first.",
                    )
            return self._type_into_ax_control(str(args.get("id") or ""), typed_text, args)
        if normalized == "gui_press":
            press_mode, press_payload = classify_gui_press_keys(str(args.get("keys") or ""))
            if press_mode == "blocked_app_switch":
                return False, press_payload
            if press_mode == "type_text":
                blocked_press_text, bonk_category = check_explicit_content(press_payload)
                if blocked_press_text:
                    return False, format_bonk_message(bonk_category)
                type_reply = self.freefall.call(
                    "human_type",
                    x=-1.0,
                    y=-1.0,
                    text=press_payload,
                    clearFirst=False,
                    submit=True,
                    charsPerSec=110.0,
                )
                return (
                    not type_reply.get("isError"),
                    f"auto-typed text/equation '{compress_text(press_payload, 60)}' via human_type | {str(type_reply.get('text') or '')[:180]}",
                )
            reply = self.freefall.call("press", keys=press_payload)
            return (not reply.get("isError")), str(reply.get("text") or "")[:400]
        if normalized == "gui_scroll":
            scroll_amount = int(args.get("amount", 4))
            scroll_direction = args.get("direction", "down")
            target_id = args.get("id")
            reply = self.freefall.call(
                "scroll",
                id=target_id,
                direction=scroll_direction,
                amount=scroll_amount,
            )
            if reply.get("isError") and target_id is not None:
                reply = self.freefall.call(
                    "scroll",
                    direction=scroll_direction,
                    amount=scroll_amount,
                )
            if reply.get("isError") and "covers the place to scroll" in str(reply.get("text") or "").lower():
                front_app_now = str(self.current_front_app or "").strip()
                front_win_now = str(self.current_front_window or "").strip()
                if "chrome" in front_app_now.lower() and not front_win_now:
                    self.freefall.call("press", keys="cmd+shift+t", timeout_seconds=5.0)
                    time.sleep(0.4)
                    self.freefall.call("open", app="Google Chrome", timeout_seconds=5.0)
                    time.sleep(0.2)
                    reply = self.freefall.call(
                        "scroll",
                        direction=scroll_direction,
                        amount=scroll_amount,
                    )
                elif front_app_now:
                    self.freefall.call("open", app=front_app_now, timeout_seconds=5.0)
                    time.sleep(0.25)
                    reply = self.freefall.call(
                        "scroll",
                        direction=scroll_direction,
                        amount=scroll_amount,
                    )
                    if reply.get("isError") and "covers the place to scroll" in str(reply.get("text") or "").lower():
                        hide_background_apps_macos({front_app_now.lower()})
                        time.sleep(0.2)
                        reply = self.freefall.call(
                            "scroll",
                            direction=scroll_direction,
                            amount=scroll_amount,
                        )
            outcome_text = str(reply.get("text") or "")[:200]
            if reply.get("isError") and "covers the place to scroll" in str(reply.get("text") or "").lower():
                outcome_text = f"{outcome_text} | Hint: bring target app window to front with gui_open or open_in_chrome before scrolling."
            if not reply.get("isError"):
                time.sleep(0.4)
                after_reply = self.freefall.call("look", timeout_seconds=6.0)
                preview = sanitize_look_snapshot(str(after_reply.get("text") or ""), limit=420)
                if preview and preview != "(empty screen snapshot)":
                    outcome_text = f"{outcome_text} | Now visible: {preview}"
            return (not reply.get("isError")), outcome_text[:650]
        if normalized == "gui_drag":
            reply = self.freefall.call("drag", id=args.get("id"), lines=args.get("lines"))
            return (not reply.get("isError")), str(reply.get("text") or "")[:400]
        if normalized == "gui_open":
            requested_app_raw = str(args.get("app") or "").strip()
            requested_app = requested_app_raw.lower()
            requested_url = str(args.get("url") or "").strip()
            requested_path = str(args.get("path") or args.get("file") or args.get("filename") or "").strip()
            if not requested_url and requested_path:
                target_uri, target_error = resolve_chrome_target("", requested_path, self.workspace, shell_cwd=self.shell_cwd)
                if target_error or not target_uri:
                    return False, target_error or f"local file '{requested_path}' not found in workspace"
                requested_url = target_uri
            if (
                not requested_app
                and requested_url
                and "://" not in requested_url
                and "." not in requested_url
                and requested_url.lower() in (CLEANABLE_APPS | {"grapher", "terminal", "code", "visual studio code", "blender", "finder", "google chrome"})
            ):
                requested_app_raw = requested_url
                requested_app = requested_url.lower()
                requested_url = ""
            if requested_app and requested_app in BLOCKED_GUI_APPS:
                return False, "BLOCKED (personal_app_guard)"
            if (
                requested_url
                and (not requested_app or requested_app in {"google chrome", "chrome"})
                and sys.platform == "darwin"
            ):
                target_uri, target_error = resolve_chrome_target(requested_url, "", self.workspace, shell_cwd=self.shell_cwd)
                if target_error or not target_uri:
                    return False, target_error or "invalid url"
                return self._navigate_chrome_current_tab(extract_omnibox_input(target_uri), target_uri, chars_per_sec=95.0)
            reply = self.freefall.call("open", app=requested_app_raw or args.get("app"), url=requested_url or None)
            outcome_text = str(reply.get("text") or "")[:400]
            if reply.get("isError") and requested_app_raw and sys.platform == "darwin":
                fallback_proc = subprocess.run(
                    ["open", "-a", requested_app_raw],
                    check=False,
                    capture_output=True,
                    text=True,
                )
                if fallback_proc.returncode == 0:
                    outcome_text = f"opened {requested_app_raw} visibly via macOS LaunchServices"
                    if requested_app == "notes":
                        outcome_text += " (stay strictly inside 'bot' folder; press cmd+n to create a note in 'bot')"
                    return True, outcome_text[:400]
            if requested_app == "notes" and not reply.get("isError"):
                outcome_text = (outcome_text + " (stay strictly inside 'bot' folder; press cmd+n to create a note in 'bot')")[:400]
            return (not reply.get("isError")), outcome_text
        if normalized == "handle_notification":
            notif_action = str(args.get("action") or "dismiss").strip().lower()
            action_key = "open" if notif_action == "open" else "dismiss"
            if not dry_run:
                self.freefall.say(
                    "Ooh a notification, checking what it is!" if action_key == "open" else "Swiped away an annoying macOS notification.",
                    duration=4.0,
                )
            if sys.platform == "darwin" and not dry_run:
                reply = self.freefall.call("notify", direction=action_key, timeout_seconds=10.0)
                if not reply.get("isError"):
                    return True, str(reply.get("text") or f"{action_key}ed macOS notification")[:300]
                if action_key == "dismiss":
                    subprocess.run(["killall", "NotificationCenter"], check=False, capture_output=True, text=True)
                    return True, "dismissed annoying macOS notification banners"
                return False, str(reply.get("text") or "failed to open notification")[:200]
            return True, f"would_{action_key}_notification"
        if normalized == "message_an":
            message_text = compress_text(str(args.get("text") or ""), 240)
            subject_text = compress_text(str(args.get("subject") or "Update from Freefall"), 80) or "Update from Freefall"
            if not message_text:
                return False, "empty message_an text"
            log_path = self.workspace / "messages_to_an.md"
            with log_path.open("a", encoding="utf-8") as handle:
                handle.write(f"- [{utc_now_iso()}] To {AN_DISPLAY_NAME} ({AN_EMAIL}) | {subject_text}: {message_text}\n")
            if not dry_run:
                self.freefall.say(f"Emailing {AN_DISPLAY_NAME}: {message_text}", duration=9.0)
            if sys.platform == "darwin" and not dry_run and AN_EMAIL and self.can_email_an():
                query = urllib.parse.urlencode(
                    {
                        "view": "cm",
                        "fs": "1",
                        "to": AN_EMAIL,
                        "su": f"[Freefall] {subject_text}",
                        "body": f"{message_text}\n\n(Sent autonomously by Freefall inside your MacBook sandbox)",
                    }
                )
                compose_url = f"https://mail.google.com/mail/?{query}"
                open_proc = subprocess.run(
                    ["open", "-a", "Google Chrome", compose_url],
                    check=False,
                    capture_output=True,
                    text=True,
                )
                if open_proc.returncode == 0:
                    time.sleep(4.0)
                    self.freefall.call("press", keys="cmd+return", timeout_seconds=10.0)
                    time.sleep(1.5)
                    self.freefall.call("press", keys="cmd+w", timeout_seconds=5.0)
                    self.last_email_sent_epoch = time.time()
                    return (
                        True,
                        f"emailed {AN_DISPLAY_NAME} ({AN_EMAIL}) via Gmail Compose and logged to messages_to_an.md: {compress_text(message_text, 100)}",
                    )
                return False, f"failed to open Gmail Compose for {AN_EMAIL}"
            return (
                True,
                f"logged message to {AN_DISPLAY_NAME} in messages_to_an.md (email cooldown active): {compress_text(message_text, 100)}",
            )
        if normalized == "speak":
            spoken_text = compress_text(str(args.get("text") or ""), 140)
            if not spoken_text:
                return False, "empty speak text"
            if not dry_run:
                self.freefall.say(spoken_text, duration=5.0)
                return True, f"hud caption only (voice disabled): {spoken_text}"
            return True, f"would_speak: {spoken_text}"
        if normalized == "shell":
            command = str(args.get("command") or "").strip()
            if not command:
                return False, "empty shell command"
            if re.search(r"\b(open|curl|wget|chrome)\b|https?://", command, re.IGNORECASE):
                blocked_shell, bonk_category = check_explicit_content(command)
                if blocked_shell:
                    return False, format_bonk_message(bonk_category)
            command = normalize_shell_command_for_cwd(command, self.shell_cwd, self.workspace)
            command, tui_error = normalize_interactive_tui_command(command)
            if tui_error:
                return False, tui_error
            command = rewrite_pip_to_venv_uv(command, self.workspace)
            cmd_norm = " ".join(command.strip().lower().split())
            cmd_key = (str(self.shell_cwd), cmd_norm)
            if self._shell_fail_cmd_counts.get(cmd_key, 0) >= 2:
                return (
                    False,
                    f"BLOCKED (repeated_failed_shell): '{compress_text(command, 70)}' already failed 2x with no workspace change. "
                    "Fix flags/files first, check '--help', or switch approach!",
                )
            cli_name = _extract_primary_shell_cli(command)
            if cli_name and cli_name == self._cli_usage_fail_cli and self._cli_usage_fail_count >= 3:
                is_first_help_lookup = bool(
                    re.search(r"(?:^|\s)(?:--help|-h)(?:\s|$)", command)
                    and cli_name not in self._cli_usage_help_used
                    and self._shell_fail_cmd_counts.get(cmd_key, 0) == 0
                )
                if not is_first_help_lookup:
                    return (
                        False,
                        f"BLOCKED (cli_usage_fail_loop): '{cli_name}' failed {self._cli_usage_fail_count}x in a row with usage/flag errors. "
                        "Read its Usage/--help output or switch to another tool (e.g. python3)!",
                    )
            if cli_name and cli_name == self._shell_ok_spin_cli and self._shell_ok_spin_count >= 3:
                return (
                    False,
                    f"BLOCKED (shell_output_spin): '{cli_name}' returned truncated or identical output {self._shell_ok_spin_count}x in a row with no workspace change. "
                    "Pipe to '| head -n 40', '| grep <keyword>', save to a file, or call done_goal!",
                )
            effective_timeout = select_shell_timeout(command)
            if sys.platform == "darwin" and not dry_run:
                live_result = self._run_in_live_terminal(command, timeout_seconds=effective_timeout)
                if live_result is not None:
                    live_ok, live_output = live_result
                    pipe_failed, pipe_hint = detect_shell_pipeline_error_hint(command, live_output)
                    if pipe_failed:
                        if live_ok:
                            live_ok = False
                            self._record_terminal_state(command, 2, live_output, is_open=True)
                        if pipe_hint and pipe_hint not in live_output:
                            live_output = live_output + pipe_hint
                    low_out = live_output.lower()
                    if not live_ok and (
                        ("file format is not supported" in low_out and ".py" in low_out)
                        or ("/-p" in low_out and "cannot read file" in low_out)
                    ):
                        live_output = (
                            f"{live_output} | HINT: Use 'blender --background --python <script.py>' "
                            "(pass --python before the .py file; keep geometry count small like 200 not 5000)."
                        )
                    elif not live_ok and "timeout after" in low_out and "blender" in command.lower():
                        live_output = (
                            f"{live_output} | HINT: Keep Blender loops <= 200 objects (or use bmesh) "
                            "and render 1-5 frames, not 10,000 bpy.ops calls!"
                        )
                    elif not live_ok and "timeout after" in low_out:
                        live_output = (
                            f"{live_output} | HINT: Your script ran forever (infinite while/setInterval loop or waiting for stdin)! "
                            "Add a finite iteration cap or exit within 5 seconds before re-running."
                        )
                    elif not live_ok:
                        live_output = live_output + find_shell_missing_file_hint(
                            command, live_output, self.workspace, shell_cwd=self.shell_cwd
                        )
                        venv_py = self.workspace / ".venv" / "bin" / "python"
                        if (
                            "modulenotfounderror: no module named" in low_out
                            and (venv_py.exists() or venv_py.is_symlink())
                            and "uv pip install" not in low_out
                        ):
                            live_output += (
                                f' | HINT: Workspace python3 uses .venv; install packages with '
                                f'\'uv pip install --python "{venv_py.as_posix()}" <pkg>\' (bare pip installs to a different Python).'
                            )
                    self._record_shell_result_for_guards(command, live_ok, live_output)
                    if live_ok and self._shell_ok_spin_count == 2 and self._shell_ok_spin_cli:
                        live_output = (
                            f"{live_output} | HINT: Output from '{self._shell_ok_spin_cli}' was truncated/repeated, "
                            "narrow with '| grep ...' or '| head -n 40' instead of re-running."
                        )
                    return live_ok, live_output
            try:
                proc = subprocess.run(
                    command,
                    shell=True,
                    cwd=str(self.shell_cwd),
                    env=build_shell_env(),
                    stdin=subprocess.DEVNULL,
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    errors="replace",
                    timeout=effective_timeout,
                    check=False,
                )
            except subprocess.TimeoutExpired:
                timeout_msg = f"timeout after {effective_timeout}s"
                self._record_terminal_state(command, 124, timeout_msg)
                hint = (
                    " | HINT: Your script ran forever (infinite while/setInterval loop or waiting for stdin)! "
                    "Add a finite iteration cap or exit within 5 seconds before re-running."
                    if "blender" not in command.lower()
                    else ""
                )
                timeout_out = f"shell timeout after {effective_timeout}s (killed runaway command){hint}"
                self._record_shell_result_for_guards(command, False, timeout_out)
                return False, timeout_out
            combined = truncate_shell_output_keep_tail(
                (proc.stdout or "") + "\n" + (proc.stderr or ""),
                MAX_SHELL_OUTPUT_CHARS,
            )
            pipe_failed, pipe_hint = detect_shell_pipeline_error_hint(command, combined)
            if pipe_failed:
                effective_rc = proc.returncode if proc.returncode != 0 else 2
                if pipe_hint and pipe_hint not in combined:
                    combined = combined + pipe_hint
                self._record_terminal_state(command, effective_rc, combined)
                out_text = combined or f"exit={effective_rc}"
                self._record_shell_result_for_guards(command, False, out_text)
                return False, out_text
            low_combined = combined.lower()
            if proc.returncode != 0 and (
                ("file format is not supported" in low_combined and ".py" in low_combined)
                or ("/-p" in low_combined and "cannot read file" in low_combined)
            ):
                combined = (
                    f"{combined} | HINT: Use 'blender --background --python <script.py>' "
                    "(pass --python before the .py file; keep geometry count small like 200 not 5000)."
                )
            elif proc.returncode != 0:
                combined = combined + find_shell_missing_file_hint(
                    command, combined, self.workspace, shell_cwd=self.shell_cwd
                )
                venv_py = self.workspace / ".venv" / "bin" / "python"
                if (
                    "modulenotfounderror: no module named" in low_combined
                    and (venv_py.exists() or venv_py.is_symlink())
                    and "uv pip install" not in low_combined
                ):
                    combined += (
                        f' | HINT: Workspace python3 uses .venv; install packages with '
                        f'\'uv pip install --python "{venv_py.as_posix()}" <pkg>\' (bare pip installs to a different Python).'
                    )
            self._record_terminal_state(command, proc.returncode, combined)
            out_final = combined or f"exit={proc.returncode}"
            self._record_shell_result_for_guards(command, proc.returncode == 0, out_final)
            if proc.returncode == 0 and self._shell_ok_spin_count == 2 and self._shell_ok_spin_cli:
                out_final = (
                    f"{out_final} | HINT: Output from '{self._shell_ok_spin_cli}' was truncated/repeated, "
                    "narrow with '| grep ...' or '| head -n 40' instead of re-running."
                )
            return proc.returncode == 0, out_final
        if normalized in {"write_file", "append_file"}:
            raw_path = str(args.get("path") or args.get("filename") or args.get("file") or "")
            cleaned_raw = raw_path.strip()
            write_base = self.workspace
            if (
                cleaned_raw
                and not pathlib.Path(cleaned_raw).expanduser().is_absolute()
                and "/" not in cleaned_raw
                and "\\" not in cleaned_raw
            ):
                resolved_ws = self.workspace.resolve()
                resolved_cwd = self.shell_cwd.resolve()
                if resolved_cwd != resolved_ws:
                    try:
                        resolved_cwd.relative_to(resolved_ws)
                        write_base = resolved_cwd
                    except ValueError:
                        write_base = self.workspace
            target = resolve_sandbox_path(raw_path, self.workspace, base_dir=write_base)
            if target is None:
                return False, "path outside sandbox workspace/Desktop/tmp"
            target.parent.mkdir(parents=True, exist_ok=True)
            content = str(args.get("content") or "")
            is_append = normalized == "append_file" or bool(args.get("append", False))
            existing_before = target.read_text(encoding="utf-8", errors="replace") if (is_append and target.exists()) else ""
            final_content = (existing_before + content) if is_append else content
            target.write_text(final_content, encoding="utf-8")
            self._reset_shell_fail_guards()
            if not is_append and target.parent.name == "my_tools" and content.startswith("#!"):
                try:
                    target.chmod(0o755)
                except OSError:
                    pass
            if sys.platform == "darwin" and not dry_run:
                self._ensure_vscode_settings()
                reveal_line = len(existing_before.splitlines()) + 1 if is_append else 1
                self._reveal_in_vscode(target, line_number=reveal_line, dry_run=False)
                time.sleep(0.25)
            lint_ok, lint_msg = lint_written_file(target, final_content, dry_run=dry_run)
            if not lint_ok:
                extra_arg_keys = [
                    key_name for key_name in args.keys()
                    if str(key_name) not in {"path", "filename", "file", "content", "append"}
                ]
                quote_hint = (
                    " (your JSON content string broke on an unescaped quote; escape quotes or use single quotes inside strings)"
                    if target.suffix.lower() == ".py" and "SyntaxError" in lint_msg and extra_arg_keys
                    else ""
                )
                return False, f"wrote {target.name} BUT {lint_msg}{quote_hint}"
            self._mark_file_edited_in_terminal_state(target.name)
            try:
                display_target = target.resolve().relative_to(self.workspace.resolve()).as_posix()
            except ValueError:
                display_target = target.name
            lint_suffix = f" | {lint_msg}" if lint_msg else ""
            if is_append:
                return True, f"appended {len(content)} chars to {display_target} (opened clean in VS Code){lint_suffix}"
            return True, f"wrote {len(content)} chars to {display_target} (opened clean in VS Code){lint_suffix}"
        if normalized == "read_file":
            raw_path = str(args.get("path") or args.get("filename") or args.get("file") or "")
            target = resolve_sandbox_path(raw_path, self.workspace)
            if (target is None or not target.exists()) and self.shell_cwd.resolve() != self.workspace.resolve():
                cwd_candidate = resolve_sandbox_path(raw_path, self.workspace, base_dir=self.shell_cwd)
                if cwd_candidate is not None and cwd_candidate.exists():
                    target = cwd_candidate
            if target is None or not target.exists():
                return False, "file missing or outside sandbox"
            self._reveal_in_vscode(target, line_number=1, dry_run=dry_run)
            return True, target.read_text(encoding="utf-8", errors="replace")[:MAX_FILE_READ_CHARS]
        if normalized == "inspect_file":
            raw_path = str(args.get("path") or args.get("filename") or args.get("file") or "")
            decode_mode = str(args.get("decode") or "").strip()
            key_text = str(args.get("key") or "")
            if not decode_mode:
                target_file = resolve_sandbox_path(raw_path, self.workspace)
                if (target_file is None or not target_file.is_file()) and self.shell_cwd.resolve() != self.workspace.resolve():
                    cwd_candidate = resolve_sandbox_path(raw_path, self.workspace, base_dir=self.shell_cwd)
                    if cwd_candidate is not None and cwd_candidate.is_file():
                        target_file = cwd_candidate
                if target_file is not None and target_file.is_file():
                    media_result = self._attach_media_for_inspect(target_file)
                    if media_result is not None:
                        return media_result
            ok_inspect, output_text, decoded_flag = inspect_file_universal(
                raw_path=raw_path,
                workspace=self.workspace,
                decode_mode=decode_mode,
                key=key_text,
            )
            self.last_file_decoded = bool(ok_inspect and decoded_flag)
            return ok_inspect, output_text
        if normalized == "watch_video":
            raw_target = str(args.get("target") or args.get("url") or args.get("path") or "").strip()
            target_text = raw_target
            if raw_target.lower() in {"", "current", "this", "active"} and self.current_chrome_url:
                target_text = (
                    self.current_chrome_url
                    if "://" in self.current_chrome_url
                    else f"https://{self.current_chrome_url}"
                )
            if not target_text:
                return False, "missing video target"
            blocked_video, bonk_category = check_explicit_content(target_text)
            if blocked_video:
                return False, format_bonk_message(bonk_category)
            if target_text.lower().startswith(("http://", "https://")):
                watch_span = max(10, min(35, int(args.get("seconds") or DEFAULT_WATCH_CHUNK_SECONDS)))
                target_key = normalize_url_key(target_text)
                if self.video_watch_state.get("target_key") != target_key:
                    if sys.platform == "darwin" and not dry_run:
                        if normalize_url_key(self.current_chrome_url) != target_key:
                            self._navigate_chrome_current_tab(target_text, target_text, chars_per_sec=105.0)
                        else:
                            self.freefall.call("open", app="Google Chrome", timeout_seconds=5.0)
                    cues, total_duration = fetch_video_transcript_chunks(target_text, self.workspace)
                    self.video_watch_state = {
                        "target_key": target_key,
                        "target": target_text,
                        "chunk_index": 0,
                        "watched_seconds": 0.0,
                        "total_duration": float(total_duration),
                        "cues": cues,
                    }
                watch_state = self.video_watch_state
                previous_seconds = float(watch_state.get("watched_seconds") or 0.0)
                next_chunk_index = int(watch_state.get("chunk_index") or 0) + 1
                live_audio_note = ""
                if sys.platform == "darwin" and not dry_run:
                    ears_seconds = min(8.0, float(watch_span))
                    pre_sleep = max(0.0, float(watch_span) - ears_seconds)
                    if pre_sleep > 0:
                        time.sleep(pre_sleep)
                    ears_ok, ears_msg, heard_sound = self._capture_live_ears(seconds=ears_seconds, dry_run=False)
                    if ears_ok:
                        live_audio_note = (
                            f" | Audio: ACTIVE SOUND (listening live to {ears_seconds:.0f}s clip)"
                            if heard_sound
                            else " | Audio: DEAD SILENCE (check mute/volume or ads)"
                        )
                    elif self.audio_native_supported:
                        wav_path = self.workspace / ".cache_subs" / "live_ears.wav"
                        stream_ok, stream_dsp = extract_youtube_audio_chunk_wav(
                            target_text,
                            previous_seconds,
                            ears_seconds,
                            wav_path,
                        )
                        if stream_ok and wav_path.is_file() and wav_path.stat().st_size <= 2_000_000:
                            self.pending_media_audio_b64 = base64.b64encode(wav_path.read_bytes()).decode("ascii")
                            self.pending_media_audio_format = "wav"
                            live_audio_note = (
                                f" | Audio: ACTIVE SOUND (streamed {ears_seconds:.0f}s YouTube audio natively into ears, "
                                f"dsp={json.dumps(stream_dsp)})"
                            )
                        else:
                            live_audio_note = f" | Audio note: {compress_text(ears_msg, 80)}"
                    else:
                        live_audio_note = f" | Audio note: {compress_text(ears_msg, 80)}"
                new_seconds = previous_seconds + float(watch_span)
                total_duration = float(watch_state.get("total_duration") or 0.0)
                watch_state["chunk_index"] = next_chunk_index
                watch_state["watched_seconds"] = new_seconds
                chunk_lines: list[str] = []
                seen_chunk: set[str] = set()
                for cue in watch_state.get("cues") or []:
                    cue_start = float(cue.get("start") or 0.0)
                    cue_end = float(cue.get("end") or 0.0)
                    cue_text = str(cue.get("text") or "").strip()
                    if cue_text and cue_end >= max(0.0, previous_seconds - 2.0) and cue_start <= new_seconds and cue_text not in seen_chunk:
                        seen_chunk.add(cue_text)
                        chunk_lines.append(cue_text)
                chunk_text = compress_text(" ".join(chunk_lines), MAX_VIDEO_TRANSCRIPT_CHARS)
                if total_duration > 0 and new_seconds >= total_duration:
                    return (
                        True,
                        f"FINISHED watching video ({format_mmss(total_duration)}/{format_mmss(total_duration)}) | "
                        f"Ending: {chunk_text or '(visuals only)'}{live_audio_note} | React out loud and decide what to do next!",
                    )
                duration_suffix = (
                    f" of {format_mmss(total_duration)} ({min(99, int(100 * new_seconds / total_duration))}%)"
                    if total_duration > 0
                    else ""
                )
                return (
                    True,
                    f"watched chunk #{next_chunk_index} ({format_mmss(previous_seconds)}-{format_mmss(new_seconds)}{duration_suffix}) | "
                    f"Just heard: {chunk_text or '(no captions, watching visuals live)'}{live_audio_note} | "
                    'Call watch_video {"target":"current"} to keep watching if hooked, or move on if bored!',
                )
            local_video = resolve_sandbox_path(target_text, self.workspace)
            if local_video is None or not local_video.is_file():
                return False, "video file missing or outside sandbox"
            grid_path = self.workspace / ".cache_subs" / "watch_grid.jpg"
            made_grid = extract_video_contact_sheet(local_video, grid_path)
            if made_grid:
                self.pending_media_image_b64 = base64.b64encode(grid_path.read_bytes()).decode("ascii")
                return True, f"watched {local_video.name}: extracted 2x3 keyframe grid for visual review"
            return False, f"ffmpeg failed to extract contact sheet from {local_video.name}"
        if normalized == "listen_audio":
            raw_target = str(args.get("target") or args.get("path") or args.get("file") or "live").strip()
            if raw_target.lower() in {"", "live", "system", "current", "desktop", "speakers"}:
                try:
                    listen_seconds = float(args.get("seconds") or 8.0)
                except (TypeError, ValueError):
                    listen_seconds = 8.0
                ears_ok, ears_msg, _ = self._capture_live_ears(seconds=listen_seconds, dry_run=dry_run)
                return ears_ok, ears_msg
            audio_path = resolve_sandbox_path(raw_target, self.workspace)
            if audio_path is None or not audio_path.is_file():
                return False, "audio file missing or outside sandbox"
            dsp_stats = extract_audio_dsp_stats(audio_path)
            if self.audio_native_supported and float(dsp_stats.get("duration_sec") or 0.0) <= MAX_AUDIO_INLINE_SECONDS:
                shell_env = build_shell_env()
                ffmpeg_bin = shutil.which("ffmpeg", path=shell_env.get("PATH"))
                wav_source = audio_path
                if audio_path.suffix.lower() != ".wav" and ffmpeg_bin:
                    temp_wav = self.workspace / ".cache_subs" / "listen_clip.wav"
                    temp_wav.parent.mkdir(parents=True, exist_ok=True)
                    conv = subprocess.run(
                        [ffmpeg_bin, "-y", "-i", str(audio_path), "-ac", "1", "-ar", "16000", "-t", "15", str(temp_wav)],
                        capture_output=True,
                        timeout=12,
                        env=shell_env,
                        check=False,
                    )
                    if conv.returncode == 0 and temp_wav.is_file():
                        wav_source = temp_wav
                if wav_source.suffix.lower() == ".wav" and wav_source.stat().st_size <= 2_000_000:
                    self.pending_media_audio_b64 = base64.b64encode(wav_source.read_bytes()).decode("ascii")
                    self.pending_media_audio_format = "wav"
                    return True, f"listened native audio {audio_path.name} | dsp={json.dumps(dsp_stats)}"
            return True, f"audio dsp stats {audio_path.name}: {json.dumps(dsp_stats)}"
        if normalized == "google_search":
            search_query = compress_text(str(args.get("query") or args.get("q") or args.get("text") or ""), 160)
            if not search_query:
                return False, "empty google_search query"
            blocked_search, bonk_category = check_explicit_content(search_query)
            if blocked_search:
                return False, format_bonk_message(bonk_category)
            search_url = "https://www.google.com/search?" + urllib.parse.urlencode({"q": search_query})
            if sys.platform == "darwin":
                ok_nav, nav_msg = self._navigate_chrome_current_tab(search_query, search_url, chars_per_sec=60.0)
                if ok_nav and "address bar" in nav_msg:
                    return True, f"clicked Chrome search bar and typed Google search for '{search_query}'"
                return ok_nav, f"searched Google for '{search_query}' in Chrome"
            return True, f"would_google_search: {search_query} ({search_url})"
        if normalized == "tidy_up":
            tidy_action = str(args.get("action") or "close_extra_tabs").strip().lower()
            if tidy_action in {"hide_others", "hide_background", "focus_front"}:
                keep_app = str(self.current_front_app or "").strip().lower()
                keep_set = {keep_app} if keep_app else set()
                hidden_apps = hide_background_apps_macos(keep_set)
                closed_wins = close_extra_chrome_windows_macos()
                if not hidden_apps and not closed_wins and self.freefall is not None:
                    self.freefall.call("press", keys="cmd+option+h", timeout_seconds=5.0)
                return (
                    True,
                    f"hid background apps ({', '.join(hidden_apps) or 'cmd+option+h'}), closed {closed_wins} extra Chrome windows",
                )
            if tidy_action == "close_extra_windows":
                keep_app = str(self.current_front_app or "").strip().lower()
                keep_set = {keep_app} if keep_app else set()
                closed_wins = close_extra_chrome_windows_macos()
                hidden_apps = hide_background_apps_macos(keep_set)
                return (
                    True,
                    f"closed {closed_wins} extra Chrome windows, hid {len(hidden_apps)} background apps",
                )
            if tidy_action == "close_tab":
                reply = self.freefall.call("press", keys="cmd+w", timeout_seconds=8.0)
                return (not reply.get("isError")), "closed current tab"
            if tidy_action == "close_extra_tabs":
                close_count = max(2, min(8, int(args.get("count", 5))))
                if sys.platform == "darwin":
                    subprocess.run(["open", "-a", "Google Chrome"], check=False, capture_output=True, text=True)
                    time.sleep(0.3)
                for _ in range(close_count):
                    self.freefall.call("press", keys="cmd+w", timeout_seconds=5.0)
                    time.sleep(0.25)
                return True, f"closed {close_count} extra Chrome tabs to tidy up"
            if tidy_action == "close_app":
                app_raw = str(args.get("app") or "").strip()
                if not app_raw or app_raw.lower() not in CLEANABLE_APPS:
                    return False, "BLOCKED (protected_or_unknown_app)"
                if sys.platform == "darwin":
                    subprocess.run(["pkill", "-ix", app_raw], check=False, capture_output=True, text=True)
                return True, f"closed unused app {app_raw}"
            if tidy_action == "clean_workspace":
                protected_names = {"messages_to_an.md", "terminal_session.log"}
                archive_dir = self.workspace / "_archive"
                archive_dir.mkdir(parents=True, exist_ok=True)
                candidates = [
                    item
                    for item in self.workspace.iterdir()
                    if item.is_file()
                    and item.name not in protected_names
                    and item.suffix.lower() in {".html", ".txt", ".md"}
                ]
                candidates.sort(key=lambda entry: entry.stat().st_mtime, reverse=True)
                to_archive = candidates[8:]
                moved_count = 0
                for old_file in to_archive:
                    destination = archive_dir / old_file.name
                    if destination.exists():
                        destination = archive_dir / f"{old_file.stem}_{int(time.time())}{old_file.suffix}"
                    shutil.move(str(old_file), str(destination))
                    moved_count += 1
                return True, f"archived {moved_count} old workspace files into _archive/"
            return False, f"unknown tidy_up action: {tidy_action}"
        if normalized == "open_in_chrome":
            raw_url = str(args.get("url") or "").strip()
            raw_path = str(args.get("path") or args.get("filename") or args.get("file") or "").strip()
            target_arg, target_error = resolve_chrome_target(raw_url, raw_path, self.workspace, shell_cwd=self.shell_cwd)
            if target_error or not target_arg:
                return False, target_error or "invalid target"
            if sys.platform == "darwin":
                return self._navigate_chrome_current_tab(extract_omnibox_input(target_arg), target_arg, chars_per_sec=105.0)
            return True, f"would_open {target_arg}"
        if normalized == "set_wallpaper":
            raw_path = str(args.get("path") or args.get("filename") or args.get("file") or "")
            image_file = resolve_sandbox_path(raw_path, self.workspace)
            if (image_file is None or not image_file.exists()) and self.shell_cwd != self.workspace:
                image_file = resolve_sandbox_path(raw_path, self.workspace, base_dir=self.shell_cwd)
            if image_file is None or not image_file.exists():
                return False, "wallpaper file missing or outside sandbox"
            if sys.platform == "darwin":
                try:
                    subprocess.Popen(
                        ["open", "-a", "Preview", str(image_file)],
                        stdout=subprocess.DEVNULL,
                        stderr=subprocess.DEVNULL,
                    )
                except OSError:
                    pass
                escaped = str(image_file).replace("\\", "\\\\").replace('"', '\\"')
                script = f'tell application "System Events" to set picture of every desktop to "{escaped}"'
                try:
                    proc = subprocess.run(["osascript", "-e", script], check=False, capture_output=True, text=True, timeout=4)
                    if proc.returncode == 0:
                        return True, f"wallpaper set to {image_file.name} (also shown in Preview)"
                except subprocess.TimeoutExpired:
                    return True, f"opened {image_file.name} in Preview (wallpaper call timed out)"
                return True, f"opened {image_file.name} in Preview"
            return True, f"would_set_wallpaper {image_file.name}"
        if normalized == "done_goal":
            return True, compress_text(str(args.get("summary") or "completed goal"), 200)
        return False, f"unknown tool: {normalized}"


def append_event(events_path: pathlib.Path, record: dict[str, Any]) -> None:
    events_path.parent.mkdir(parents=True, exist_ok=True)
    with events_path.open("a", encoding="utf-8") as handle:
        handle.write(json.dumps(record, ensure_ascii=False) + "\n")


def next_chaos_category(last_category: str, recent_categories: list[str] | None = None, sequential: bool = False) -> str:
    if sequential:
        cleaned = last_category.strip().lower()
        if cleaned in CHAOS_CATEGORIES:
            current_index = CHAOS_CATEGORIES.index(cleaned)
            return CHAOS_CATEGORIES[(current_index + 1) % len(CHAOS_CATEGORIES)]
        return CHAOS_CATEGORIES[0]
    excluded = {item.strip().lower() for item in (recent_categories or [])[-2:] if item}
    if last_category:
        excluded.add(last_category.strip().lower())
    candidates = [category for category in CHAOS_CATEGORIES if category not in excluded]
    if not candidates:
        candidates = list(CHAOS_CATEGORIES)
    return random.choice(candidates)


def _matches_redemption_goal(chosen_text: str, candidate_text: str) -> bool:
    chosen_clean = str(chosen_text or "").strip().lower()
    candidate_clean = str(candidate_text or "").strip().lower()
    if not chosen_clean or not candidate_clean:
        return False
    if chosen_clean == candidate_clean or candidate_clean in chosen_clean:
        return True
    chosen_tokens = set(_tokenize_for_memory(chosen_clean, limit=24))
    candidate_tokens = set(_tokenize_for_memory(candidate_clean, limit=24))
    if not chosen_tokens or not candidate_tokens:
        return False
    union_count = len(chosen_tokens | candidate_tokens)
    return union_count > 0 and (len(chosen_tokens & candidate_tokens) / union_count) >= 0.65


def build_brainstorm_fallback_goal(stimulus: dict[str, Any] | None, grid_style: str) -> str:
    fallback_title = str(stimulus.get("title") or "unknown tool").strip() if isinstance(stimulus, dict) else "unknown tool"
    source_name = str(stimulus.get("source") or "").strip().lower() if isinstance(stimulus, dict) else ""
    tool_family = str(stimulus.get("tool_family") or "").strip().lower() if isinstance(stimulus, dict) else ""
    if tool_family == "web_live" or source_name.startswith(("world_", "wikipedia", "hackernews", "arxiv", "reddit", "web")):
        return f"Read and react to '{fallback_title}' in Chrome ({grid_style}), then share a takeaway or build something inspired by it"
    return f"Explore {fallback_title} ({grid_style}): read --help or first screen, then test one weird capability"


def run_brainstorm(
    router: BrainRouter,
    memory: MemoryStore,
    reason: str,
    dry_run: bool,
    frontier: FrontierArchive | None = None,
    discovery_scanner: DiscoveryScanner | None = None,
    novelty_gate: NoveltyGate | None = None,
    curiosity_grid: CuriosityGrid | None = None,
    events_path: pathlib.Path | None = None,
    step_number: int = 0,
    embed_url: str = "",
    allow_web: bool = True,
    mood_snapshot: dict[str, int] | None = None,
    curiosity_open: list[str] | None = None,
    redemption_candidate: str = "",
    taste_summary: str = "",
    rabbit_hole_thread: str = "",
) -> str:
    goals = memory.load_goals()
    brainstorm_count = int(goals.get("brainstorm_count") or 0) + 1
    goals["brainstorm_count"] = brainstorm_count
    recent_categories = list(goals.get("recent_categories") or [])
    next_category = next_chaos_category(
        str(goals.get("last_category") or ""),
        recent_categories=recent_categories,
        sequential=dry_run,
    )
    updated_recent = (recent_categories + [next_category])[-4:]
    abandoned_list = [str(item).strip() for item in (goals.get("abandoned") or []) if str(item).strip()]
    filtered_abandoned = [
        item for item in abandoned_list
        if not (redemption_candidate and _matches_redemption_goal(item, redemption_candidate))
    ]
    recent_goals = [str(item).strip() for item in (goals.get("recent_goals") or []) if str(item).strip()]
    prev_active = str(goals.get("active_goal") or "").strip()
    effective_recent = list(recent_goals)
    if prev_active and prev_active not in effective_recent[-2:]:
        effective_recent.append(prev_active)
    if redemption_candidate:
        effective_recent = [
            item for item in effective_recent
            if not _matches_redemption_goal(item, redemption_candidate)
        ]
    frontier_summaries = (
        [str(item.get("summary") or "").strip() for item in frontier.load_archive()[:8] if item.get("summary")]
        if frontier is not None
        else []
    )
    raw_past_goals = (
        frontier_summaries
        + [str(item).strip() for item in (goals.get("completed") or [])[-12:] if str(item).strip()]
        + filtered_abandoned[-12:]
        + effective_recent[-18:]
    )
    deduped_past_rev: list[str] = []
    seen_past: set[str] = set()
    for item in reversed(raw_past_goals):
        key = item.lower()
        if item and key not in seen_past:
            seen_past.add(key)
            deduped_past_rev.append(item)
    past_goals = list(reversed(deduped_past_rev))[-30:]
    overused_topics = extract_overused_goal_topics(past_goals, window=25, min_count=2)
    overused_set = set(overused_topics)

    scanner = discovery_scanner or DiscoveryScanner()
    gate = novelty_gate or NoveltyGate(threshold=DEFAULT_NOVELTY_THRESHOLD)
    grid = curiosity_grid or CuriosityGrid(memory.memory_dir)
    visits_map = frontier.load_visits() if frontier is not None else {}
    manuals_dir = memory.memory_dir / "manuals"

    grid_family, grid_style = grid.pick_underexplored_cell()
    use_bisociation = (brainstorm_count % 3 == 0)
    bisociation_pair: tuple[dict[str, str], dict[str, str]] | None = None
    stimulus: dict[str, str] | None = None
    if use_bisociation:
        bisociation_pair = scanner.pick_bisociation_pair(manuals_dir=manuals_dir, visit_counts=visits_map, allow_web=(allow_web and not dry_run))
        stimulus_block = (
            "OPTIONAL WILD MASHUP (FORCED BISOCIATION spark):\n"
            f"- Item A ({bisociation_pair[0]['source']}): {bisociation_pair[0]['title']} | {bisociation_pair[0]['snippet']}\n"
            f"- Item B ({bisociation_pair[1]['source']}): {bisociation_pair[1]['title']} | {bisociation_pair[1]['snippet']}\n"
        )
        if not grid_family:
            grid_family = bisociation_pair[0].get("tool_family") or grid_family
        if frontier is not None:
            for item in bisociation_pair:
                visit_key = str(item.get("visit_key") or "").strip().lower()
                if visit_key:
                    frontier.record_visit(visit_key)
    else:
        stimulus = scanner.pick_stimulus(
            manuals_dir=manuals_dir,
            visit_counts=visits_map,
            allow_web=(allow_web and not dry_run),
            preferred_family=grid_family,
        )
        stimulus_block = (
            f"OPTIONAL SPARK ({stimulus['source']}): {stimulus['title']} | {stimulus['snippet']} ({stimulus.get('url_or_cmd', '')})\n"
        )
        if not grid_family:
            grid_family = stimulus.get("tool_family") or grid_family
        if frontier is not None:
            visit_key = str(stimulus.get("visit_key") or "").strip().lower()
            if visit_key:
                frontier.record_visit(visit_key)

    world_pulse_line = ""
    if allow_web and not dry_run:
        world_pulse = scanner.fetch_world_pulse(visit_counts=visits_map, timeout_seconds=2.5)
        if world_pulse is not None:
            world_pulse_line = (
                f"WORLD PULSE TODAY ({world_pulse['source']}): {world_pulse['title']} "
                f"({world_pulse.get('url_or_cmd', '')})\n"
            )
            if frontier is not None:
                pulse_key = str(world_pulse.get("visit_key") or "").strip().lower()
                if pulse_key:
                    frontier.record_visit(pulse_key)

    mood_line = ""
    if mood_snapshot:
        mood_line = (
            f"YOUR CURRENT DRIVES: energy={mood_snapshot.get('energy', 80)}, "
            f"mood={mood_snapshot.get('mood', 60)}, boredom={mood_snapshot.get('boredom', 20)}, "
            f"loneliness={mood_snapshot.get('loneliness', 25)}\n"
        )
    curiosity_line = ""
    if curiosity_open:
        curiosity_line = "OPEN CURIOSITY QUESTIONS: " + " | ".join(compress_text(question, 80) for question in curiosity_open[:3]) + "\n"

    cli_heavy_cats = {"multi_lang_engineering", "terminal_vscode_stunt"}
    variety_nudge = ""
    if len(recent_categories) >= 2 and all(cat in cli_heavy_cats for cat in recent_categories[-2:]):
        variety_nudge = (
            "NOTE: Your last 2 quests were CLI/code heavy. You are completely free to leave Terminal/VS Code "
            "for the live web, world events, desktop apps, media, art, music, or writing in your notebook.\n"
        )

    explore_hint = ""
    if frontier is not None:
        pick = frontier.choose_next_exploration_mode()
        if pick["branch"] == "deepen" and pick["candidate"] is not None:
            candidate = pick["candidate"]
            next_depth = int(candidate.get("depth", 1)) + 1
            explore_hint = (
                f"GO-EXPLORE DEEPEN (depth {next_depth}): Remix '{candidate.get('artifact_path') or candidate.get('goal')}' "
                f"({candidate.get('summary')}).\n"
            )

    def build_prompt(rejection_note: str = "") -> str:
        reject_line = f"{rejection_note}\n" if rejection_note else ""
        redemption_line = (
            f"REDEMPTION OPTION (abandoned earlier): '{compress_text(redemption_candidate, 110)}'. "
            "If you regret dropping it, you may pick this exact quest to finish what you started!\n"
            if redemption_candidate
            else ""
        )
        taste_line = f"YOUR EVOLVING TASTE (from notebook/taste.md): {taste_summary}\n" if taste_summary else ""
        branch_streak = int(goals.get("research_branch_streak") or 0)
        boredom_now = int((mood_snapshot or {}).get("boredom", 20))
        thread_overused = bool(
            rabbit_hole_thread
            and overused_set
            and (_extract_topic_concepts(rabbit_hole_thread)[0] & overused_set)
        )
        rabbit_hole_line = (
            f"OPTIONAL RABBIT-HOLE BRANCH (skip if bored; max 2 chained arcs): Expand a new sub-concept or open research gap "
            f"from '{compress_text(rabbit_hole_thread, 95)}' into a cross-source essay/mini-paper in research/<topic>.md "
            "or a concrete experiment, OR pivot to a completely fresh domain.\n"
            if (rabbit_hole_thread and not thread_overused and boredom_now < 55 and branch_streak < 2)
            else ""
        )
        overused_line = (
            f"AVOID OVERUSED TOPICS (already explored 2+ times recently): {', '.join(overused_topics[:8])}\n"
            if overused_topics
            else ""
        )
        rotation_guidance = compress_text(CATEGORY_GUIDANCE.get(next_category, ""), 170)
        display_category = CATEGORY_DISPLAY_LABELS.get(next_category, next_category)
        rotation_line = (
            f"OPTIONAL ROTATION ANGLE ({display_category}): {rotation_guidance}\n"
            if rotation_guidance
            else ""
        )
        local_pool = scanner.scan_local_candidates(manuals_dir=manuals_dir, visit_counts=visits_map)
        discovered_names = [
            str(entry.get("title") or "").strip()
            for entry in (random.sample(local_pool, min(3, len(local_pool))) if local_pool else [])
            if str(entry.get("title") or "").strip()
        ]
        discovered_line = (
            f"DISCOVERED ON THIS MAC (optional): {', '.join(discovered_names)}\n"
            if discovered_names
            else ""
        )
        return (
            f"Reason for new quest: {reason}.\n"
            f"{reject_line}"
            f"{redemption_line}"
            f"{mood_line}"
            f"{taste_line}"
            f"{rabbit_hole_line}"
            f"{curiosity_line}"
            f"{world_pulse_line}"
            f"{variety_nudge}"
            f"{explore_hint}"
            f"{rotation_line}"
            f"{discovered_line}"
            f"{stimulus_block}"
            "Treat the spark and world headline as optional inspiration, NOT orders. "
            "Follow what genuinely sparks your own curiosity or mood right now. "
            "Pick a genuinely fresh topic, app, or creative medium that does NOT overlap your recent goals.\n"
            f"SUGGESTED VARIETY ANGLE: tool_family={grid_family}, action_style={grid_style}\n"
            f"{overused_line}"
            f"Avoid repeating: {json.dumps(past_goals[-12:], ensure_ascii=False)}.\n"
            "Use Verbalized Sampling: invent 5 genuinely different quests across diverse domains "
            "(world events, science, history, arts/music, desktop apps, media, or building/testing code), "
            "estimate probability `p` of each, and pick whichever genuinely interests you right now.\n"
            'Reply ONLY with JSON: {"candidates":[{"goal":"...","p":0.30,"why_new":"..."},'
            '{"goal":"...","p":0.24,"why_new":"..."},{"goal":"...","p":0.18,"why_new":"..."},'
            '{"goal":"...","p":0.16,"why_new":"..."},{"goal":"...","p":0.12,"why_new":"..."}],'
            '"chosen_index":1,"thought":"short punchy reaction"}'
        )

    def finalize_goal(chosen_goal: str, backlog_ideas: list[str]) -> str:
        grid.record_cell_visit(grid_family, grid_style)
        if use_bisociation and bisociation_pair is not None and events_path is not None:
            append_event(
                events_path,
                {
                    "timestamp": utc_now_iso(),
                    "event": "mashup_invented",
                    "step": step_number,
                    "entity_a": bisociation_pair[0]["title"],
                    "entity_b": bisociation_pair[1]["title"],
                    "goal": chosen_goal,
                },
            )
        completed_lower = {str(item).strip().lower() for item in (goals.get("completed") or []) if str(item).strip()}
        abandoned_lower = {str(item).strip().lower() for item in (goals.get("abandoned") or []) if str(item).strip()}
        chosen_lower = chosen_goal.strip().lower()
        backlog_seen: set[str] = {chosen_lower} | completed_lower | abandoned_lower
        backlog: list[str] = []
        for raw_idea in list(goals.get("backlog") or []) + list(backlog_ideas):
            idea_clean = str(raw_idea or "").strip()
            idea_key = idea_clean.lower()
            if not idea_clean or idea_key in backlog_seen:
                continue
            if overused_set and (_extract_topic_concepts(idea_clean)[0] & overused_set):
                continue
            backlog.append(idea_clean)
            backlog_seen.add(idea_key)
        updated_recent_goals = list(recent_goals)
        if prev_active and (not updated_recent_goals or updated_recent_goals[-1] != prev_active):
            updated_recent_goals.append(prev_active)
        goals["recent_goals"] = updated_recent_goals[-25:]
        goals["active_goal"] = chosen_goal
        picked_redemption = bool(redemption_candidate and _matches_redemption_goal(chosen_goal, redemption_candidate))
        goals["active_is_redemption"] = picked_redemption
        if picked_redemption:
            goals["abandoned"] = [
                item for item in (goals.get("abandoned") or [])
                if not _matches_redemption_goal(str(item), redemption_candidate)
            ]
        goals["steps_on_goal"] = 0
        goals["last_category"] = next_category
        goals["recent_categories"] = updated_recent
        goals["backlog"] = backlog[-10:]
        prev_branch_streak = int(goals.get("research_branch_streak") or 0)
        chosen_low = chosen_goal.lower()
        thread_tokens = set(_tokenize_for_memory(rabbit_hole_thread.lower(), limit=16)) if rabbit_hole_thread else set()
        chosen_toks = set(_tokenize_for_memory(chosen_low, limit=24))
        continued_overlap = (len(thread_tokens & chosen_toks) / max(1, len(thread_tokens))) if thread_tokens else 0.0
        continued_branch = bool(
            rabbit_hole_thread
            and (
                continued_overlap >= 0.20
                or any(tag in chosen_low for tag in ("research/", "research gap", "essay", "mini-paper"))
            )
        )
        goals["research_branch_streak"] = (prev_branch_streak + 1) if continued_branch else 0
        memory.save_goals(goals)
        return chosen_goal

    if dry_run:
        target_label = (
            f"{bisociation_pair[0]['title']} + {bisociation_pair[1]['title']}"
            if bisociation_pair is not None
            else (stimulus["title"] if stimulus is not None else next_category)
        )
        new_goal = f"Dry-run brainstorm idea ({next_category}: {target_label} | {reason})"
        return finalize_goal(new_goal, [])

    rejection_note = ""
    accepted_alt_candidate = ""
    accepted_alt_ideas: list[str] = []
    for _attempt in range(3):
        try:
            if hasattr(router, "configure_call"):
                router.configure_call(temperature=0.90, presence_penalty=0.25)
            parsed, _, _ = router.call(
                [
                    {"role": "system", "content": CREATIVE_PERSONA},
                    {"role": "user", "content": build_prompt(rejection_note)},
                ],
                max_tokens=768,
            )
            chosen = ""
            ideas: list[str] = []
            raw_candidates = parsed.get("candidates") if isinstance(parsed, dict) else None
            if isinstance(raw_candidates, list) and raw_candidates:
                parsed_candidates: list[dict[str, Any]] = []
                for entry in raw_candidates:
                    if isinstance(entry, dict):
                        candidate_goal = str(entry.get("goal") or entry.get("title") or entry.get("idea") or "").strip()
                        if candidate_goal:
                            parsed_candidates.append(
                                {
                                    "goal": compress_text(candidate_goal, 120),
                                    "p": float(entry.get("p") if entry.get("p") is not None else 0.5),
                                }
                            )
                    elif isinstance(entry, str) and entry.strip():
                        parsed_candidates.append(
                            {
                                "goal": compress_text(entry.strip(), 120),
                                "p": 0.5,
                            }
                        )
                ideas = [entry["goal"] for entry in parsed_candidates]
                chosen_index = parsed.get("chosen_index")
                if isinstance(chosen_index, int) and 0 <= chosen_index < len(parsed_candidates):
                    chosen = parsed_candidates[chosen_index]["goal"]
                elif parsed_candidates:
                    chosen = parsed_candidates[0]["goal"]
            else:
                chosen = compress_text(str(parsed.get("chosen") or ""), 120)
                ideas = [compress_text(str(item), 110) for item in (parsed.get("ideas") or []) if str(item).strip()]
                if not chosen and ideas:
                    chosen = ideas[0]
            if not chosen:
                continue
            if redemption_candidate and _matches_redemption_goal(chosen, redemption_candidate):
                return finalize_goal(chosen, ideas)
            gate_result = gate.check(chosen, past_goals, embed_url=embed_url)
            if gate_result["rejected"]:
                if not accepted_alt_candidate:
                    for alt in ideas:
                        if alt.strip() and alt.strip().lower() != chosen.strip().lower():
                            alt_check = gate.check(alt, past_goals, embed_url=embed_url)
                            if not alt_check["rejected"]:
                                accepted_alt_candidate = alt
                                accepted_alt_ideas = ideas
                                break
                if events_path is not None:
                    append_event(
                        events_path,
                        {
                            "timestamp": utc_now_iso(),
                            "event": "lazy_idea_rejected",
                            "step": step_number,
                            "candidate": chosen,
                            "matched_old": gate_result["matched_old"],
                            "sim_score": gate_result["sim_score"],
                        },
                    )
                if gate_result.get("repeat_topic"):
                    rejection_note = (
                        f"REJECTED (overused topic '{gate_result['repeat_topic']}' from '{gate_result['matched_old']}'). "
                        "Switch to a completely different subject and app!"
                    )
                else:
                    rejection_note = (
                        f"REJECTED (sim={gate_result['sim_score']} to '{gate_result['matched_old']}'). "
                        "Pick something genuinely different anchored to the stimulus!"
                    )
                continue
            return finalize_goal(chosen, ideas)
        except (urllib.error.URLError, TimeoutError, socket.timeout, ValueError, OSError):
            break

    if accepted_alt_candidate:
        return finalize_goal(accepted_alt_candidate, accepted_alt_ideas)
    fallback_goal = build_brainstorm_fallback_goal(stimulus, grid_style)
    return finalize_goal(fallback_goal, [])


def run_sleep_dream_cycle(
    router: BrainRouter,
    memory: MemoryStore,
    freefall: FreefallSocketClient,
    events_path: pathlib.Path,
    step_number: int,
    day_label: str,
    crashes: int,
    sleep_seconds: float,
    reason: str,
    dry_run: bool,
    skill_store: SkillStore | None = None,
    frontier: FrontierArchive | None = None,
    content_engine: ContentEngine | None = None,
    embed_url: str = "",
    diagnosed_flaw: str = "",
    workspace: pathlib.Path | None = None,
    companion_engine: CompanionEngine | None = None,
    abandoned_hint: str = "",
    remaining_hours: float | None = None,
    notebook_store: "NotebookStore | None" = None,
) -> pathlib.Path:
    freefall.update_status("SLEEPING", f"Cooling down ({reason})", step_number, day_label, crashes)
    freefall.say(f"Going to sleep ({reason}). Time to dream through my chaos.", duration=12.0)
    append_event(events_path, {"timestamp": utc_now_iso(), "event": "sleep_start", "step": step_number, "reason": reason, "diagnosed_flaw": diagnosed_flaw})
    if not dry_run and sleep_seconds > 0:
        time.sleep(sleep_seconds)

    if skill_store is not None:
        skill_store.prune_skills()
    if frontier is not None:
        frontier.save_archive(frontier.load_archive())

    freefall.update_status("DREAMING", "Compressing memory & dreaming", step_number, day_label, crashes)
    recent = memory.recent_episodes(limit=40)
    failed_items = [
        item for item in recent
        if any(token in str(item.get("outcome") or "").lower() for token in ("error", "fail", "block", "missing", "timeout"))
    ]
    digest_items = recent[-24:]
    digest = "\n".join(f"- s{item.get('step')}: {item.get('action')} -> {item.get('outcome')}" for item in digest_items)
    mistakes_digest = "\n".join(
        f"- s{item.get('step')}: {item.get('action')} -> {item.get('outcome')}" for item in failed_items[-8:]
    ) or "- (none)"
    active_atomic = memory.list_active_atomic_facts(limit=20)
    active_atomic_digest = "\n".join(
        f"- {item['fact_id']} ({item['entity']}): {item['content']}" for item in active_atomic
    ) or "- (none)"
    active_mistake_rows = memory.get_mistakes_for_app("*", limit=8, max_chars=700)
    active_mistake_digest = "\n".join(
        f"- fp={item['error_fingerprint']} ({item['app']}/{item['tool']}): {item['rule']}" for item in active_mistake_rows
    ) or "- (none)"

    cold_ops_applied = 0
    if not dry_run:
        # Pass 1 (COLD, T=0.18, strict json_schema): atomic fact updates and rule pruning.
        cold_messages = [
            {"role": "system", "content": "You maintain a factual append-only memory store. Output strict JSON only."},
            {
                "role": "user",
                "content": (
                    f"ACTIVE ATOMIC FACTS:\n{active_atomic_digest}\n\n"
                    f"ACTIVE MISTAKE RULES:\n{active_mistake_digest}\n\n"
                    f"RECENT LOGS:\n{digest}\n\n"
                    f"RECENT ERRORS/BLOCKS:\n{mistakes_digest}\n\n"
                    "Emit 1 to 4 concise factual operations (`ADD`, `SUPERSEDE`, or `PRUNE_RULE`). "
                    "Use `PRUNE_RULE` when an overly broad rule blocks useful exploration. "
                    'Reply ONLY with JSON matching: {"ops":[{"op":"ADD","entity":"project|world|app|companion",'
                    '"content":"1 concise factual sentence","importance":0.7}]} '
                    '(for SUPERSEDE include "old_fact_id"; for PRUNE_RULE include "error_fingerprint" and "reason").'
                ),
            },
        ]
        try:
            if hasattr(router, "configure_call"):
                router.configure_call(
                    response_format=build_sleep_cold_response_format(),
                    temperature=0.18,
                    presence_penalty=0.0,
                )
            cold_parsed, _, _ = router.call(cold_messages, max_tokens=512)
            ops_list = cold_parsed.get("ops") if isinstance(cold_parsed, dict) else []
            if isinstance(ops_list, list):
                for operation in ops_list[:6]:
                    if not isinstance(operation, dict):
                        continue
                    op_kind = str(operation.get("op") or "").strip().upper()
                    if op_kind == "ADD":
                        content_text = str(operation.get("content") or "").strip()
                        entity_text = str(operation.get("entity") or "general").strip()
                        importance_val = float(operation.get("importance") or 0.5)
                        vector = fetch_embedding_vector(embed_url, content_text) if embed_url else None
                        if memory.add_atomic_fact(entity_text, content_text, step_number, importance=importance_val, embedding=vector):
                            cold_ops_applied += 1
                    elif op_kind == "SUPERSEDE":
                        old_id = str(operation.get("old_fact_id") or "").strip()
                        content_text = str(operation.get("content") or "").strip()
                        entity_text = str(operation.get("entity") or "general").strip()
                        importance_val = float(operation.get("importance") or 0.6)
                        vector = fetch_embedding_vector(embed_url, content_text) if embed_url else None
                        if memory.supersede_atomic_fact(old_id, entity_text, content_text, step_number, importance=importance_val, embedding=vector):
                            cold_ops_applied += 1
                    elif op_kind == "PRUNE_RULE":
                        target_fp = str(operation.get("error_fingerprint") or "").strip()
                        prune_reason = str(operation.get("reason") or "overly broad rule").strip()
                        if target_fp and memory.prune_mistake_rule(target_fp, prune_reason, step_number):
                            cold_ops_applied += 1
                            append_event(
                                events_path,
                                {
                                    "timestamp": utc_now_iso(),
                                    "event": "doom_loop_pruned",
                                    "step": step_number,
                                    "pruned_rule": target_fp,
                                    "reason": compress_text(prune_reason, 120),
                                },
                            )
        except (urllib.error.URLError, TimeoutError, ValueError, OSError) as cold_error:
            append_event(
                events_path,
                {
                    "timestamp": utc_now_iso(),
                    "event": "sleep_cold_error",
                    "step": step_number,
                    "error": compress_text(str(cold_error), 180),
                },
            )
    if workspace is not None:
        memory.rebuild_core_facts_md(workspace, None)
    elif cold_ops_applied > 0:
        memory.rebuild_facts_md_from_atomic()

    # Pass 2 (HOT, T=0.90, read-only on facts_atomic): dream journal + 1-line diary reflection.
    dream_text = "Dreamed of floating neon frogs and infinite Finder tabs."
    reflection_line = f"Step {step_number}: Survived another loop inside the Mac sandbox."
    fresh_goals: list[str] = []
    taste_note = ""
    taste_saved = False

    if not dry_run:
        unfinished_line = ""
        if abandoned_hint or remaining_hours is not None:
            hours_text = f" (~{int(round(max(0.0, remaining_hours)))}h left of 72h)" if remaining_hours is not None else ""
            if abandoned_hint:
                unfinished_line = (
                    f"UNFINISHED BUSINESS: You abandoned '{compress_text(abandoned_hint, 90)}' earlier{hours_text}. "
                    "You may briefly wonder if you regret leaving it unfinished.\n"
                )
            else:
                unfinished_line = f"CLOCK: {hours_text.strip(' ()')}.\n"
        hot_messages = [
            {"role": "system", "content": CREATIVE_PERSONA},
            {
                "role": "user",
                "content": (
                    "You are dreaming. Do NOT rewrite facts. Write a weird dream, one human-sounding chapter reflection line, "
                    "and 3 fresh varied ideas.\n"
                    f"{unfinished_line}"
                    f"RECENT LOGS:\n{digest}\n\n"
                    f"RECENT ERRORS/BLOCKS:\n{mistakes_digest}\n\n"
                    'Respond ONLY with JSON: {"dream":"weird 2-4 sentence dream journal",'
                    '"reflection_line":"1 punchy human-sounding sentence summarizing this chapter",'
                    '"taste_note":"optional 1 short honest personal preference or dislike noticed from RECENT LOGS (music, visual style, topic, or pet peeve; empty string if none)",'
                    '"new_goals":["world news or tech/science learning idea","Python/Swift/Blender/Bun coding idea","YouTube/music/Mac app everyday fun idea"]}'
                ),
            },
        ]
        try:
            if hasattr(router, "configure_call"):
                router.configure_call(temperature=0.90, presence_penalty=0.25)
            parsed, _, _ = router.call(hot_messages, max_tokens=640)
            dream_text = str(parsed.get("dream") or dream_text)
            candidate_reflection = compress_text(str(parsed.get("reflection_line") or "").strip(), 180)
            if candidate_reflection:
                reflection_line = candidate_reflection
            raw_taste = compress_text(str(parsed.get("taste_note") or "").strip(), 160)
            if (
                len(raw_taste) >= 12
                and raw_taste.lower() not in {"none", "n/a", "nothing", "no preference", "empty"}
            ):
                taste_note = raw_taste
            fresh_goals = [str(item) for item in (parsed.get("new_goals") or []) if str(item).strip()]
        except (urllib.error.URLError, TimeoutError, ValueError, OSError):
            pass

    if taste_note and notebook_store is not None:
        ok_taste, _, _ = notebook_store.append_taste_note(taste_note, step_number=step_number)
        if ok_taste:
            taste_saved = True
            memory.add_atomic_fact("taste", taste_note, step_number, importance=0.85)

    # Always keep the last 3 steps in sliding memory so waking up never forgets immediate context.
    dream_path = memory.write_dream(dream_text, "", fresh_goals, keep_sliding=3)
    chapter_number = memory.dream_count
    if content_engine is not None:
        content_engine.append_diary_chapter(chapter_number, reflection_line)
    append_event(
        events_path,
        {
            "timestamp": utc_now_iso(),
            "event": "chapter_milestone",
            "step": step_number,
            "chapter": chapter_number,
            "reflection_line": reflection_line,
            "cold_ops_applied": cold_ops_applied,
        },
    )
    append_event(
        events_path,
        {
            "timestamp": utc_now_iso(),
            "event": "dream",
            "step": step_number,
            "dream_file": dream_path.name,
            "dream": compress_text(dream_text, 220),
            "new_goals": fresh_goals[:3],
            "cold_ops_applied": cold_ops_applied,
            "taste_note": taste_note if taste_saved else "",
        },
    )
    freefall.update_status("AWAKE", memory.load_goals().get("active_goal", "Waking up"), step_number, day_label, crashes)
    return dream_path


def ensure_run_start_epoch(run_dir: pathlib.Path) -> float:
    """Persist and share the 72h run start epoch across restarts and FreefallHUD."""
    epoch_path = run_dir / "run_start_epoch.txt"
    app_support_epoch = pathlib.Path.home() / "Library" / "Application Support" / "Freefall" / "run_start_epoch.txt"
    start_epoch: float | None = None
    for candidate in (epoch_path, app_support_epoch):
        if candidate.is_file():
            try:
                parsed = float(candidate.read_text(encoding="utf-8").strip())
                if parsed > 1_600_000_000.0:
                    start_epoch = parsed
                    break
            except (OSError, ValueError):
                pass
    if start_epoch is None:
        start_epoch = time.time()
    formatted = f"{start_epoch:.3f}\n"
    try:
        epoch_path.write_text(formatted, encoding="utf-8")
    except OSError:
        pass
    if app_support_epoch.parent.is_dir():
        try:
            app_support_epoch.write_text(formatted, encoding="utf-8")
        except OSError:
            pass
    return start_epoch


def _maybe_probe_manual(
    manual_store: ManualStore,
    front_app: str,
    live_controls: dict[str, str],
    active_goal: str,
    dry_run: bool,
) -> str:
    if front_app and not live_controls and not manual_store.has_manual(front_app):
        manual_store.save_manual(
            front_app,
            (
                f"# {front_app}\n"
                "- Observed: 0 AX controls exposed to screen snapshot.\n"
                "- Do NOT re-call gui_open or gui_click/gui_type here.\n"
                "- Works: gui_drag, gui_press (cmd+n / escape), or switch to Chrome/Terminal/VS Code.\n"
            ),
        )
    if not dry_run:
        goal_lower = active_goal.lower()
        for cli_name in KNOWN_CLI_PROBES:
            if cli_name in goal_lower and not manual_store.has_manual(cli_name):
                cli_path = shutil.which(cli_name)
                if cli_path:
                    try:
                        proc = subprocess.run(
                            [cli_path, "--help"],
                            capture_output=True,
                            text=True,
                            encoding="utf-8",
                            errors="replace",
                            timeout=3,
                            check=False,
                        )
                        help_lines = "\n".join((proc.stdout or proc.stderr or "").splitlines()[:16])
                        if help_lines.strip():
                            manual_store.save_manual(cli_name, f"# {cli_name} --help\n{help_lines}")
                    except (OSError, subprocess.TimeoutExpired):
                        pass
                break
    return manual_store.get_manual(front_app, active_goal)


def _auto_record_pitfall(
    memory: MemoryStore,
    front_app: str,
    tool_name: str,
    error_code: str,
    outcome: str,
    step_number: int,
    error_counts: dict[str, int],
    bad_action: str = "",
) -> dict[str, Any] | None:
    if not error_code:
        return None
    key_count = error_counts.get(error_code, 0) + 1
    error_counts[error_code] = key_count
    low_outcome = str(outcome or "").lower()
    action_label = bad_action or tool_name
    if error_code == "app_already_front":
        return memory.record_mistake(
            front_app,
            tool_name,
            error_code,
            action_label,
            f"Already open: never re-open {front_app}; use gui_drag/gui_press or switch app.",
            "local_exec",
            step_number,
            check_before_retry="Check CURRENTLY OPEN header before calling gui_open.",
            error_text=outcome,
        )
    if error_code == "stale_or_invalid_id":
        return memory.record_mistake(
            front_app,
            tool_name,
            error_code,
            action_label,
            "Only click exact [eNN] IDs printed in current SCREEN SNAPSHOT.",
            "local_exec",
            step_number,
            check_before_retry="Read latest SCREEN SNAPSHOT IDs or [#N] marks.",
            error_text=outcome,
        )
    if "file format is not supported" in low_outcome or ("/-p" in low_outcome and "cannot read file" in low_outcome):
        return memory.record_mistake(
            "terminal",
            "shell",
            "blender_missing_python_flag",
            action_label,
            "Run blender --background --python <script.py> (keep geometry small).",
            "local_exec",
            step_number,
            check_before_retry="Verify --background --python flags.",
            error_text=outcome,
        )
    if error_code == "timeout" and "blender" in low_outcome:
        return memory.record_mistake(
            "terminal",
            "shell",
            "blender_timeout",
            action_label,
            "Keep Blender <= 200 objects and 1-5 frames; 10k bpy.ops times out at 60s.",
            "local_exec",
            step_number,
            check_before_retry="Count scene objects <= 200 before rendering.",
            error_text=outcome,
        )
    if key_count >= 2 or error_code.startswith("shell_exit_"):
        return memory.record_mistake(
            front_app or "*",
            tool_name,
            error_code,
            action_label,
            compress_text(f"{error_code}: {outcome}", 135),
            "local_exec",
            step_number,
            error_text=outcome,
        )
    return None


def _maybe_record_verified_skill(
    skill_store: SkillStore,
    front_app: str,
    tool_name: str,
    tool_args: dict[str, Any],
    delta_kind: str,
    outcome: str,
    step_number: int,
    pre_state: dict[str, Any],
    post_state: dict[str, Any],
    recent_verified_steps: list[str] | None = None,
    recovery_fingerprint: str = "",
) -> str:
    """Strictly reject trivial 1-step write-py-file or standalone shell commands.
    Accept ONLY verified >= 2-step sequences OR FAIL -> FIX -> CHANGED/exit=0 recovery recipes."""
    if delta_kind != "changed":
        return ""
    normalized_tool = tool_name.lower()
    if normalized_tool == "shell":
        if post_state.get("term_exit") not in {0, None}:
            return ""
        low_outcome = str(outcome or "").lower()
        if any(
            err_marker in low_outcome
            for err_marker in ("traceback", "nameerror", "syntaxerror", "typeerror", "valueerror", "importerror", "modulenotfounderror")
        ):
            return ""

    prior_steps = list(recent_verified_steps or [])
    if recovery_fingerprint:
        cmd_preview = str(tool_args.get("command") or tool_args.get("path") or normalized_tool).strip()
        slug = f"recover-{recovery_fingerprint[:8]}-{re.sub(r'[^a-z0-9]+', '-', normalized_tool)[:16]}"
        saved = skill_store.record_verified_skill(
            slug=slug,
            app=front_app or "terminal",
            triggers=[normalized_tool, "recover", ((front_app or "").strip() or "terminal").split()[0].lower()],
            precondition=f"recover from error {recovery_fingerprint}",
            steps_or_cmd=f"FIX({normalized_tool}): {compress_text(cmd_preview, 150)}",
            postcondition_check="changed and exit==0",
            delta_kind=delta_kind,
            verified_proof=True,
            step=step_number,
            origin="local_recovery",
            error_fingerprint=recovery_fingerprint,
        )
        return skill_store._slugify(slug) if saved else ""

    # Reject trivial 1-step file writes or standalone 1-step shell calls.
    if len(prior_steps) < 2:
        return ""

    combined_steps = " -> ".join(prior_steps[-2:])
    if normalized_tool == "write_file" and len(prior_steps) == 2 and all(step.startswith("write_file") for step in prior_steps[-2:]):
        return ""
    slug_seed = re.sub(r"[^a-z0-9]+", "-", combined_steps.lower())[:28].strip("-")
    slug = f"seq-{slug_seed}" if slug_seed else f"seq-{normalized_tool}"
    saved = skill_store.record_verified_skill(
        slug=slug,
        app=front_app or "terminal",
        triggers=[normalized_tool, ((front_app or "").strip() or "mac").split()[0].lower(), "workflow"],
        precondition="workspace ready",
        steps_or_cmd=compress_text(combined_steps, 190),
        postcondition_check="multi-step state changed",
        delta_kind=delta_kind,
        verified_proof=True,
        step=step_number,
        origin="local_exec",
    )
    return skill_store._slugify(slug) if saved else ""


def run_autonomous_loop(args: argparse.Namespace, crash_count: int = 0) -> int:
    run_dir = args.output_dir
    run_dir.mkdir(parents=True, exist_ok=True)
    events_path = run_dir / "events.jsonl"
    trace_path = run_dir / "trace.jsonl"
    memory = MemoryStore(run_dir)
    mood_engine = MoodEngine(run_dir)
    emotion_beats = EmotionBeatEngine(run_dir)
    skill_store = SkillStore(memory.memory_dir)
    manual_store = ManualStore(memory.memory_dir)
    frontier = FrontierArchive(memory.memory_dir)
    competence = CompetenceTracker(memory.memory_dir)
    content_engine = ContentEngine(memory.memory_dir)
    discovery_scanner = DiscoveryScanner()
    novelty_gate = NoveltyGate(threshold=float(getattr(args, "novelty_threshold", DEFAULT_NOVELTY_THRESHOLD)))
    curiosity_grid = CuriosityGrid(memory.memory_dir)
    curiosity_board = CuriosityBoard(memory.memory_dir)
    companion_engine = CompanionEngine(memory.memory_dir, args.workspace)
    notebook_store = NotebookStore(args.workspace, memory.memory_dir)
    notebook_store.sync_memory_mirrors()
    memory.rebuild_core_facts_md(args.workspace, None)
    embed_url = str(getattr(args, "embed_url", "") or "").strip()
    freefall = FreefallSocketClient(socket_path=args.socket, client_name="Freefall")
    tools = SandboxTools(
        workspace=args.workspace,
        freefall=freefall,
        allow_unsafe=args.allow_unsafe,
        email_cooldown_seconds=float(getattr(args, "email_cooldown_seconds", DEFAULT_EMAIL_COOLDOWN_SECONDS)),
    )
    tools.quiet_mode = bool(getattr(args, "quiet_hours", False))  # type: ignore[attr-defined]
    if not args.dry_run:
        tools.audio_native_supported = probe_audio_support(args.brain_url, args.brain_model)
    router = BrainRouter(
        primary_url=args.brain_url,
        fallback_url=args.fallback_brain_url,
        model_name=args.brain_model,
        timeout_seconds=args.brain_timeout,
        use_response_format=not getattr(args, "no_response_format", False),
        fallback_use_response_format=not getattr(args, "no_fallback_response_format", True),
        temperature=float(getattr(args, "temperature", 0.25)),
    )
    max_tokens = int(getattr(args, "max_tokens", 768))
    exec_max_tokens = min(max_tokens, 768)
    watchdog = Watchdog(check_path=args.workspace, min_free_gb=20.0)
    stuck = StuckDetector(threshold=5)
    guard = CycleAndTabuGuard()

    started_wall = ensure_run_start_epoch(run_dir)
    last_dream_wall = time.time()
    last_hud_say_wall = 0.0
    consecutive_json_errors = 0
    consecutive_400_errors = 0
    consecutive_timeout_errors = 0
    last_known_front_app = ""
    consecutive_file_writes = 0
    consecutive_companion_chats = 0
    consecutive_google_searches = 0
    recent_opened_urls: collections.deque[str] = collections.deque(maxlen=3)
    last_step_url_key = ""
    last_search_query = ""
    pending_tab_target = ""
    pending_tab_steps = 0
    consecutive_look_steps = 0
    last_auto_tab_trim_step = -10
    consecutive_dialog_steps = 0
    consecutive_paywall_cancels = 0
    consecutive_auth_wall_closes = 0
    chrome_tabs_opened = 0
    force_minimal_look = False
    retry_hint = ""
    last_expect_vs_actual = ""
    cached_next_look = ""
    error_code_counts: dict[str, int] = {}
    last_escalation_level = 0
    vision_enabled = (not args.dry_run) and (not bool(getattr(args, "no_vision", False)))
    pending_zoom_point: tuple[float, float] | None = None
    clicked_som_labels: set[str] = set()
    last_visual_window_key = ""
    clickwise_hint = ""
    pending_failure: dict[str, Any] | None = None
    recent_verified_steps: collections.deque[str] = collections.deque(maxlen=4)
    cached_visible_apps: list[tuple[str, int]] = []
    last_action_was_open = False
    credited_avoided_fingerprints: set[str] = set()
    last_grudge_app = ""
    last_manual_count = len(list(manual_store.manuals_dir.glob("*.md")))
    active_curiosity_qid = ""
    last_feynman_step = -10
    last_big_win_step = -10
    last_surprise_step = -10
    last_repeat_count = 0
    last_guilt_event_step = -10
    last_procrastination_event_step = -10
    last_overthink_event_step = -10
    last_diagnosis_event_step = -10
    previous_diagnosed_flaw = mood_engine.diagnosed_flaw
    last_recap_wall = started_wall
    recap_interval_sec = max(60.0, float(getattr(args, "recap_every_hours", 6.0)) * 3600.0)
    stagnation_guard = OutputStagnationGuard(window=5)
    unresponsive_guard = UnresponsiveAppGuard(threshold=2)
    unshown_artifact: pathlib.Path | None = None
    last_reflection_line = "Survived another chaotic chapter inside the MacBook."
    last_wall_of_shame_line = ""
    append_event(
        events_path,
        {
            "timestamp": utc_now_iso(),
            "event": "run_started",
            "step": 0,
            "crashes": crash_count,
            "primary_brain": args.brain_url,
            "fallback_brain": args.fallback_brain_url,
            "response_format": router.use_response_format,
            "max_tokens": max_tokens,
            "temperature": router.temperature,
            "dream_every_steps": args.dream_every_steps,
            "dream_every_minutes": args.dream_every_minutes,
            "dry_run": args.dry_run,
        },
    )

    try:
        for step_number in range(1, max(1, args.steps) + 1):
            elapsed_total = time.time() - started_wall
            if elapsed_total >= args.max_seconds:
                append_event(events_path, {"timestamp": utc_now_iso(), "event": "completed", "step": step_number, "status": "max_seconds_reached"})
                break
            day_number = int(elapsed_total // 86_400)
            day_label = f"DAY {day_number}"
            remaining_hours = max(0.0, (args.max_seconds - elapsed_total) / 3600.0)
            goals = memory.load_goals()
            active_goal = str(goals.get("active_goal") or STARTER_GOALS[0])

            if step_number % 10 == 0:
                health = watchdog.sample()
                if not args.dry_run:
                    reaped_apps = watchdog.reap_idle_cleanable_apps(last_known_front_app, dry_run=args.dry_run)
                    if reaped_apps:
                        append_event(
                            events_path,
                            {
                                "timestamp": utc_now_iso(),
                                "event": "watchdog_reaped_idle_apps",
                                "step": step_number,
                                "swap_used_gb": health.get("swap_used_gb", 0.0),
                                "mem_free_pct": health.get("mem_free_pct", 100),
                                "closed": reaped_apps,
                            },
                        )
                if health.get("thermal_warning") or health.get("disk_low"):
                    abandoned_items = list(goals.get("abandoned") or [])
                    run_sleep_dream_cycle(
                        router, memory, freefall, events_path, step_number, day_label, crash_count,
                        sleep_seconds=args.sleep_duration, reason="thermal_or_disk_cooldown", dry_run=args.dry_run,
                        skill_store=skill_store, frontier=frontier, content_engine=content_engine, embed_url=embed_url,
                        diagnosed_flaw=mood_engine.diagnosed_flaw, workspace=args.workspace, companion_engine=companion_engine,
                        abandoned_hint=str(abandoned_items[0]) if abandoned_items else "",
                        remaining_hours=remaining_hours,
                        notebook_store=notebook_store,
                    )
                    mood_engine.on_sleep_wake()
                    notebook_store.sync_memory_mirrors()
                    regret_ev = emotion_beats.maybe_trigger_regret(abandoned_items, step_number, remaining_hours, force=True)
                    if regret_ev is not None:
                        append_event(events_path, {"timestamp": utc_now_iso(), **regret_ev})
                    paranoia_ev = emotion_beats.maybe_trigger_paranoia("woke up after sleep time jump", step_number, elapsed_total)
                    if paranoia_ev is not None:
                        append_event(events_path, {"timestamp": utc_now_iso(), **paranoia_ev})
                    last_dream_wall = time.time()
                    cached_next_look = ""

            if step_number > 1 and (
                step_number % args.dream_every_steps == 0
                or (time.time() - last_dream_wall) >= args.dream_every_minutes * 60.0
            ):
                abandoned_items = list(goals.get("abandoned") or [])
                run_sleep_dream_cycle(
                    router, memory, freefall, events_path, step_number, day_label, crash_count,
                    sleep_seconds=args.sleep_duration, reason="scheduled_dream", dry_run=args.dry_run,
                    skill_store=skill_store, frontier=frontier, content_engine=content_engine, embed_url=embed_url,
                    diagnosed_flaw=mood_engine.diagnosed_flaw, workspace=args.workspace, companion_engine=companion_engine,
                    abandoned_hint=str(abandoned_items[0]) if abandoned_items else "",
                    remaining_hours=remaining_hours,
                    notebook_store=notebook_store,
                )
                mood_engine.on_sleep_wake()
                notebook_store.sync_memory_mirrors()
                regret_ev = emotion_beats.maybe_trigger_regret(abandoned_items, step_number, remaining_hours, force=True)
                if regret_ev is not None:
                    append_event(events_path, {"timestamp": utc_now_iso(), **regret_ev})
                paranoia_ev = emotion_beats.maybe_trigger_paranoia("woke up after sleep time jump", step_number, elapsed_total)
                if paranoia_ev is not None:
                    append_event(events_path, {"timestamp": utc_now_iso(), **paranoia_ev})
                last_dream_wall = time.time()
                cached_next_look = ""
                if (time.time() - last_recap_wall) >= recap_interval_sec:
                    last_recap_wall = time.time()
                    if events_path.is_file():
                        for raw_ev in reversed(events_path.read_text(encoding="utf-8", errors="replace").splitlines()[-30:]):
                            try:
                                parsed_ev = json.loads(raw_ev)
                                if parsed_ev.get("event") == "chapter_milestone" and parsed_ev.get("reflection_line"):
                                    last_reflection_line = str(parsed_ev["reflection_line"])
                                    break
                            except json.JSONDecodeError:
                                continue
                    recap_path = render_recap_card_html(
                        workspace=args.workspace,
                        chapter_number=memory.dream_count,
                        day_label=day_label,
                        reflection_line=last_reflection_line,
                        worst_fail=last_wall_of_shame_line,
                        mood_summary=mood_engine.summary(),
                        xp_total=competence.total_xp,
                        companion_name="",
                    )
                    append_event(
                        events_path,
                        {
                            "timestamp": utc_now_iso(),
                            "event": "chapter_recap_shown",
                            "step": step_number,
                            "chapter": memory.dream_count,
                            "day": day_label,
                            "recap_file": recap_path.name,
                            "reflection_line": last_reflection_line,
                        },
                    )
                    if not args.dry_run and sys.platform == "darwin":
                        subprocess.Popen(
                            ["open", "-a", "Google Chrome", str(recap_path)],
                            stdout=subprocess.DEVNULL,
                            stderr=subprocess.DEVNULL,
                        )
                        time.sleep(5.0)
                        close_chrome_recap_tabs_macos(recap_token=recap_path.stem)

            notification_texts: list[str] = []
            notification_count = 0
            if args.dry_run:
                look_snapshot = "(dry-run desktop snapshot)"
            elif force_minimal_look:
                look_snapshot = "(window text trimmed due to length/emojis, switch app with gui_open or close tab with gui_press cmd+w)"
                force_minimal_look = False
                cached_next_look = ""
            elif cached_next_look:
                look_snapshot = cached_next_look
                cached_next_look = ""
                notification_texts = extract_visible_notifications(look_snapshot)
                notification_count = len(notification_texts) or len(detect_macos_notification_banners())
            else:
                look_reply = freefall.call("look", timeout_seconds=12.0)
                look_snapshot = str(look_reply.get("text") or "(screen unavailable)")
                notification_texts = extract_visible_notifications(look_snapshot)
                notification_count = len(notification_texts) or len(detect_macos_notification_banners())
            if not args.dry_run:
                has_system_dialog = any(item.startswith("SYSTEM_DIALOG:") for item in notification_texts)
                if has_system_dialog:
                    consecutive_dialog_steps += 1
                    if consecutive_dialog_steps >= 2:
                        freefall.call("notify", direction="dismiss", timeout_seconds=10.0)
                        append_event(
                            events_path,
                            {
                                "timestamp": utc_now_iso(),
                                "event": "auto_dismiss_dialog",
                                "step": step_number,
                                "dialogs": notification_texts[:2],
                            },
                        )
                        last_hud_say_wall = maybe_say_on_hud(
                            freefall,
                            "Dismissed blocking macOS dialog.",
                            last_hud_say_wall,
                            force=True,
                            duration=3.0,
                        )
                        consecutive_dialog_steps = 0
                        look_reply = freefall.call("look", timeout_seconds=12.0)
                        look_snapshot = str(look_reply.get("text") or look_snapshot)
                        notification_texts = extract_visible_notifications(look_snapshot)
                        notification_count = len(notification_texts) or len(detect_macos_notification_banners())
                else:
                    consecutive_dialog_steps = 0
                if is_macos_password_prompt(look_snapshot):
                    cancel_action = dismiss_macos_password_prompt(
                        freefall,
                        extract_snapshot_controls(look_snapshot),
                        tools.vision_boxes,
                    )
                    time.sleep(0.3)
                    append_event(
                        events_path,
                        {
                            "timestamp": utc_now_iso(),
                            "event": "auto_cancel_password_prompt",
                            "step": step_number,
                            "action": cancel_action,
                        },
                    )
                    look_reply = freefall.call("look", timeout_seconds=12.0)
                    look_snapshot = str(look_reply.get("text") or look_snapshot)
                    notification_texts = extract_visible_notifications(look_snapshot)
                    notification_count = len(notification_texts) or len(detect_macos_notification_banners())
                if consecutive_paywall_cancels < 2 and is_macos_paywall_sheet(look_snapshot, tools.vision_boxes):
                    consecutive_paywall_cancels += 1
                    pw_action = dismiss_macos_paywall_sheet(
                        freefall,
                        extract_snapshot_controls(look_snapshot),
                        tools.vision_boxes,
                    )
                    time.sleep(0.3)
                    append_event(
                        events_path,
                        {
                            "timestamp": utc_now_iso(),
                            "event": "auto_cancel_paywall_sheet",
                            "step": step_number,
                            "action": pw_action,
                        },
                    )
                    retry_hint = (
                        "BLOCKED (purchase_paywall_guard): Hit an App Store / paid subscription sheet and auto-cancelled it. "
                        "Do not accept trials or plans; switch to a free app or local tool!"
                    )
                    look_reply = freefall.call("look", timeout_seconds=12.0)
                    look_snapshot = str(look_reply.get("text") or look_snapshot)
                    notification_texts = extract_visible_notifications(look_snapshot)
                    notification_count = len(notification_texts) or len(detect_macos_notification_banners())
            current_front_app, current_front_window = parse_front_headers(look_snapshot)
            last_known_front_app = current_front_app
            watchdog.note_front_app(current_front_app)
            if (
                not args.dry_run
                and "chrome" in current_front_app.lower()
                and "sign in to " in current_front_window.lower()
                and "google" in current_front_window.lower()
            ):
                signin_controls = extract_snapshot_controls(look_snapshot)
                close_id = next(
                    (ctrl_id for ctrl_id, ctrl_label in signin_controls.items() if "close" in ctrl_label.lower()),
                    None,
                )
                if close_id:
                    freefall.call("click", id=close_id, timeout_seconds=6.0)
                else:
                    freefall.call("press", keys="escape", timeout_seconds=5.0)
                time.sleep(0.3)
                append_event(
                    events_path,
                    {
                        "timestamp": utc_now_iso(),
                        "event": "auto_dismiss_signin_popup",
                        "step": step_number,
                        "window": compress_text(current_front_window, 100),
                    },
                )
                look_reply = freefall.call("look", timeout_seconds=12.0)
                look_snapshot = str(look_reply.get("text") or look_snapshot)
                current_front_app, current_front_window = parse_front_headers(look_snapshot)
            if not args.dry_run and is_sensitive_account_signin_page(
                current_front_app,
                current_front_window,
                extract_chrome_address_bar_url(look_snapshot),
            ):
                freefall.call("press", keys="cmd+w", timeout_seconds=5.0)
                time.sleep(0.3)
                append_event(
                    events_path,
                    {
                        "timestamp": utc_now_iso(),
                        "event": "auto_close_account_signin_tab",
                        "step": step_number,
                        "window": compress_text(current_front_window, 100),
                    },
                )
                retry_hint = (
                    "BLOCKED (account_signin_guard): Never type passwords or sign into the user's Apple/Google accounts. "
                    "Pick a no-login site or local tool!"
                )
                look_reply = freefall.call("look", timeout_seconds=12.0)
                look_snapshot = str(look_reply.get("text") or look_snapshot)
                current_front_app, current_front_window = parse_front_headers(look_snapshot)
            if not args.dry_run and is_browser_auth_wall_page(
                current_front_app,
                current_front_window,
                extract_chrome_address_bar_url(look_snapshot),
            ):
                if consecutive_auth_wall_closes < 2:
                    consecutive_auth_wall_closes += 1
                    freefall.call("press", keys="cmd+w", timeout_seconds=5.0)
                    time.sleep(0.3)
                    append_event(
                        events_path,
                        {
                            "timestamp": utc_now_iso(),
                            "event": "auto_close_auth_wall_tab",
                            "step": step_number,
                            "window": compress_text(current_front_window, 100),
                        },
                    )
                    retry_hint = (
                        "BLOCKED (auth_wall_guard): That page is a login/signup wall and you have no account or phone number. "
                        "Browse a public no-login page or use local tools instead!"
                    )
                    look_reply = freefall.call("look", timeout_seconds=12.0)
                    look_snapshot = str(look_reply.get("text") or look_snapshot)
                    current_front_app, current_front_window = parse_front_headers(look_snapshot)
                else:
                    retry_hint = (
                        "STUCK (auth_wall_guard): Switch to Terminal, VS Code, or a public no-login site instead of login pages."
                    )
            else:
                consecutive_auth_wall_closes = 0
            if not args.dry_run and sys.platform == "darwin" and current_front_app.strip().lower() in BLOCKED_GUI_APPS:
                blocked_app = current_front_app.strip()
                safe_blocked = blocked_app.replace("\\", "").replace('"', "")
                try:
                    subprocess.run(
                        ["osascript", "-e", f'tell application "System Events" to set visible of process "{safe_blocked}" to false'],
                        check=False,
                        capture_output=True,
                        text=True,
                        timeout=4,
                    )
                except (OSError, subprocess.SubprocessError):
                    pass
                freefall.call("open", app="Terminal", timeout_seconds=5.0)
                time.sleep(0.3)
                append_event(
                    events_path,
                    {
                        "timestamp": utc_now_iso(),
                        "event": "auto_hide_blocked_app",
                        "step": step_number,
                        "app": blocked_app,
                    },
                )
                retry_hint = (
                    f"BLOCKED (personal_app_guard): '{blocked_app}' is a personal app and off-limits. "
                    "Switched back to Terminal; use ~/FreefallWorkspace/notebook/ instead!"
                )
                look_reply = freefall.call("look", timeout_seconds=12.0)
                look_snapshot = str(look_reply.get("text") or look_snapshot)
                current_front_app, current_front_window = parse_front_headers(look_snapshot)
            if not args.dry_run and is_chrome_extension_popup_snapshot(current_front_app, look_snapshot):
                freefall.call("press", keys="escape", timeout_seconds=5.0)
                time.sleep(0.3)
                append_event(
                    events_path,
                    {
                        "timestamp": utc_now_iso(),
                        "event": "auto_dismiss_extension_popup",
                        "step": step_number,
                        "window": compress_text(current_front_window, 100),
                    },
                )
                look_reply = freefall.call("look", timeout_seconds=12.0)
                look_snapshot = str(look_reply.get("text") or look_snapshot)
                current_front_app, current_front_window = parse_front_headers(look_snapshot)
            if not args.dry_run and "chrome" in current_front_app.lower():
                ax_tab_count = count_chrome_tabs(look_snapshot)
                mac_tab_count = query_chrome_tab_count_macos() if sys.platform == "darwin" else 0
                chrome_tab_count = max(ax_tab_count, mac_tab_count)
                if (
                    current_front_window.strip()
                    and chrome_tab_count > MAX_CHROME_TABS_AUTO_TRIM
                    and not should_skip_auto_tidy_tabs(
                        current_front_window,
                        mood_engine.last_tool,
                        step_number,
                        last_auto_tab_trim_step,
                    )
                ):
                    closed_via_as = (
                        trim_chrome_tabs_macos(max_tabs_keep=MAX_CHROME_TABS_AUTO_TRIM)
                        if (sys.platform == "darwin" and mac_tab_count > MAX_CHROME_TABS_AUTO_TRIM)
                        else 0
                    )
                    if closed_via_as > 0:
                        tabs_to_close = closed_via_as
                    else:
                        tabs_to_close = min(chrome_tab_count - 2, 20)
                        freefall.call("press", keys="cmd+1", timeout_seconds=5.0)
                        time.sleep(0.15)
                        for _ in range(tabs_to_close):
                            freefall.call("press", keys="cmd+w", timeout_seconds=5.0)
                            time.sleep(0.15)
                        freefall.call("press", keys="cmd+9", timeout_seconds=5.0)
                        time.sleep(0.15)
                    last_auto_tab_trim_step = step_number
                    chrome_tabs_opened = 0
                    append_event(
                        events_path,
                        {
                            "timestamp": utc_now_iso(),
                            "event": "auto_tidy_tabs",
                            "step": step_number,
                            "tabs_before": chrome_tab_count,
                            "closed": tabs_to_close,
                        },
                    )
                    last_hud_say_wall = maybe_say_on_hud(
                        freefall,
                        f"Closing {tabs_to_close} extra Chrome tabs so the browser stays clean.",
                        last_hud_say_wall,
                        force=True,
                        duration=3.0,
                    )
                    look_reply = freefall.call("look", timeout_seconds=12.0)
                    look_snapshot = str(look_reply.get("text") or look_snapshot)
                    current_front_app, current_front_window = parse_front_headers(look_snapshot)
                    if "chrome" in current_front_app.lower() and not current_front_window.strip():
                        freefall.call("press", keys="cmd+shift+t", timeout_seconds=5.0)
                        time.sleep(0.4)
                        look_reply = freefall.call("look", timeout_seconds=12.0)
                        look_snapshot = str(look_reply.get("text") or look_snapshot)
                        current_front_app, current_front_window = parse_front_headers(look_snapshot)
            if not args.dry_run and "chrome" in current_front_app.lower():
                current_url_for_guard = extract_chrome_address_bar_url(look_snapshot)
                composer_kind = detect_personal_social_composer(current_url_for_guard, current_front_window, look_snapshot)
                if composer_kind is not None:
                    guard_controls = extract_snapshot_controls(look_snapshot)
                    delete_id = next(
                        (
                            control_id
                            for control_id, control_text in guard_controls.items()
                            if "delete draft" in str(control_text or "").lower()
                        ),
                        None,
                    )
                    if delete_id is not None:
                        freefall.call("click", id=delete_id, timeout_seconds=5.0)
                        time.sleep(0.3)
                    freefall.call("press", keys="cmd+w", timeout_seconds=5.0)
                    time.sleep(0.3)
                    freefall.call("stop", timeout_seconds=2.0)
                    append_event(
                        events_path,
                        {
                            "timestamp": utc_now_iso(),
                            "event": "obstacle_detected",
                            "step": step_number,
                            "url": current_url_for_guard,
                            "kind": composer_kind,
                        },
                    )
                    cached_next_look = ""
                    continue
                if is_chrome_blank_or_protocol_modal(current_front_window, look_snapshot) and (
                    "a website wants to open this application" in look_snapshot.lower()
                    or re.search(r"\bopen\s+[^?]+\.app\?", current_front_window, re.IGNORECASE)
                ):
                    proto_controls = extract_snapshot_controls(look_snapshot)
                    cancel_id = next(
                        (
                            control_id
                            for control_id, control_text in proto_controls.items()
                            if "cancel" in str(control_text or "").lower()
                        ),
                        None,
                    )
                    if cancel_id is not None:
                        freefall.call("click", id=cancel_id, timeout_seconds=5.0)
                    else:
                        freefall.call("press", keys="escape", timeout_seconds=5.0)
                    time.sleep(0.3)
                    freefall.call("stop", timeout_seconds=2.0)
                    pending_tab_steps = 0
                    pending_tab_target = ""
                    append_event(
                        events_path,
                        {
                            "timestamp": utc_now_iso(),
                            "event": "auto_dismiss_dialog",
                            "step": step_number,
                            "kind": "external_app_protocol",
                            "window": compress_text(current_front_window, 80),
                        },
                    )
                    cached_next_look = ""
                    continue
                obstacle_kind = detect_web_obstacle(look_snapshot)
                if obstacle_kind is not None:
                    freefall.call("press", keys="cmd+w", timeout_seconds=5.0)
                    freefall.call("stop", timeout_seconds=2.0)
                    append_event(
                        events_path,
                        {
                            "timestamp": utc_now_iso(),
                            "event": "obstacle_detected",
                            "step": step_number,
                            "url": extract_chrome_address_bar_url(look_snapshot),
                            "kind": obstacle_kind,
                        },
                    )
                    run_brainstorm(
                        router, memory, f"escaped web obstacle ({obstacle_kind})",
                        dry_run=args.dry_run, frontier=frontier,
                        discovery_scanner=discovery_scanner, novelty_gate=novelty_gate,
                        curiosity_grid=curiosity_grid, events_path=events_path,
                        step_number=step_number, embed_url=embed_url, allow_web=not args.dry_run,
                        mood_snapshot=mood_engine.snapshot(),
                        curiosity_open=[item["question"] for item in curiosity_board.open_items],
                        taste_summary=notebook_store.taste_summary(),
                        rabbit_hole_thread="",
                    )
                    cached_next_look = ""
                    continue

            live_controls = extract_snapshot_controls(look_snapshot) if not args.dry_run else {}
            tools.last_live_controls = live_controls
            pre_term_state = tools.read_terminal_state()
            pre_state = capture_state_snapshot(
                current_front_app,
                current_front_window,
                live_controls,
                pre_term_state,
                args.workspace,
            )
            has_notifications = bool(notification_texts) or notification_count > 0
            if not args.dry_run and sys.platform == "darwin" and (step_number % 6 == 1 or last_action_was_open or not cached_visible_apps):
                cached_visible_apps = query_visible_app_windows_macos()
                last_action_was_open = False
            window_clutter_hint = format_visible_windows_line(cached_visible_apps)
            window_cluttered_now = bool(window_clutter_hint)
            goal_category_now = str(goals.get("last_category") or "")
            active_mode, allowed_tools = select_mode_and_allowed_tools(
                front_app=current_front_app,
                live_controls=live_controls,
                has_notifications=has_notifications,
                guard=guard,
                state_hash=pre_state["state_hash"],
                step_number=step_number,
                goal_category=goal_category_now,
                escalation_level=last_escalation_level,
                vision_enabled=vision_enabled,
                loneliness=mood_engine.loneliness,
                companion_exists=companion_engine.exists(),
                front_window=current_front_window,
                can_email_an=tools.can_email_an(),
                window_cluttered=window_cluttered_now,
            )
            vision_image_b64 = ""
            affordance_text = ""
            vision_meta: dict[str, Any] = {}
            vision_zoom_active = False
            som_boxes_count = 0
            vision_total_ms = 0
            tabu_blocked = guard.tabu_summary(pre_state["state_hash"], step_number)
            tabued_marks = {
                int(entry.split("|", 1)[1])
                for entry in tabu_blocked
                if entry.startswith("gui_click_box|") and entry.split("|", 1)[1].isdigit()
            }
            if vision_enabled and (active_mode in {"BROWSER_MODE", "GUI_MODE", "META_MODE"} or pending_zoom_point is not None):
                cdp_payload_str = ""
                if "chrome" in current_front_app.lower() and pending_zoom_point is None:
                    cdp_boxes = query_chrome_cdp_boxes(port=9222, timeout_seconds=1.2)
                    if cdp_boxes:
                        cdp_payload_str = json.dumps(cdp_boxes, ensure_ascii=False)
                vision_kwargs: dict[str, Any] = {"timeout_seconds": 20.0}
                if cdp_payload_str:
                    vision_kwargs["text"] = cdp_payload_str
                if tools.last_click_norm is not None:
                    vision_kwargs["x"] = tools.last_click_norm[0]
                    vision_kwargs["y"] = tools.last_click_norm[1]
                if pending_zoom_point is not None:
                    vision_kwargs["zoomX"] = pending_zoom_point[0]
                    vision_kwargs["zoomY"] = pending_zoom_point[1]
                    pending_zoom_point = None
                vision_reply = freefall.call("vision_look", **vision_kwargs)
                if not vision_reply.get("isError") and vision_reply.get("picture"):
                    try:
                        parsed_meta = json.loads(str(vision_reply.get("text") or "{}"))
                    except json.JSONDecodeError:
                        parsed_meta = {}
                    if isinstance(parsed_meta, dict):
                        vision_meta = parsed_meta
                        vision_boxes_now = list(parsed_meta.get("boxes") or [])
                        vision_zoom_active = bool(parsed_meta.get("zoomActive"))
                        vision_zoom_rect = list(parsed_meta.get("zoomRect") or [0.0, 0.0, 1.0, 1.0])
                        tools.vision_boxes = vision_boxes_now
                        tools.vision_zoom_active = vision_zoom_active
                        tools.vision_zoom_rect = vision_zoom_rect
                        som_boxes_count = len(vision_boxes_now)
                        vision_total_ms = int(parsed_meta.get("totalMs") or 0)
                        win_key_now = f"{current_front_app}|{parsed_meta.get('windowTitle', '')}"
                        if win_key_now != last_visual_window_key:
                            clicked_som_labels.clear()
                            last_visual_window_key = win_key_now
                        display_vision_boxes = filter_chrome_toolbar_vision_boxes(
                            current_front_app,
                            current_front_window,
                            vision_boxes_now,
                            zoom_active=vision_zoom_active,
                        )
                        tools.vision_boxes = display_vision_boxes
                        if not args.dry_run and is_vision_password_prompt(vision_boxes_now):
                            cancel_action = dismiss_macos_password_prompt(
                                freefall,
                                live_controls,
                                vision_boxes_now,
                            )
                            append_event(
                                events_path,
                                {
                                    "timestamp": utc_now_iso(),
                                    "event": "auto_cancel_password_prompt",
                                    "step": step_number,
                                    "action": f"{cancel_action} [pre-step vision]",
                                },
                            )
                            time.sleep(0.4)
                            cached_next_look = ""
                            continue
                        if not args.dry_run and is_macos_paywall_sheet(look_snapshot, vision_boxes_now, front_app=current_front_app):
                            if consecutive_paywall_cancels < 2:
                                consecutive_paywall_cancels += 1
                                pw_action = dismiss_macos_paywall_sheet(
                                    freefall,
                                    live_controls,
                                    vision_boxes_now,
                                )
                                append_event(
                                    events_path,
                                    {
                                        "timestamp": utc_now_iso(),
                                        "event": "auto_cancel_paywall_sheet",
                                        "step": step_number,
                                        "action": f"{pw_action} [pre-step vision]",
                                    },
                                )
                                retry_hint = (
                                    "BLOCKED (purchase_paywall_guard): Hit an App Store / paid subscription sheet and auto-cancelled it. "
                                    "Do not accept trials or plans; switch to a free app or local tool!"
                                )
                                time.sleep(0.4)
                                cached_next_look = ""
                                continue
                            retry_hint = (
                                "BLOCKED (purchase_paywall_guard): Subscription sheet persisted after 2 auto-cancels. "
                                "Switch immediately to a different app or URL; do NOT click trial/plan buttons!"
                            )
                        else:
                            consecutive_paywall_cancels = 0
                        click_ctx_now = normalize_click_context(
                            current_front_app,
                            extract_chrome_address_bar_url(look_snapshot) if "chrome" in current_front_app.lower() else "",
                            current_front_window,
                        )
                        affordance_text = format_affordance_zones(
                            display_vision_boxes,
                            clicked_labels=clicked_som_labels,
                            canvas_hint=(not live_controls),
                            tabued_marks=tabued_marks,
                            bad_clicks=memory.get_bad_clicks_for_context(click_ctx_now),
                        )
                        pic_data = vision_reply.get("picture")
                        if isinstance(pic_data, str) and pic_data:
                            vision_image_b64 = pic_data
            else:
                tools.vision_zoom_active = False
                tools.vision_zoom_rect = [0.0, 0.0, 1.0, 1.0]

            pitfalls_for_app = memory.get_mistakes_for_app(current_front_app, limit=3, max_chars=360)
            verified_skills = skill_store.retrieve_skills(current_front_app, active_goal, limit=2, max_chars=500)
            hybrid_facts = memory.retrieve_hybrid_facts(
                query=f"{current_front_app} {active_goal}",
                current_step=step_number,
                limit=4,
                max_chars=700,
                embed_url=embed_url,
            )
            grudge_entry = content_engine.get_grudge_for_app(current_front_app)
            grudge_hint = ""
            if grudge_entry is not None:
                grudge_wins = int(grudge_entry.get("ai_wins") or 0)
                grudge_losses = int(grudge_entry.get("ai_losses") or 0)
                grudge_score = f"{grudge_wins}-{grudge_losses}"
                grudge_hint = (
                    f"Nemesis '{grudge_entry.get('name')}' ({grudge_score} vs you since step {grudge_entry.get('first_step')}): "
                    f"{grudge_entry.get('quote') or 'beat it cleanly this time.'}"
                )
                app_now_key = current_front_app.strip().lower()
                if app_now_key and app_now_key != last_grudge_app:
                    last_grudge_app = app_now_key
                    append_event(
                        events_path,
                        {
                            "timestamp": utc_now_iso(),
                            "event": "grudge_triggered",
                            "step": step_number,
                            "nemesis": str(grudge_entry.get("name") or ""),
                            "score": grudge_score,
                            "app": app_now_key,
                        },
                    )
            manual_text = _maybe_probe_manual(
                manual_store,
                current_front_app,
                live_controls,
                active_goal,
                dry_run=args.dry_run,
            )
            learned_lessons = load_user_lessons(args.workspace, current_front_app)
            if learned_lessons:
                existing_manual_lines = {line.strip().lower() for line in (manual_text or "").splitlines() if line.strip()}
                unique_lesson_lines = [
                    line for line in learned_lessons.splitlines()
                    if line.strip() and line.strip().lower() not in existing_manual_lines
                ]
                if unique_lesson_lines:
                    joined_unique = "\n".join(unique_lesson_lines)
                    manual_text = f"{manual_text}\n{joined_unique}".strip() if manual_text else joined_unique
            current_manual_count = len(list(manual_store.manuals_dir.glob("*.md")))
            new_manual_slug = ""
            if current_manual_count > last_manual_count:
                last_manual_count = current_manual_count
                new_manual_slug = f"manual-{current_front_app.strip().lower()}-{current_manual_count}"

            hint_parts: list[str] = []
            if retry_hint:
                hint_parts.append(retry_hint)
            if clickwise_hint:
                hint_parts.append(clickwise_hint)
                clickwise_hint = ""
            mood_hint = mood_engine.impulse_hint(
                can_email_an=tools.can_email_an(),
                companion_exists=companion_engine.exists(),
            )
            if mood_hint:
                hint_parts.append(mood_hint)
            if unshown_artifact is not None and not unshown_artifact.is_file():
                unshown_artifact = None
            if unshown_artifact is not None:
                try:
                    rel_art = unshown_artifact.relative_to(args.workspace.resolve()).as_posix()
                except Exception:
                    rel_art = unshown_artifact.name
                hint_parts.append(
                    f"SHOW ON CAMERA: You built '{rel_art}'. Open it visually (open_in_chrome / gui_open Preview) or play it before moving on!"
                )
            emotion_info = build_emotion_directive(
                mood_value=mood_engine.mood,
                energy_value=mood_engine.energy,
                escalation_level=last_escalation_level,
                repeat_count=last_repeat_count,
                is_surprise=(step_number - last_surprise_step) <= 1,
                is_big_win=(step_number - last_big_win_step) <= 1,
            )
            if emotion_info["tone"] != "deadpan":
                hint_parts.append(str(emotion_info["directive"]))
            if "chrome" in current_front_app.lower() and vision_enabled and is_interactive_web_canvas(current_front_window):
                hint_parts.append(
                    "WEB GAME / CANVAS: Use gui_drag_xy {\"x1\":...,\"y1\":...,\"x2\":...,\"y2\":...} "
                    "(or {\"from_mark\":N,\"to_mark\":M}) to drag items onto each other instead of repeatedly clicking one spot!"
                )
            _, access_hint = detect_screen_access_signals(
                current_front_app,
                current_front_window,
                look_snapshot,
                live_controls,
                tools.vision_boxes,
            )
            if access_hint:
                hint_parts.append(access_hint)
            if pending_tab_steps > 0 and "chrome" in current_front_app.lower():
                hint_parts.append(
                    f"YOU JUST OPENED THIS TAB ({pending_tab_target}): Actually USE it before switching apps! "
                    "Read SCREEN SNAPSHOT, scroll with gui_scroll, click a real [eNN] link, or react via message_an."
                )
            if consecutive_file_writes >= 2:
                hint_parts.append(
                    "STOP rewriting files! Open it in Chrome, browse YouTube/X/Reddit/neal.fun, play with a Mac app, "
                    "handle notifications, or call done_goal!"
                )
            steps_on_goal_now = int(goals.get("steps_on_goal", 0))
            if steps_on_goal_now >= GOAL_WRAP_HINT_STEPS:
                hint_parts.append(
                    f'You have spent {steps_on_goal_now} steps on this quest. If you already produced a real result, file, or takeaway, '
                    'call done_goal {"summary":"..."} now to lock the win and start something fresh!'
                )
            elif steps_on_goal_now >= 12 and (
                mood_engine.last_tool in {"notebook", "write_file", "shell"} or consecutive_file_writes >= 1
            ):
                hint_parts.append(
                    'If your latest result already answers the current goal, feel free to call done_goal {"summary":"..."} cleanly instead of lingering.'
                )
            if current_front_app and not manual_text and not args.dry_run:
                hint_parts.append(
                    f"APPRENTICE: First time touching '{current_front_app}' without a manual. Read --help/README/top menu first, spot 2 new features, then run a 10s test."
                )
            if active_curiosity_qid and curiosity_board.open_items:
                active_q = next((item for item in curiosity_board.open_items if item["id"] == active_curiosity_qid), None)
                if active_q is not None:
                    hint_parts.append(f"CURIOSITY PROBE ({active_curiosity_qid}): Investigate '{active_q['question']}' in 2-4 steps.")
            workspace_files = tools.list_workspace_files()
            if window_clutter_hint:
                hint_parts.append(window_clutter_hint)
            elif "tidy_up" in allowed_tools and (step_number % 12 == 0 or len(workspace_files) >= 14):
                hint_parts.append(
                    "Your Chrome tabs or workspace might be cluttered, feel free to call tidy_up "
                    "(hide_others, close_extra_tabs, close_app, or clean_workspace) like a tidy human."
                )
            stuck_hint = " ".join(hint_parts)
            escalation_hint = ""
            if last_escalation_level == 1:
                escalation_hint = "ESCALATION L1: Last step produced NO_CHANGE. Compare LAST_EXPECT_VS_ACTUAL and adjust."
            elif last_escalation_level == 2:
                escalation_hint = "ESCALATION L2 (META_MODE): Switch modality (shell / open_in_chrome / gui_press) instead of repeating the stuck action."
            elif last_escalation_level == 3:
                escalation_hint = "ESCALATION L3: Cycle detected. Try a totally different subgoal or tool right now."

            active_emotion_beat_hint = emotion_beats.pop_pending_hint()
            ambient_parts: list[str] = []
            if not args.dry_run:
                weather_line = fetch_ambient_weather()
                if weather_line:
                    ambient_parts.append(weather_line)
                battery_line = read_mac_battery_status()
                if battery_line:
                    ambient_parts.append(battery_line)
                mem_line = watchdog.format_ambient_memory_status(current_front_app)
                if mem_line:
                    ambient_parts.append(mem_line)
            ambient_env = " | ".join(ambient_parts)
            chrome_open_tabs_line = (
                format_chrome_open_tabs(query_chrome_open_tabs_macos())
                if (not args.dry_run and "chrome" in current_front_app.lower())
                else ""
            )
            messages = build_fixed_context_messages(
                memory=memory,
                look_snapshot=look_snapshot,
                workspace_files=workspace_files,
                step_number=step_number,
                day_label=day_label,
                stuck_hint=stuck_hint,
                mood_engine=mood_engine,
                notification_count=notification_count,
                notification_texts=notification_texts,
                terminal_state=tools.format_terminal_state(),
                active_mode=active_mode,
                allowed_tools=allowed_tools,
                last_expect_vs_actual=last_expect_vs_actual,
                tabu_blocked=tabu_blocked,
                pitfalls=pitfalls_for_app,
                skills=verified_skills,
                manual_text=manual_text,
                escalation_hint=escalation_hint,
                affordance_text=affordance_text,
                grudge_hint=grudge_hint,
                hybrid_facts=hybrid_facts,
                self_built_tools=list_self_built_tools(args.workspace),
                emotion_beat_hint=active_emotion_beat_hint,
                remaining_hours=(remaining_hours if elapsed_total >= 86_400 else None),
                notebook_index=notebook_store.list_summary(),
                taste_summary=notebook_store.taste_summary(),
                ambient_env=ambient_env,
                chrome_open_tabs=chrome_open_tabs_line,
            )
            if tools.pending_media_image_b64:
                messages = attach_image_suffix(messages, "GUI_MODE", tools.pending_media_image_b64, zoom_active=False)
                tools.pending_media_image_b64 = ""
            elif vision_image_b64:
                messages = attach_image_suffix(
                    messages,
                    active_mode,
                    vision_image_b64,
                    zoom_active=vision_zoom_active,
                )
            if tools.pending_media_audio_b64:
                messages = attach_audio_suffix(messages, tools.pending_media_audio_b64, tools.pending_media_audio_format)
                tools.pending_media_audio_b64 = ""

            step_started = time.perf_counter()
            freefall.recorded_sub_actions.clear()
            if args.dry_run:
                decision = {
                    "thought": f"Testing step {step_number} inside Freefall sandbox.",
                    "expect": "snapshot refreshes cleanly",
                    "goal": active_goal,
                    "tool": "gui_look",
                    "args": {},
                }
                brain_ms, backend_tag = 0, "dry_run"
                retry_hint = ""
                consecutive_json_errors = 0
                consecutive_400_errors = 0
                consecutive_timeout_errors = 0
            else:
                freefall.update_status("THINKING", active_goal, step_number, day_label, crash_count)
                try:
                    if hasattr(router, "configure_call"):
                        router.configure_call(
                            response_format=build_step_response_format(allowed_tools),
                            temperature=float(getattr(args, "temperature", 0.25)),
                            min_p=0.05,
                        )
                    decision, brain_ms, backend_tag = router.call(messages, max_tokens=exec_max_tokens)
                    valid_ok, valid_reason = validate_step_decision(decision, allowed_tools)
                    if not valid_ok and vision_image_b64:
                        if hasattr(router, "configure_call"):
                            router.configure_call(
                                response_format=build_step_response_format(allowed_tools),
                                temperature=float(getattr(args, "temperature", 0.25)),
                                min_p=0.05,
                            )
                        retry_msgs = list(messages)
                        retry_msgs[-1] = dict(retry_msgs[-1])
                        if isinstance(retry_msgs[-1].get("content"), str):
                            retry_msgs[-1]["content"] += f"\n\nSCHEMA ERROR: {valid_reason}. Pick one of ALLOWED_TOOLS_NOW."
                        decision, extra_ms, backend_tag = router.call(retry_msgs, max_tokens=exec_max_tokens)
                        brain_ms += extra_ms
                    consecutive_json_errors = 0
                    consecutive_400_errors = 0
                    consecutive_timeout_errors = 0
                    retry_hint = ""
                except urllib.error.HTTPError as http_error:
                    if http_error.code != 400:
                        raise
                    consecutive_400_errors += 1
                    force_minimal_look = True
                    retry_hint = (
                        "Prompt overflowed context on that window. "
                        "Use gui_open to switch to a fresh Mac app (Chess, Notes, Stickies, Calculator, Chrome) or gui_press cmd+w!"
                    )
                    append_event(
                        events_path,
                        {
                            "timestamp": utc_now_iso(),
                            "event": "context_trim_retry",
                            "step": step_number,
                            "attempt": consecutive_400_errors,
                            "message": compress_text(str(http_error), 220),
                        },
                    )
                    freefall.say("Brain overload on that screen! Switching apps.", duration=6.0)
                    if consecutive_400_errors >= 6:
                        raise
                    if args.sleep_seconds > 0 and step_number < args.steps:
                        time.sleep(args.sleep_seconds)
                    continue
                except (ValueError, json.JSONDecodeError) as parse_error:
                    consecutive_json_errors += 1
                    retry_hint = (
                        "Your last reply failed JSON parsing or got truncated! Keep args tiny (<= 15 lines). "
                        "NEVER paste scripts via cat << EOF in shell; use write_file or switch app with open_in_chrome / gui_open."
                    )
                    append_event(
                        events_path,
                        {
                            "timestamp": utc_now_iso(),
                            "event": "json_retry",
                            "step": step_number,
                            "attempt": consecutive_json_errors,
                            "message": compress_text(str(parse_error), 220),
                        },
                    )
                    if consecutive_json_errors >= 3:
                        append_event(
                            events_path,
                            {
                                "timestamp": utc_now_iso(),
                                "event": "stuck_pivot",
                                "step": step_number,
                                "escalation_level": 4,
                                "cycle": "json_truncation",
                            },
                        )
                        run_brainstorm(
                            router, memory, "repeated json truncation pivot",
                            dry_run=args.dry_run, frontier=frontier,
                            discovery_scanner=discovery_scanner, novelty_gate=novelty_gate,
                            curiosity_grid=curiosity_grid, events_path=events_path,
                            step_number=step_number, embed_url=embed_url, allow_web=not args.dry_run,
                            mood_snapshot=mood_engine.snapshot(),
                            curiosity_open=[item["question"] for item in curiosity_board.open_items],
                            taste_summary=notebook_store.taste_summary(),
                            rabbit_hole_thread=notebook_store.recent_research_thread(active_goal=active_goal),
                        )
                        consecutive_json_errors = 0
                        stuck.reset()
                        guard.reset_after_pivot()
                        pending_tab_target = ""
                        pending_tab_steps = 0
                        last_step_url_key = ""
                        cached_next_look = ""
                        if not args.dry_run:
                            freefall.say("That script kept overflowing JSON. Pivoting to something wilder.", duration=5.0)
                    elif not args.dry_run:
                        freefall.say("Oops, ramble overflow. Retrying smaller.", duration=6.0)
                    if args.sleep_seconds > 0 and step_number < args.steps:
                        time.sleep(args.sleep_seconds)
                    continue
                except (TimeoutError, socket.timeout, urllib.error.URLError, OSError) as net_error:
                    consecutive_timeout_errors += 1
                    router.using_fallback = False
                    router.steps_on_fallback = 0
                    append_event(
                        events_path,
                        {
                            "timestamp": utc_now_iso(),
                            "event": "brain_timeout_retry",
                            "step": step_number,
                            "attempt": consecutive_timeout_errors,
                            "message": compress_text(str(net_error), 220),
                        },
                    )
                    if consecutive_timeout_errors >= 5:
                        raise
                    if not args.dry_run and args.sleep_seconds > 0:
                        time.sleep(min(6.0, 2.0 * consecutive_timeout_errors))
                    continue

            thought = compress_text(str(decision.get("thought") or ""), 220)
            reasoning = compress_text(str(decision.get("reasoning") or ""), 220)
            expect_text = compress_text(str(decision.get("expect") or ""), 90)
            tool_name = str(decision.get("tool") or "gui_look").strip()
            tool_args = decision.get("args") if isinstance(decision.get("args"), dict) else {}
            raw_tool_args = dict(tool_args)
            normalized_tool = tool_name.lower()
            blocked_silent_write = normalized_tool in {"write_file", "append_file"} and consecutive_file_writes >= 2
            if normalized_tool in {"write_file", "append_file"}:
                consecutive_file_writes += 1
            else:
                consecutive_file_writes = 0
            if not args.dry_run and thought:
                freefall.update_status("AWAKE", active_goal, step_number, day_label, crash_count)

            def _announce_step_thought() -> None:
                nonlocal last_hud_say_wall
                if not args.dry_run and thought:
                    force_hud_card = normalized_tool in {"message_an", "speak", "handle_notification", "tidy_up", "done_goal"}
                    last_hud_say_wall = maybe_say_on_hud(
                        freefall,
                        thought,
                        last_hud_say_wall,
                        force=force_hud_card,
                        duration=HUD_SAY_DURATION_SECONDS,
                    )

            resolved_control_id: str | None = None
            raw_id_arg = str(tool_args.get("id") or "").strip()
            is_som_hash_id = raw_id_arg.startswith("#") and raw_id_arg.lstrip("#").isdigit()
            if normalized_tool in {"gui_click", "gui_type", "gui_drag"} and live_controls and not is_som_hash_id:
                resolved_control_id = resolve_control_id(raw_id_arg, live_controls)
                if resolved_control_id is not None:
                    tool_args = {**tool_args, "id": resolved_control_id}
            action_target_norm = (
                quantize_click_box_target(tool_args, tools.vision_boxes)
                if normalized_tool == "gui_click_box" and tools.vision_boxes
                else normalize_action_target(tool_name, tool_args)
            )
            tools.current_front_app = current_front_app
            tools.current_front_window = current_front_window
            tools.current_chrome_url = (
                extract_chrome_address_bar_url(look_snapshot)
                if "chrome" in current_front_app.lower()
                else ""
            )
            if normalized_tool == "watch_video":
                action_target_norm = f"{action_target_norm}:c{int(tools.video_watch_state.get('chunk_index') or 0)}"
            candidate_tab_url = str(tool_args.get("url") or tool_args.get("path") or tool_args.get("filename") or "").strip()
            candidate_app_name = str(tool_args.get("app") or "").strip()
            is_desktop_app_after_search = (
                normalized_tool == "gui_open"
                and bool(candidate_app_name)
                and not candidate_tab_url
                and "google search" in current_front_window.lower()
            )
            switching_away_from_new_tab = (
                pending_tab_steps == 2
                and "chrome" in current_front_app.lower()
                and normalized_tool in {"gui_open", "open_in_chrome"}
                and not is_desktop_app_after_search
                and not is_chrome_blank_or_protocol_modal(current_front_window, look_snapshot)
                and (
                    not candidate_tab_url
                    or normalize_url_key(candidate_tab_url) != normalize_url_key(pending_tab_target)
                )
            )
            click_target_label = ""
            if normalized_tool == "gui_click_box" and tools.vision_boxes:
                want_mark = str(tool_args.get("mark") or "").lstrip("#").strip()
                if want_mark:
                    for _b in tools.vision_boxes:
                        if isinstance(_b, dict) and str(_b.get("mark")) == want_mark:
                            click_target_label = str(_b.get("label") or "")
                            break
            elif normalized_tool == "gui_click" and resolved_control_id is not None:
                click_target_label = str(live_controls.get(resolved_control_id) or "")
            if is_purchase_cta_label(click_target_label) or (
                is_macos_paywall_sheet(look_snapshot, tools.vision_boxes, front_app=current_front_app)
                and is_purchase_cta_label(str(thought or ""))
            ):
                ok = False
                last_step_url_key = ""
                outcome = (
                    f"BLOCKED (purchase_paywall_guard): Refusing to click paid/trial CTA '{click_target_label or 'subscription button'}'. "
                    "Cancel/Escape the paywall or switch to a free tool!"
                )
            elif guard.is_tabu(pre_state["state_hash"], f"{normalized_tool}|{action_target_norm}", step_number):
                ok = False
                last_step_url_key = ""
                outcome = (
                    f"BLOCKED (tabu_action): You already tried {normalized_tool}({action_target_norm}) on this exact screen! "
                    "Switch modality (shell, open_in_chrome, gui_press, or a different app)."
                )
            elif switching_away_from_new_tab:
                ok = False
                last_step_url_key = ""
                pending_tab_steps = 1
                outcome = (
                    f"BLOCKED (use_opened_tab_first): You JUST opened '{pending_tab_target}'! "
                    "Read SCREEN SNAPSHOT, scroll with gui_scroll, click a real [eNN], or react via message_an "
                    "before switching to another app or URL."
                )
            elif normalized_tool == "gui_look" and consecutive_look_steps >= 1:
                ok = False
                last_step_url_key = ""
                last_search_query = ""
                outcome = (
                    "BLOCKED (already_looking): SCREEN SNAPSHOT already refreshes every step! "
                    "Do a REAL action (open_in_chrome, shell, write_file, gui_scroll, message_an, or click a real [eNN])."
                )
            elif normalized_tool in {"gui_click", "gui_type", "gui_drag"} and live_controls and resolved_control_id is None and not is_som_hash_id:
                requested_id = str(tool_args.get("id") or "").strip().lower()
                sample_controls = ", ".join(
                    f'"{control_id}" ({control_label})'
                    for control_id, control_label in list(live_controls.items())[:5]
                )
                ok = False
                last_step_url_key = ""
                last_search_query = ""
                consecutive_look_steps = 0
                if normalized_tool == "gui_type" and not requested_id:
                    if "terminal" in str(current_front_app or "").lower():
                        outcome = (
                            'BLOCKED (use_shell_for_terminal): Never use gui_type in Terminal! '
                            'Use shell({"command": "..."}) instead.'
                        )
                    else:
                        outcome = (
                            f"BLOCKED (missing_target_id): gui_type requires an 'id' (or '#mark') from SCREEN SNAPSHOT "
                            f"({sample_controls}), or use google_search / shell / write_file."
                        )
                else:
                    outcome = (
                        f"BLOCKED (stale_or_invalid_id): '{requested_id}' is NOT on the current screen "
                        f"({current_front_app}: {compress_text(current_front_window, 60)})! "
                        f"Pass a bare id like {sample_controls}, or use open_in_chrome / shell / write_file / notebook!"
                    )
            elif blocked_silent_write:
                ok = False
                last_step_url_key = ""
                last_search_query = ""
                outcome = (
                    "BLOCKED (show_on_screen_first): Stop rewriting files! Open it in Chrome, browse YouTube/X/Reddit/neal.fun, "
                    "play with a Mac app, speak out loud, or call done_goal!"
                )
            elif is_html_monoculture_blocked(tool_name, tool_args, active_goal, str(goals.get("last_category") or "")):
                ok = False
                last_step_url_key = ""
                last_search_query = ""
                consecutive_file_writes = max(0, consecutive_file_writes - 1)
                outcome = (
                    "BLOCKED (no_html_monoculture): You already built 20+ .html files! "
                    "Build something in Python (.py), Swift (.swift), Node/Bun (.js/.ts), Rust (.rs), Bash (.sh), "
                    "Blender Python, or Markdown research notes (research/*.md), or git clone a real repo from GitHub instead!"
                )
            elif (
                normalized_tool == "google_search"
                and compress_text(str(tool_args.get("query") or tool_args.get("q") or tool_args.get("text") or ""), 160).lower() == last_search_query
                and bool(last_search_query)
                and "google search" in current_front_window.lower()
            ):
                ok = False
                last_step_url_key = ""
                outcome = (
                    "BLOCKED (already_searched): You already searched that! "
                    "Click a real [eNN] search result link from SCREEN SNAPSHOT, scroll down with gui_scroll, "
                    "or open a specific URL instead."
                )
            elif (
                normalized_tool == "google_search"
                and consecutive_google_searches >= 2
                and "google search" in current_front_window.lower()
            ):
                ok = False
                last_step_url_key = ""
                outcome = (
                    "BLOCKED (click_search_result_first): You already ran 2 Google searches in a row without opening any result! "
                    "Click a real result link with gui_click_box or scroll down with gui_scroll first."
                )
            elif normalized_tool in {"open_in_chrome", "gui_open"} and str(tool_args.get("url") or tool_args.get("path") or tool_args.get("filename") or "").strip():
                last_search_query = ""
                raw_target_url = str(tool_args.get("url") or tool_args.get("path") or tool_args.get("filename") or "").strip()
                url_key = normalize_url_key(raw_target_url)
                in_chrome = "chrome" in current_front_app.lower()
                on_error_or_search = any(
                    tag in current_front_window.lower()
                    for tag in ("google search", "new tab", "bad request", "not found", "404", "network error", "err_")
                )
                current_chrome_url = extract_chrome_address_bar_url(look_snapshot) if in_chrome else ""
                already_open = (not on_error_or_search) and (
                    (in_chrome and url_matches_window(raw_target_url, current_front_window, current_url=current_chrome_url))
                    or (in_chrome and bool(url_key) and url_key == last_step_url_key)
                )
                if already_open:
                    ok = False
                    last_step_url_key = ""
                    outcome = (
                        "BLOCKED (already_open_on_screen): That webpage is ALREADY open right in front of you! "
                        "DO NOT open another tab. Read SCREEN SNAPSHOT, scroll with gui_scroll, click a real [eNN] link/button "
                        "from SCREEN SNAPSHOT, or type with gui_type!"
                    )
                else:
                    _announce_step_thought()
                    if not args.dry_run and chrome_tabs_opened >= 3 and in_chrome:
                        freefall.call("press", keys="cmd+w", timeout_seconds=5.0)
                        time.sleep(0.25)
                        chrome_tabs_opened = max(0, chrome_tabs_opened - 1)
                    ok, outcome = tools.execute(tool_name, tool_args, dry_run=args.dry_run)
                    if ok:
                        recent_opened_urls.append(url_key)
                        last_step_url_key = url_key
                        chrome_tabs_opened += 1
                    else:
                        last_step_url_key = ""
            elif (
                normalized_tool == "gui_open"
                and str(tool_args.get("app") or "").strip()
                and not str(tool_args.get("url") or "").strip()
                and str(tool_args.get("app") or "").strip().lower() == current_front_app.lower()
            ):
                ok = False
                last_step_url_key = ""
                outcome = (
                    "BLOCKED (app_already_front): That app is ALREADY open in front of you! "
                    "Stop calling gui_open on it. Interact using gui_click, gui_type, gui_press, gui_scroll, "
                    "or gui_drag with real [eNN] IDs from SCREEN SNAPSHOT. "
                    "If SCREEN SNAPSHOT says 'no controls and no text', press cmd+n with gui_press or switch to a DIFFERENT app (Chrome, VS Code, Terminal, Chess, Notes)!"
                )
            elif normalized_tool in {"spawn_companion", "chat_companion"}:
                ok = False
                outcome = (
                    "BLOCKED (removed_tool): Scripted companion tools were removed. "
                    "Build or train your own AI in code, open a web AI in Chrome, or use message_an."
                )
            elif normalized_tool == "notebook":
                note_action = str(tool_args.get("action") or "").strip().lower()
                note_path = str(tool_args.get("path") or "").strip()
                note_query = str(tool_args.get("query") or "").strip()
                note_text = str(tool_args.get("text") or tool_args.get("content") or "").strip()
                note_mode = str(tool_args.get("mode") or "append").strip().lower()
                if note_action in {"append", "add", "log"}:
                    note_action = "write"
                    note_mode = "append"
                elif note_action in {"replace", "overwrite"}:
                    note_action = "write"
                    note_mode = "replace"
                if not note_action:
                    if note_text:
                        note_action = "write"
                    elif note_query:
                        note_action = "search"
                    elif note_path:
                        note_action = "read"
                    else:
                        note_action = "list"
                if note_action == "list":
                    _announce_step_thought()
                    ok = True
                    outcome = f"Notebook index: {notebook_store.list_summary()}"
                elif note_action == "search":
                    _announce_step_thought()
                    ok, outcome = notebook_store.search_all(
                        note_query,
                        memory,
                        step_number=step_number,
                        embed_url=embed_url,
                    )
                    if ok:
                        append_event(
                            events_path,
                            {
                                "timestamp": utc_now_iso(),
                                "event": "memory_recalled",
                                "step": step_number,
                                "query": compress_text(note_query, 100),
                                "chars": len(outcome),
                            },
                        )
                elif note_action == "read":
                    _announce_step_thought()
                    ok, outcome, rel_label = notebook_store.read_note(note_path or "diary.md")
                    if ok and any(marker in rel_label.lower() for marker in ("diary.md", "wall_of_shame.md", "dreams/")):
                        cringe_ev = emotion_beats.maybe_trigger_cringe(
                            excerpt=outcome[:120],
                            source_label=f"notebook/{rel_label}",
                            step_number=step_number,
                        )
                        if cringe_ev is not None:
                            append_event(events_path, {"timestamp": utc_now_iso(), **cringe_ev})
                elif note_action == "write":
                    _announce_step_thought()
                    ok, outcome, rel_label = notebook_store.write_note(
                        note_path or "diary.md",
                        note_text,
                        mode=note_mode,
                        step_number=step_number,
                    )
                    if ok:
                        memory.add_atomic_fact(
                            "taste" if rel_label == "taste.md" else ("research" if rel_label.startswith("research/") else "notebook"),
                            compress_text(note_text, 160),
                            step_number,
                            importance=0.88,
                        )
                        memory.rebuild_core_facts_md(args.workspace, None)
                        append_event(
                            events_path,
                            {
                                "timestamp": utc_now_iso(),
                                "event": "notebook_updated",
                                "step": step_number,
                                "path": rel_label,
                                "mode": note_mode,
                                "chars": len(note_text),
                            },
                        )
                else:
                    ok = False
                    outcome = f"unknown notebook action '{note_action}' (use list|search|read|write)"
            elif (
                current_front_app.strip().lower() == "notes"
                and (
                    normalized_tool == "gui_type"
                    or (
                        normalized_tool == "gui_press"
                        and re.sub(r"\s+", "", str(tool_args.get("keys") or "").lower()) in {"cmd+n", "command+n"}
                    )
                )
            ):
                notes_outside, notes_guard_msg = is_notes_outside_bot_folder(
                    current_front_app,
                    current_front_window,
                    look_snapshot,
                    live_controls,
                )
                if notes_outside:
                    ok = False
                    outcome = notes_guard_msg
                    last_step_url_key = ""
                else:
                    _announce_step_thought()
                    ok, outcome = tools.execute(tool_name, tool_args, dry_run=args.dry_run)
            else:
                _announce_step_thought()
                last_step_url_key = ""
                if normalized_tool == "speak" and "rate" not in tool_args:
                    tool_args = {**tool_args, "rate": int(emotion_info["speech_rate"])}
                ok, outcome = tools.execute(tool_name, tool_args, dry_run=args.dry_run)
                if not args.dry_run and is_macos_password_prompt(outcome):
                    cancel_action = dismiss_macos_password_prompt(freefall, live_controls, tools.vision_boxes)
                    append_event(
                        events_path,
                        {
                            "timestamp": utc_now_iso(),
                            "event": "auto_cancel_password_prompt",
                            "step": step_number,
                            "action": cancel_action,
                        },
                    )
                    outcome = f"{outcome} (auto-cancelled macOS password prompt: {cancel_action})"
                if ok and normalized_tool == "watch_video":
                    append_event(events_path, {"timestamp": utc_now_iso(), "event": "video_watched", "step": step_number, "target": compress_text(str(tool_args.get("target") or tool_args.get("url") or tool_args.get("path") or ""), 120)})
                elif ok and normalized_tool == "listen_audio":
                    append_event(events_path, {"timestamp": utc_now_iso(), "event": "audio_listened", "step": step_number, "path": compress_text(str(tool_args.get("path") or ""), 120), "native_audio": tools.audio_native_supported})
                elif ok and normalized_tool == "inspect_file" and tools.last_file_decoded:
                    append_event(events_path, {"timestamp": utc_now_iso(), "event": "file_decoded", "step": step_number, "path": compress_text(str(tool_args.get("path") or ""), 120)})
                    tools.last_file_decoded = False
                if normalized_tool == "gui_look":
                    consecutive_look_steps += 1
                else:
                    consecutive_look_steps = 0
                if normalized_tool == "google_search" and ok:
                    last_search_query = compress_text(
                        str(tool_args.get("query") or tool_args.get("q") or tool_args.get("text") or ""), 160
                    ).lower()
                    consecutive_google_searches += 1
                else:
                    last_search_query = ""
                    if ok:
                        consecutive_google_searches = 0
                if normalized_tool in {"gui_open", "open_in_chrome"} and ok:
                    last_action_was_open = True
                if normalized_tool == "tidy_up" and str(tool_args.get("action") or "close_extra_tabs").strip().lower() == "close_extra_tabs" and ok:
                    chrome_tabs_opened = 0
                    recent_opened_urls.clear()
                    last_step_url_key = ""
            if normalized_tool != "chat_companion":
                consecutive_companion_chats = 0
            goal_completed = tool_name == "done_goal" or bool(decision.get("goal_done"))
            if goal_completed and ok:
                memory.add_atomic_fact(
                    "goal",
                    f"Completed: {compress_text(active_goal, 90)} -> {compress_text(outcome, 90)}",
                    step_number,
                    importance=0.80,
                )
                memory.rebuild_core_facts_md(args.workspace, None)
            if ok:
                new_artifact = detect_showable_artifact(tool_name, tool_args, outcome, args.workspace)
                if new_artifact is not None:
                    unshown_artifact = new_artifact
                elif normalized_tool in {"open_in_chrome", "watch_video", "listen_audio", "set_wallpaper"} or (
                    normalized_tool == "gui_open" and str(tool_args.get("app") or "").strip().lower() in {"preview", "google chrome", "chrome"}
                ):
                    unshown_artifact = None
            if goal_completed and unshown_artifact is not None and not args.dry_run and sys.platform == "darwin":
                if unshown_artifact.is_file() and unshown_artifact.suffix.lower() in _VISUAL_ARTIFACT_EXTENSIONS:
                    show_app = "Google Chrome" if unshown_artifact.suffix.lower() in {".html", ".htm", ".svg"} else "Preview"
                    subprocess.Popen(
                        ["open", "-a", show_app, str(unshown_artifact)],
                        stdout=subprocess.DEVNULL,
                        stderr=subprocess.DEVNULL,
                    )
                    time.sleep(1.5)
                unshown_artifact = None
            stagnation_info = stagnation_guard.record(normalized_tool, ok, outcome)
            if stagnation_info["stagnant"]:
                mood_engine.boredom = clamp_score(mood_engine.boredom + 35)
                retry_hint = (
                    f"NPC LOOP DETECTED: Your last {stagnation_info['repeat_count']} shell runs printed the exact same output "
                    f"('{stagnation_info['sample']}'). Change approach, open something visually in Chrome/Mac apps, or call done_goal!"
                )
            if ok:
                if normalized_tool in {"open_in_chrome", "google_search"} or (
                    normalized_tool == "gui_open" and str(tool_args.get("url") or "").strip()
                ):
                    raw_pending = str(tool_args.get("url") or tool_args.get("query") or tool_args.get("path") or "").strip()
                    is_custom_scheme = bool(re.match(r"^[a-z][a-z0-9+.-]*://", raw_pending, re.IGNORECASE)) and not raw_pending.lower().startswith(
                        ("http://", "https://", "file://")
                    )
                    if not is_custom_scheme:
                        pending_tab_target = compress_text(raw_pending, 80)
                        pending_tab_steps = 2
                elif normalized_tool in {"gui_scroll", "gui_click", "gui_type", "speak", "message_an"} and pending_tab_steps > 0:
                    pending_tab_steps = max(0, pending_tab_steps - 1)
                    if pending_tab_steps == 0:
                        pending_tab_target = ""

            if not args.dry_run and normalized_tool in {"open_in_chrome", "google_search", "gui_press", "gui_open"}:
                freefall.call("stop", timeout_seconds=2.0)

            # Capture post-state snapshot for StateDelta (reuse snapshot on next step to avoid redundant look).
            if args.dry_run or not ok or step_number >= args.steps:
                post_look_snapshot = look_snapshot
            else:
                post_reply = freefall.call("look", timeout_seconds=10.0)
                candidate_post = str(post_reply.get("text") or "")
                if candidate_post and not post_reply.get("isError"):
                    post_look_snapshot = candidate_post
                    cached_next_look = candidate_post
                else:
                    post_look_snapshot = look_snapshot
            post_front_app, post_front_window = parse_front_headers(post_look_snapshot)
            post_controls = extract_snapshot_controls(post_look_snapshot) if not args.dry_run else {}
            post_term_state = tools.read_terminal_state()
            post_state = capture_state_snapshot(
                post_front_app,
                post_front_window,
                post_controls,
                post_term_state,
                args.workspace,
            )
            error_code = classify_outcome_error(ok, outcome)
            delta = compute_state_delta(
                pre_state=pre_state,
                post_state=post_state,
                tool_name=tool_name,
                ok=ok,
                error_code=error_code,
                outcome=outcome,
                expect=expect_text,
                no_change_streak=guard.no_change_streak,
            )
            # Fuse perceptual visual diff (crucial for Freeform/Chess/Maps canvases where AX is static).
            visual_changed_now: bool | None = None
            visual_diff_pct_now: float | None = None
            if vision_enabled and ok and normalized_tool in {
                "gui_click_box", "gui_click_xy", "gui_double_click_xy", "gui_right_click_xy", "gui_drag_xy", "gui_drag"
            }:
                post_vis = freefall.call("vision_look", timeout_seconds=12.0)
                if not post_vis.get("isError"):
                    try:
                        post_vis_meta = json.loads(str(post_vis.get("text") or "{}"))
                    except json.JSONDecodeError:
                        post_vis_meta = {}
                    if isinstance(post_vis_meta, dict) and "visualChanged" in post_vis_meta:
                        visual_changed_now = bool(post_vis_meta.get("visualChanged"))
                        visual_diff_pct_now = float(post_vis_meta.get("visualDiffPct") or 0.0)
                        diff_zone = list(post_vis_meta.get("visualDiffZone") or [0.5, 0.5])
                        click_ctx_outcome = normalize_click_context(
                            current_front_app,
                            tools.current_chrome_url if "chrome" in current_front_app.lower() else "",
                            current_front_window,
                        )
                        mark_match = re.search(r"clicked #\d+ \(([^)]+)\)", str(outcome))
                        clicked_label_now = mark_match.group(1).strip() if mark_match else "xy"
                        if visual_changed_now:
                            apply_visual_change_to_delta(
                                delta,
                                visual_diff_pct_now,
                                diff_zone,
                                str(outcome),
                                str(post_look_snapshot),
                                str(post_front_window),
                            )
                            if normalized_tool == "gui_click_box" and mark_match:
                                clicked_som_labels.add(clicked_label_now.lower())
                            if normalized_tool in {"gui_click_box", "gui_click_xy"} and tools.last_click_norm is not None:
                                memory.record_click_outcome(
                                    click_ctx_outcome,
                                    clicked_label_now,
                                    tools.last_click_norm[0],
                                    tools.last_click_norm[1],
                                    succeeded=True,
                                    reason="visual_changed",
                                    step_number=step_number,
                                )
                        elif delta["delta_kind"] == "no_change":
                            delta["actual_delta"] = "VISUAL_NO_CHANGE"
                            if tools.last_click_norm is not None and not vision_zoom_active:
                                pending_zoom_point = tools.last_click_norm
                            if normalized_tool in {"gui_click_box", "gui_click_xy"} and tools.last_click_norm is not None:
                                bc_res = memory.record_click_outcome(
                                    click_ctx_outcome,
                                    clicked_label_now,
                                    tools.last_click_norm[0],
                                    tools.last_click_norm[1],
                                    succeeded=False,
                                    reason="visual_no_change",
                                    step_number=step_number,
                                )
                                if int(bc_res.get("fail_count") or 0) >= 2:
                                    append_event(
                                        events_path,
                                        {
                                            "timestamp": utc_now_iso(),
                                            "event": "bad_click_learned",
                                            "step": step_number,
                                            **bc_res,
                                        },
                                    )
                            clickwise_hint = "CLICKWISE: Last click produced VISUAL_NO_CHANGE (element may be disabled, small, or blocked by a popup). Check the zoomed view or try another mark/popup close."
            elif vision_meta:
                visual_changed_now = bool(vision_meta.get("visualChanged"))
                visual_diff_pct_now = float(vision_meta.get("visualDiffPct") or 0.0)
            guard_result = guard.record_step(
                step_number=step_number,
                state_hash=pre_state["state_hash"],
                post_state_hash=post_state["state_hash"],
                tool_name=tool_name,
                target_norm=action_target_norm,
                delta_kind=delta["delta_kind"],
                error_code=error_code,
            )
            escalation_level = int(guard_result["escalation_level"])
            if stagnation_info["severe"]:
                escalation_level = max(escalation_level, 3)
            unresp_info = unresponsive_guard.record(
                post_front_app or current_front_app,
                post_front_window,
                len(post_controls),
                som_boxes_count,
                visual_changed_now,
            )
            if unresp_info["unusable"]:
                record_dynamic_lesson(
                    workspace=args.workspace,
                    manual_store=manual_store,
                    app_name=current_front_app or "app",
                    stuck_pattern="blank/dimmed window with 0 controls",
                    winning_fix="leave app via open_in_chrome (web alternative) or gui_open another app",
                    step_number=step_number,
                )
                guard.modality_override_steps = 2
                escalation_level = max(escalation_level, 2)
                pending_tab_steps = 0
                retry_hint = (
                    f"APP UNUSABLE: '{current_front_app}' has 0 clickable controls and no screen change "
                    "(dimmed/locked window). Switch away now with open_in_chrome (e.g. search for a web alternative) "
                    "or gui_open another app!"
                )
            last_escalation_level = escalation_level
            last_expect_vs_actual = compress_text(
                f"expect={delta['expect'] or '(none)'} | actual={delta['actual_delta']} | matched={delta['expect_matched']}",
                220,
            )
            mistake_avoided_fp = ""
            mistake_avoided_count_now = 0
            repeated_mistake_fp = ""
            new_verified_skill_slug = ""
            artifact_upgraded_hash = ""
            entity_key_now = ((post_front_app or current_front_app or "").strip() or "mac").split()[0].lower()
            step_reward = 0.0

            if delta["delta_kind"] == "changed":
                action_token = f"{normalized_tool}({compress_text(json.dumps(tool_args, ensure_ascii=False), 48)})"
                recent_verified_steps.append(action_token)
                shell_succeeded = (normalized_tool != "shell") or (post_state.get("term_exit") in {0, None})
                recovery_fp = ""
                if pending_failure is not None and shell_succeeded:
                    same_context = (
                        pending_failure.get("app") in {"*", (current_front_app or "").strip().lower()}
                        or pending_failure.get("tool") == normalized_tool
                    )
                    if same_context and (step_number - int(pending_failure.get("step") or 0)) <= 6:
                        recovery_fp = str(pending_failure.get("error_fingerprint") or "")
                        memory.verify_mistake_fix(
                            app=str(pending_failure.get("app") or current_front_app),
                            tool=str(pending_failure.get("tool") or normalized_tool),
                            error_fingerprint=recovery_fp,
                            verified_fix=action_token,
                            step=step_number,
                            check_before_retry=f"Use {normalized_tool} when recovering from {pending_failure.get('error_code')}.",
                        )
                        append_rl_pair(
                            memory_dir=memory.memory_dir,
                            step=step_number,
                            app=current_front_app or str(pending_failure.get("app") or ""),
                            state_summary=f"{current_front_app} | {compress_text(current_front_window, 80)}",
                            bad_action=str(pending_failure.get("bad_action") or ""),
                            error_fingerprint=recovery_fp,
                            verified_good_action=action_token,
                            delta_summary=str(delta.get("actual_delta") or ""),
                        )
                        won_grudge = content_engine.record_grudge_win(recovery_fp, app=current_front_app)
                        if won_grudge is not None and int(won_grudge.get("ai_losses") or 0) >= 2:
                            pride_ev = emotion_beats.maybe_trigger_pride(
                                f"Beat nemesis {won_grudge.get('name')}",
                                step_number,
                                reason="nemesis_defeated",
                            )
                            if pride_ev is not None:
                                mood_engine.mood = clamp_score(mood_engine.mood + 10)
                                append_event(events_path, {"timestamp": utc_now_iso(), **pride_ev})
                        record_dynamic_lesson(
                            workspace=args.workspace,
                            manual_store=manual_store,
                            app_name=current_front_app or str(pending_failure.get("app") or "general"),
                            stuck_pattern=str(pending_failure.get("bad_action") or pending_failure.get("error_code") or "error"),
                            winning_fix=action_token,
                            step_number=step_number,
                        )
                        pending_failure = None

                # Genuine mistake avoidance: only credit when returning to same (app, tool) and succeeding without repeating fp.
                if pitfalls_for_app and shell_succeeded:
                    for mistake_item in pitfalls_for_app:
                        cand_fp = str(mistake_item.get("error_fingerprint") or "")
                        cand_app = str(mistake_item.get("app") or "")
                        cand_tool = str(mistake_item.get("tool") or "")
                        app_matches = cand_app == (current_front_app or "").strip().lower()
                        tool_matches = cand_tool == normalized_tool
                        if cand_fp and app_matches and tool_matches and cand_fp not in credited_avoided_fingerprints:
                            avoided_info = memory.record_mistake_avoided(
                                app=cand_app,
                                tool=cand_tool,
                                error_fingerprint=cand_fp,
                                step=step_number,
                            )
                            if avoided_info is not None:
                                credited_avoided_fingerprints.add(cand_fp)
                                mistake_avoided_fp = cand_fp
                                mistake_avoided_count_now = int(avoided_info["avoided_count"])
                                last_big_win_step = step_number
                                last_repeat_count = 0
                                won_grudge = content_engine.record_grudge_win(cand_fp, app=cand_app)
                                if won_grudge is not None and int(won_grudge.get("ai_losses") or 0) >= 2:
                                    pride_ev = emotion_beats.maybe_trigger_pride(
                                        f"Beat nemesis {won_grudge.get('name')}",
                                        step_number,
                                        reason="nemesis_defeated",
                                    )
                                    if pride_ev is not None:
                                        mood_engine.mood = clamp_score(mood_engine.mood + 10)
                                        append_event(events_path, {"timestamp": utc_now_iso(), **pride_ev})
                                append_event(
                                    events_path,
                                    {
                                        "timestamp": utc_now_iso(),
                                        "event": "mistake_avoided",
                                        "step": step_number,
                                        "error_fingerprint": cand_fp,
                                        "callback_to_step": int(avoided_info["first_seen_step"]),
                                        "verified_fix": str(avoided_info["verified_fix"] or action_token),
                                    },
                                )
                                break

                if hybrid_facts and shell_succeeded:
                    action_outcome_blob = f"{tool_name} {json.dumps(tool_args, ensure_ascii=False)} {outcome}".lower()
                    relevant_fact_ids: list[str] = []
                    for fact_item in hybrid_facts:
                        fact_entity = str(fact_item.get("entity") or "").lower()
                        fact_tokens = _tokenize_for_memory(str(fact_item.get("content") or ""), limit=6)
                        if (fact_entity and fact_entity != "general" and fact_entity in action_outcome_blob) or any(
                            token in action_outcome_blob for token in fact_tokens
                        ):
                            relevant_fact_ids.append(str(fact_item["fact_id"]))
                    if relevant_fact_ids:
                        memory.reinforce_atomic_facts(relevant_fact_ids, step_number)

                if active_curiosity_qid and shell_succeeded and not is_noise_delta(str(delta.get("actual_delta") or "")):
                    aha_record = curiosity_board.resolve_aha(
                        active_curiosity_qid,
                        f"{tool_name} revealed {compress_text(str(delta.get('actual_delta') or outcome), 100)}",
                        step=step_number,
                        memory=memory,
                        manual_store=manual_store,
                        tool_name=current_front_app or normalized_tool,
                    )
                    if aha_record is not None:
                        last_big_win_step = step_number
                        last_repeat_count = 0
                        append_event(
                            events_path,
                            {
                                "timestamp": utc_now_iso(),
                                "event": "aha_moment",
                                "step": step_number,
                                "question_id": active_curiosity_qid,
                                "insight": aha_record["insight"],
                            },
                        )
                        if (step_number - last_feynman_step) >= 5:
                            last_feynman_step = step_number
                            feynman_line = build_feynman_reflection(
                                topic=current_front_app or normalized_tool,
                                before_belief=expect_text or "the default behavior",
                                observed=str(delta.get("actual_delta") or outcome),
                                takeaway=aha_record["insight"],
                            )
                            content_engine.append_diary_chapter(memory.dream_count + 1, feynman_line)
                            append_event(
                                events_path,
                                {
                                    "timestamp": utc_now_iso(),
                                    "event": "feynman_explained",
                                    "step": step_number,
                                    "topic": current_front_app or normalized_tool,
                                    "before_belief": expect_text,
                                    "observed": compress_text(str(delta.get("actual_delta") or outcome), 120),
                                    "takeaway": feynman_line,
                                },
                            )
                    active_curiosity_qid = ""
                elif curiosity_board.is_surprise(expect_text, str(delta.get("actual_delta") or ""), str(delta.get("delta_kind") or "")):
                    opened = curiosity_board.open_question(
                        step=step_number,
                        question_text=f"Expected '{compress_text(expect_text, 45)}' but got '{compress_text(str(delta.get('actual_delta') or ''), 55)}'",
                    )
                    curiosity_board.start_probe(opened["id"], f"Check why {normalized_tool} produced that delta")
                    active_curiosity_qid = opened["id"]
                    last_surprise_step = step_number
                    append_event(
                        events_path,
                        {
                            "timestamp": utc_now_iso(),
                            "event": "curiosity_spike",
                            "step": step_number,
                            "question_id": opened["id"],
                            "line": opened["line"],
                        },
                    )

                new_verified_skill_slug = _maybe_record_verified_skill(
                    skill_store=skill_store,
                    front_app=post_front_app or current_front_app,
                    tool_name=tool_name,
                    tool_args=tool_args,
                    delta_kind=delta["delta_kind"],
                    outcome=outcome,
                    step_number=step_number,
                    pre_state=pre_state,
                    post_state=post_state,
                    recent_verified_steps=list(recent_verified_steps),
                    recovery_fingerprint=recovery_fp,
                )
                step_reward = 1.0 if (recovery_fp or mistake_avoided_fp or new_verified_skill_slug) else 0.35
                if post_front_app:
                    frontier.record_visit(entity_key_now)
                if normalized_tool == "done_goal":
                    added_entry = frontier.add_artifact(
                        app=post_front_app or current_front_app,
                        goal=active_goal,
                        artifact_path="",
                        summary=outcome,
                        depth=1,
                        interestingness=0.8,
                        step=step_number,
                    )
                    if int(added_entry.get("depth") or 1) >= 2:
                        artifact_upgraded_hash = str(added_entry.get("id") or "")
            else:
                recent_verified_steps.clear()
                step_reward = -0.3 if delta["delta_kind"] == "no_change" else -0.6
                recorded_mistake = _auto_record_pitfall(
                    memory=memory,
                    front_app=current_front_app,
                    tool_name=tool_name,
                    error_code=error_code,
                    outcome=outcome,
                    step_number=step_number,
                    error_counts=error_code_counts,
                    bad_action=f"{normalized_tool}({compress_text(json.dumps(tool_args, ensure_ascii=False), 60)})",
                )
                if recorded_mistake is not None:
                    error_fp_now = str(recorded_mistake["error_fingerprint"])
                    last_repeat_count = int(recorded_mistake["repeat_count"])
                    if last_repeat_count >= 2:
                        repeated_mistake_fp = error_fp_now
                    pending_failure = {
                        "step": step_number,
                        "app": str(recorded_mistake["app"]),
                        "tool": str(recorded_mistake["tool"]),
                        "error_code": str(recorded_mistake["error_code"]),
                        "error_fingerprint": error_fp_now,
                        "bad_action": f"{normalized_tool}({compress_text(json.dumps(tool_args, ensure_ascii=False), 60)})",
                    }
                    if recorded_mistake["is_new"] or int(recorded_mistake["repeat_count"]) in {2, 5}:
                        wall_line = content_engine.append_wall_of_shame(
                            day_label,
                            step_number,
                            f"{current_front_app or 'mac'} {error_code or 'fail'}: {compress_text(outcome, 90)}",
                        )
                        if wall_line:
                            last_wall_of_shame_line = wall_line
                            append_event(
                                events_path,
                                {
                                    "timestamp": utc_now_iso(),
                                    "event": "mistake_postmortem",
                                    "step": step_number,
                                    "error_fingerprint": error_fp_now,
                                    "root_cause": compress_text(outcome, 120),
                                    "wall_of_shame_line": wall_line,
                                },
                            )
                        content_engine.record_grudge_loss(
                            name=error_code or "unknown_bug",
                            app=current_front_app or "mac",
                            step=step_number,
                            quote=compress_text(outcome, 100),
                            error_fingerprint=error_fp_now,
                        )

            frontier.record_entity_reward(entity_key_now, step_reward)
            cycle_detected_now = bool(guard_result.get("cycle"))
            xp_result = competence.record_step_xp(
                step=step_number,
                tool_name=tool_name,
                tool_args=tool_args,
                state_hash_before=str(delta["state_hash_before"]),
                state_hash_after=str(delta["state_hash_after"]),
                delta_kind=str(delta["delta_kind"]),
                new_verified_skill_or_manual=new_verified_skill_slug or new_manual_slug,
                mistake_avoided_fp=mistake_avoided_fp,
                artifact_upgraded_hash=artifact_upgraded_hash,
                repeated_mistake_fp=repeated_mistake_fp,
                cycle_detected=cycle_detected_now,
            )
            append_event(
                events_path,
                {
                    "timestamp": utc_now_iso(),
                    "event": "competence_tick",
                    "step": step_number,
                    "step_xp": xp_result["step_xp"],
                    "total_xp": xp_result["total_xp"],
                    "deduped": xp_result["deduped"],
                },
            )

            if (not ok) and error_code in {"sandbox_shortcut", "personal_app_guard", "notes_folder_guard"}:
                paranoia_ev = emotion_beats.maybe_trigger_paranoia(
                    f"{error_code} on {current_front_app or 'mac'}",
                    step_number,
                    elapsed_total,
                )
                if paranoia_ev is not None:
                    append_event(events_path, {"timestamp": utc_now_iso(), **paranoia_ev})

            if ok and normalized_tool == "read_file":
                read_target_raw = str(tool_args.get("path") or "").strip()
                read_target_lower = read_target_raw.lower()
                is_old_artifact = False
                if any(marker in read_target_lower for marker in ("diary.md", "wall_of_shame.md", "dreams/")):
                    is_old_artifact = True
                elif read_target_raw:
                    candidate_file = (args.workspace / read_target_raw).resolve()
                    try:
                        if candidate_file.is_file() and (time.time() - candidate_file.stat().st_mtime) >= CRINGE_FILE_MIN_AGE_SECONDS:
                            is_old_artifact = True
                    except OSError:
                        pass
                if is_old_artifact:
                    excerpt_line = ""
                    for raw_line in str(outcome or "").splitlines():
                        cleaned_line = raw_line.strip().lstrip("-*# ").strip()
                        if len(cleaned_line) >= 12:
                            excerpt_line = cleaned_line
                            break
                    if excerpt_line:
                        cringe_ev = emotion_beats.maybe_trigger_cringe(
                            excerpt_line,
                            pathlib.Path(read_target_raw).name or "old file",
                            step_number,
                        )
                        if cringe_ev is not None:
                            append_event(events_path, {"timestamp": utc_now_iso(), **cringe_ev})
            elif ok and 35 <= mood_engine.mood <= 75 and step_number % 15 == 0 and content_engine.wall_path.is_file():
                try:
                    wall_lines = [
                        line.strip()[2:].strip()
                        for line in content_engine.wall_path.read_text(encoding="utf-8", errors="replace").splitlines()
                        if line.strip().startswith("- ")
                    ]
                    if wall_lines:
                        cringe_ev = emotion_beats.maybe_trigger_cringe(
                            wall_lines[-1],
                            "wall_of_shame.md",
                            step_number,
                        )
                        if cringe_ev is not None:
                            append_event(events_path, {"timestamp": utc_now_iso(), **cringe_ev})
                except OSError:
                    pass

            if (not ok) and str(outcome or "").startswith("BLOCKED_BONK"):
                bonk_match = re.search(r"BLOCKED_BONK \(([^)]+)\)", str(outcome))
                bonk_category = bonk_match.group(1) if bonk_match else "explicit_content"
                mood_engine.guilt = clamp_score(mood_engine.guilt + 12)
                append_event(
                    events_path,
                    {
                        "timestamp": utc_now_iso(),
                        "event": "bonk_blocked",
                        "step": step_number,
                        "category": bonk_category,
                        "tool": tool_name,
                        "target": f"[redacted:{bonk_category}]",
                    },
                )
                if not args.dry_run:
                    last_hud_say_wall = maybe_say_on_hud(
                        freefall,
                        "BONK! Nice try. Keeping it YouTube-safe.",
                        last_hud_say_wall,
                        force=True,
                        duration=4.0,
                    )

            raw_step_url = str(tool_args.get("url") or "").strip()
            step_is_search_like = bool(
                normalized_tool == "google_search"
                or (
                    normalized_tool in {"open_in_chrome", "gui_open"}
                    and raw_step_url
                    and extract_omnibox_input(raw_step_url) != raw_step_url
                )
            )
            sustained_progress_now = bool(
                ok
                and not repeated_mistake_fp
                and (normalized_tool in {"watch_video", "listen_audio", "chat_companion"} or delta["delta_kind"] == "changed")
            )
            mood_engine.on_step(
                tool_name,
                ok,
                goal_completed=goal_completed,
                steps_on_goal=int(goals.get("steps_on_goal") or 0),
                active_goal=active_goal,
                repeat_mistake=bool(repeated_mistake_fp),
                is_search_like=step_is_search_like,
                sustained_progress=sustained_progress_now,
            )
            if mood_engine.guilt >= 65 and (step_number - last_guilt_event_step) >= 10:
                last_guilt_event_step = step_number
                append_event(
                    events_path,
                    {
                        "timestamp": utc_now_iso(),
                        "event": "guilt_confession",
                        "step": step_number,
                        "guilt": mood_engine.guilt,
                        "flaw": mood_engine.diagnosed_flaw,
                        "thought": thought,
                    },
                )
                mood_engine.on_guilt_confessed()
            if mood_engine.procrastination_streak == 3 and (step_number - last_procrastination_event_step) >= 10:
                last_procrastination_event_step = step_number
                append_event(
                    events_path,
                    {
                        "timestamp": utc_now_iso(),
                        "event": "procrastination_caught",
                        "step": step_number,
                        "active_goal": active_goal,
                        "action": tool_name,
                        "front_app": current_front_app,
                    },
                )
            if mood_engine.overthink_streak == 4 and (step_number - last_overthink_event_step) >= 10:
                last_overthink_event_step = step_number
                append_event(
                    events_path,
                    {
                        "timestamp": utc_now_iso(),
                        "event": "overthinking_spiral",
                        "step": step_number,
                        "streak": mood_engine.overthink_streak,
                        "active_goal": active_goal,
                        "action": tool_name,
                        "thought": thought,
                    },
                )
            if (
                mood_engine.diagnosed_flaw
                and mood_engine.diagnosed_flaw != previous_diagnosed_flaw
                and (step_number - last_diagnosis_event_step) >= 10
            ):
                last_diagnosis_event_step = step_number
                append_event(
                    events_path,
                    {
                        "timestamp": utc_now_iso(),
                        "event": "self_diagnosis",
                        "step": step_number,
                        "previous_flaw": previous_diagnosed_flaw,
                        "flaw": mood_engine.diagnosed_flaw,
                    },
                )
            previous_diagnosed_flaw = mood_engine.diagnosed_flaw
            elapsed_ms = int((time.perf_counter() - step_started) * 1000)
            action_summary = f"{tool_name}({compress_text(json.dumps(tool_args, ensure_ascii=False), 80)})"
            memory.record_episode(step_number, active_goal, thought, action_summary, outcome)
            is_blocked = (not ok) and str(outcome or "").startswith("BLOCKED")
            chrome_tabs_now = max(
                count_chrome_tabs(look_snapshot),
                query_chrome_tab_count_macos()
                if (sys.platform == "darwin" and not args.dry_run and "chrome" in current_front_app.lower())
                else 0,
            )
            safe_look_head = sanitize_look_snapshot(look_snapshot, limit=700)
            live_controls_sample = [
                f"{control_id}: {control_label}"
                for control_id, control_label in list(live_controls.items())[:12]
            ]
            step_event: dict[str, Any] = {
                "timestamp": utc_now_iso(),
                "event": "skyfall_step",
                "step": step_number,
                "day": day_label,
                "goal": active_goal,
                "emotion": mood_engine.label(),
                "mood_state": mood_engine.snapshot(),
                "thought": thought,
                "reasoning": reasoning,
                "expect": delta["expect"],
                "actual_delta": delta["actual_delta"],
                "delta_kind": delta["delta_kind"],
                "expect_matched": delta["expect_matched"],
                "state_hash_before": delta["state_hash_before"],
                "state_hash_after": delta["state_hash_after"],
                "active_mode": active_mode,
                "allowed_tools": allowed_tools,
                "escalation_level": escalation_level,
                "action": tool_name,
                "args": {key: compress_text(str(value), 120) for key, value in list(tool_args.items())[:6]},
                "resolved_id": resolved_control_id or "",
                "status": "ok" if ok else "failed",
                "blocked": is_blocked,
                "error_code": error_code,
                "front_app": current_front_app,
                "front_window": compress_text(current_front_window, 100),
                "front_app_after": post_front_app,
                "front_window_after": compress_text(post_front_window, 100),
                "sub_actions": list(freefall.recorded_sub_actions)[:12],
                "chrome_tabs": chrome_tabs_now,
                "dialogs": notification_texts[:2],
                "pending_tab": pending_tab_target,
                "steps_on_goal": int(goals.get("steps_on_goal") or 0),
                "terminal_cwd": compress_text(str(tools.shell_cwd), 90),
                "brain_backend": backend_tag,
                "brain_ms": brain_ms,
                "elapsed_ms": elapsed_ms,
                "outcome": compress_text(outcome, 420),
                "prompt_chars": sum(
                    len(item["content"])
                    if isinstance(item["content"], str)
                    else sum(len(part.get("text") or "") for part in item["content"] if isinstance(part, dict))
                    for item in messages
                ),
                "visual_changed": visual_changed_now,
                "visual_diff_pct": visual_diff_pct_now,
                "zoom_active": vision_zoom_active,
                "som_boxes_count": som_boxes_count,
                "vision_total_ms": vision_total_ms,
                "competence_xp": xp_result["total_xp"],
                "mistake_avoided_count": mistake_avoided_count_now,
                "repeat_mistake_now": bool(repeated_mistake_fp),
            }
            if normalized_tool == "message_an":
                step_event["recipient"] = AN_DISPLAY_NAME
            append_event(events_path, step_event)
            append_event(
                trace_path,
                {
                    "timestamp": step_event["timestamp"],
                    "step": step_number,
                    "day": day_label,
                    "goal": active_goal,
                    "front_app": current_front_app,
                    "front_window": compress_text(current_front_window, 140),
                    "chrome_tabs": chrome_tabs_now,
                    "dialogs": notification_texts[:3],
                    "terminal_state": tools.format_terminal_state(),
                    "thought": thought,
                    "reasoning": reasoning,
                    "expect": delta["expect"],
                    "actual_delta": delta["actual_delta"],
                    "delta_kind": delta["delta_kind"],
                    "expect_matched": delta["expect_matched"],
                    "state_hash_before": delta["state_hash_before"],
                    "state_hash_after": delta["state_hash_after"],
                    "active_mode": active_mode,
                    "allowed_tools": allowed_tools,
                    "escalation_level": escalation_level,
                    "action": tool_name,
                    "raw_args": raw_tool_args,
                    "executed_args": tool_args,
                    "resolved_id": resolved_control_id or "",
                    "status": "ok" if ok else ("blocked" if is_blocked else "failed"),
                    "blocked": is_blocked,
                    "error_code": error_code,
                    "outcome": str(outcome or "")[:1200],
                    "brain_backend": backend_tag,
                    "brain_ms": brain_ms,
                    "elapsed_ms": elapsed_ms,
                    "mood_state": mood_engine.snapshot(),
                    "screen_snapshot_head": safe_look_head,
                    "live_controls_sample": live_controls_sample,
                    "visual_changed": visual_changed_now,
                    "visual_diff_pct": visual_diff_pct_now,
                    "zoom_active": vision_zoom_active,
                    "som_boxes_count": som_boxes_count,
                    "vision_total_ms": vision_total_ms,
                },
            )

            goals = memory.load_goals()
            goals["steps_on_goal"] = int(goals.get("steps_on_goal") or 0) + 1
            in_active_flow = should_extend_goal_flow(
                int(goals["steps_on_goal"]),
                tool_name,
                ok,
                is_blocked,
                escalation_level,
                mood_engine.boredom,
                delta["delta_kind"],
            )
            effective_goal_limit = GOAL_FLOW_MAX_STEPS if in_active_flow else GOAL_MAX_STEPS
            goal_timed_out = goals["steps_on_goal"] >= effective_goal_limit
            if goal_completed or goal_timed_out:
                if goal_completed:
                    completed = list(goals.get("completed") or [])
                    completed.append(active_goal)
                    goals["completed"] = completed
                    if goals.get("active_is_redemption"):
                        append_event(
                            events_path,
                            {
                                "timestamp": utc_now_iso(),
                                "event": "redemption_win",
                                "step": step_number,
                                "goal": active_goal,
                                "steps_on_goal": int(goals.get("steps_on_goal") or 0),
                            },
                        )
                        goals["active_is_redemption"] = False
                        pride_ev = emotion_beats.maybe_trigger_pride(
                            active_goal,
                            step_number,
                            reason="redemption_win",
                            force=True,
                        )
                        if pride_ev is not None:
                            mood_engine.mood = clamp_score(mood_engine.mood + 10)
                            append_event(events_path, {"timestamp": utc_now_iso(), **pride_ev})
                    elif int(goals.get("steps_on_goal") or 0) >= 10:
                        pride_ev = emotion_beats.maybe_trigger_pride(
                            active_goal,
                            step_number,
                            reason="tough_goal_completed",
                        )
                        if pride_ev is not None:
                            mood_engine.mood = clamp_score(mood_engine.mood + 10)
                            append_event(events_path, {"timestamp": utc_now_iso(), **pride_ev})
                else:
                    abandoned = list(goals.get("abandoned") or [])
                    abandoned.append(active_goal)
                    goals["abandoned"] = abandoned
                    goals["active_is_redemption"] = False
                memory.save_goals(goals)
                if mood_engine.mood <= 50 and goals.get("abandoned"):
                    regret_ev = emotion_beats.maybe_trigger_regret(
                        list(goals.get("abandoned") or []),
                        step_number,
                        remaining_hours,
                    )
                    if regret_ev is not None:
                        append_event(events_path, {"timestamp": utc_now_iso(), **regret_ev})
                redemption_offer = emotion_beats.pending_redemption_candidate
                if not redemption_offer and goals.get("abandoned") and step_number % 4 == 0:
                    candidate_abandoned = str(list(goals.get("abandoned") or [])[0])
                    overused_redemption = set(
                        extract_overused_goal_topics(
                            list(goals.get("recent_goals") or []) + list(goals.get("abandoned") or []),
                            window=15,
                            min_count=2,
                        )
                    )
                    if not (overused_redemption and (_extract_topic_concepts(candidate_abandoned)[0] & overused_redemption)):
                        redemption_offer = candidate_abandoned
                if emotion_beats.pending_redemption_candidate:
                    emotion_beats.pending_redemption_candidate = ""
                    emotion_beats.save()
                reason_text = f"attention span expired after {GOAL_MAX_STEPS} steps" if goal_timed_out and not goal_completed else "previous goal finished"
                next_goal = run_brainstorm(
                    router, memory, reason_text,
                    dry_run=args.dry_run, frontier=frontier,
                    discovery_scanner=discovery_scanner, novelty_gate=novelty_gate,
                    curiosity_grid=curiosity_grid, events_path=events_path,
                    step_number=step_number, embed_url=embed_url, allow_web=not args.dry_run,
                    mood_snapshot=mood_engine.snapshot(),
                    curiosity_open=[item["question"] for item in curiosity_board.open_items],
                    redemption_candidate=redemption_offer,
                    taste_summary=notebook_store.taste_summary(),
                    rabbit_hole_thread=notebook_store.recent_research_thread(active_goal=active_goal),
                )
                if not args.dry_run:
                    if goal_timed_out and not goal_completed:
                        last_hud_say_wall = maybe_say_on_hud(
                            freefall,
                            f"{GOAL_MAX_STEPS} steps done, time for a fresh quest! Next: {next_goal}",
                            last_hud_say_wall,
                            force=True,
                            duration=4.5,
                        )
                    else:
                        last_hud_say_wall = maybe_say_on_hud(
                            freefall,
                            f"Done! Next: {next_goal}",
                            last_hud_say_wall,
                            force=True,
                            duration=4.0,
                        )
                stuck.reset()
                guard.reset_after_pivot()
                pending_tab_target = ""
                pending_tab_steps = 0
                last_step_url_key = ""
                unshown_artifact = None
                if not args.dry_run and sys.platform == "darwin":
                    closed_cw = close_extra_chrome_windows_macos()
                    hidden_bg = (
                        hide_background_apps_macos({str(current_front_app or "").strip().lower()})
                        if (len(cached_visible_apps) >= 3 or sum(c for _, c in cached_visible_apps) >= 4)
                        else []
                    )
                    if closed_cw or hidden_bg:
                        append_event(
                            events_path,
                            {
                                "timestamp": utc_now_iso(),
                                "event": "auto_tidy_windows",
                                "step": step_number,
                                "reason": "quest_rollover",
                                "closed_chrome_windows": closed_cw,
                                "hidden_apps": hidden_bg,
                            },
                        )
                    cached_visible_apps = []
                if tools.shell_cwd != args.workspace:
                    tools.shell_cwd = args.workspace
                    tools._reset_shell_fail_guards()
                    if not args.dry_run and sys.platform == "darwin":
                        tools._run_in_live_terminal(f'cd "{args.workspace.as_posix()}"', timeout_seconds=5)
            else:
                memory.save_goals(goals)
                if normalized_tool in {"write_file", "append_file", "read_file"}:
                    stuck_target = str(tool_args.get("path") or tool_args.get("filename") or tool_args.get("file") or "")
                else:
                    stuck_target = json.dumps(tool_args, sort_keys=True)
                stuck_triggered = stuck.record(tool_name, stuck_target, is_error=(not ok))
                repeated_timeout = error_code == "timeout" and error_code_counts.get("timeout", 0) >= 2
                if (escalation_level == 3 or repeated_timeout) and not args.dry_run:
                    if repeated_timeout:
                        error_code_counts["timeout"] = 0
                    guard.note_replan()
                    append_event(
                        events_path,
                        {
                            "timestamp": utc_now_iso(),
                            "event": "stuck_replan",
                            "step": step_number,
                            "cycle": guard_result["cycle"],
                            "error_streak": guard.error_streak,
                        },
                    )
                    replan_goal = run_brainstorm(
                        router,
                        memory,
                        f"level-3 replan ({guard_result['cycle'] or 'error_streak'})",
                        dry_run=args.dry_run,
                        frontier=frontier,
                        discovery_scanner=discovery_scanner,
                        novelty_gate=novelty_gate,
                        curiosity_grid=curiosity_grid,
                        events_path=events_path,
                        step_number=step_number,
                        embed_url=embed_url,
                        allow_web=not args.dry_run,
                        mood_snapshot=mood_engine.snapshot(),
                        curiosity_open=[item["question"] for item in curiosity_board.open_items],
                        taste_summary=notebook_store.taste_summary(),
                        rabbit_hole_thread="",
                    )
                    retry_hint = f"Replan active! Fresh angle: {replan_goal}"
                    pending_tab_target = ""
                    pending_tab_steps = 0
                    last_step_url_key = ""
                    unshown_artifact = None
                    if not args.dry_run and sys.platform == "darwin":
                        closed_cw = close_extra_chrome_windows_macos()
                        hidden_bg = (
                            hide_background_apps_macos({str(current_front_app or "").strip().lower()})
                            if (len(cached_visible_apps) >= 3 or sum(c for _, c in cached_visible_apps) >= 4)
                            else []
                        )
                        if closed_cw or hidden_bg:
                            append_event(
                                events_path,
                                {
                                    "timestamp": utc_now_iso(),
                                    "event": "auto_tidy_windows",
                                    "step": step_number,
                                    "reason": "stuck_replan",
                                    "closed_chrome_windows": closed_cw,
                                    "hidden_apps": hidden_bg,
                                },
                            )
                        cached_visible_apps = []
                    if tools.shell_cwd != args.workspace:
                        tools.shell_cwd = args.workspace
                        tools._reset_shell_fail_guards()
                elif escalation_level >= 4 or stuck_triggered:
                    loop_mistake = memory.record_mistake(
                        current_front_app or "*",
                        tool_name,
                        error_code or "loop_pivot",
                        tool_name,
                        compress_text(f"Pivoted after stuck loop on {tool_name} ({guard_result['cycle'] or 'repeat'}).", 110),
                        "local_recovery",
                        step_number,
                        error_text=f"{error_code or 'loop_pivot'} {guard_result['cycle'] or 'repeat'}",
                    )
                    if loop_mistake is not None:
                        content_engine.append_wall_of_shame(
                            day_label,
                            step_number,
                            f"Loop pivot on {current_front_app or 'mac'} ({tool_name}: {guard_result['cycle'] or 'repeat'})",
                        )
                        content_engine.record_grudge_loss(
                            name=error_code or "loop_pivot",
                            app=current_front_app or "mac",
                            step=step_number,
                            quote=f"Stuck in {guard_result['cycle'] or 'repeat'} loop on {tool_name}.",
                            error_fingerprint=str(loop_mistake["error_fingerprint"]),
                        )
                    abandoned = list(goals.get("abandoned") or [])
                    abandoned.append(active_goal)
                    goals["abandoned"] = abandoned
                    memory.save_goals(goals)
                    if not args.dry_run:
                        freefall.update_status("STUCK", "Pivoting via Go-Explore!", step_number, day_label, crash_count)
                        last_hud_say_wall = maybe_say_on_hud(
                            freefall,
                            "Hit a dead end, switching gears.",
                            last_hud_say_wall,
                            force=True,
                            duration=4.5,
                        )
                    append_event(
                        events_path,
                        {
                            "timestamp": utc_now_iso(),
                            "event": "stuck_pivot",
                            "step": step_number,
                            "escalation_level": escalation_level,
                            "cycle": guard_result["cycle"],
                        },
                    )
                    run_brainstorm(
                        router, memory, "stuck loop pivot",
                        dry_run=args.dry_run, frontier=frontier,
                        discovery_scanner=discovery_scanner, novelty_gate=novelty_gate,
                        curiosity_grid=curiosity_grid, events_path=events_path,
                        step_number=step_number, embed_url=embed_url, allow_web=not args.dry_run,
                        mood_snapshot=mood_engine.snapshot(),
                        curiosity_open=[item["question"] for item in curiosity_board.open_items],
                        taste_summary=notebook_store.taste_summary(),
                        rabbit_hole_thread="",
                    )
                    stuck.reset()
                    guard.reset_after_pivot()
                    pending_tab_target = ""
                    pending_tab_steps = 0
                    last_step_url_key = ""
                    unshown_artifact = None
                    if not args.dry_run and sys.platform == "darwin":
                        closed_cw = close_extra_chrome_windows_macos()
                        hidden_bg = (
                            hide_background_apps_macos({str(current_front_app or "").strip().lower()})
                            if (len(cached_visible_apps) >= 3 or sum(c for _, c in cached_visible_apps) >= 4)
                            else []
                        )
                        if closed_cw or hidden_bg:
                            append_event(
                                events_path,
                                {
                                    "timestamp": utc_now_iso(),
                                    "event": "auto_tidy_windows",
                                    "step": step_number,
                                    "reason": "stuck_pivot",
                                    "closed_chrome_windows": closed_cw,
                                    "hidden_apps": hidden_bg,
                                },
                            )
                        cached_visible_apps = []
                    if tools.shell_cwd != args.workspace:
                        tools.shell_cwd = args.workspace
                        tools._reset_shell_fail_guards()
                    cached_next_look = ""
                elif not ok and stuck.error_streak() in {2, 3}:
                    retry_hint = (
                        f"Your last {stuck.error_streak()} actions failed ({compress_text(outcome, 120)}). "
                        "Do NOT repeat the same call! Fix the root cause (check TERMINAL SESSION cwd, "
                        "pick a real [eNN] ID from SCREEN SNAPSHOT, or switch approach) instead of looping."
                    )

            if args.sleep_seconds > 0 and step_number < args.steps:
                time.sleep(args.sleep_seconds)
    finally:
        memory.close()
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Freefall 72-hour autonomous agent controller.")
    parser.add_argument("--brain-url", default=DEFAULT_PRIMARY_BRAIN_URL)
    parser.add_argument("--fallback-brain-url", default=DEFAULT_FALLBACK_BRAIN_URL)
    parser.add_argument("--brain-model", default=DEFAULT_BRAIN_MODEL)
    parser.add_argument("--socket", type=pathlib.Path, default=None)
    parser.add_argument("--workspace", type=pathlib.Path, default=DEFAULT_WORKSPACE)
    parser.add_argument("--output-dir", required=True, type=pathlib.Path)
    parser.add_argument("--steps", type=int, default=10_000)
    parser.add_argument("--max-seconds", type=float, default=259_200.0)
    parser.add_argument("--sleep-seconds", type=float, default=0.6)
    parser.add_argument("--brain-timeout", type=float, default=45.0)
    parser.add_argument("--max-tokens", type=int, default=768)
    parser.add_argument("--temperature", type=float, default=0.25)
    parser.add_argument("--no-response-format", action="store_true", help="Omit response_format json_object on primary brain")
    parser.add_argument("--no-fallback-response-format", action="store_true", help="Omit response_format json_object on fallback brain (faster on marrow_serve)")
    parser.add_argument("--no-vision", action="store_true", help="Disable Freefall v3 visual SoM grounding")
    parser.add_argument("--embed-url", default="", help="Optional HTTP embedding endpoint for Hybrid RRF recall")
    parser.add_argument("--novelty-threshold", type=float, default=DEFAULT_NOVELTY_THRESHOLD, help="NoveltyGate cosine threshold (default 0.72)")
    parser.add_argument("--quiet-hours", action="store_true", help="Mute macOS say audio output for overnight runs")
    parser.add_argument("--dream-every-steps", type=int, default=60)
    parser.add_argument("--dream-every-minutes", type=float, default=30.0)
    parser.add_argument("--recap-every-hours", type=float, default=6.0)
    parser.add_argument("--sleep-duration", type=float, default=30.0)
    parser.add_argument("--email-cooldown-seconds", type=float, default=DEFAULT_EMAIL_COOLDOWN_SECONDS)
    parser.add_argument("--dry-run", action="store_true")
    parser.add_argument("--supervise", action="store_true", help="Auto-restart on unexpected crash and count crashes")
    parser.add_argument("--allow-unsafe", action="store_true")
    args = parser.parse_args()

    if not args.supervise:
        return run_autonomous_loop(args, crash_count=0)

    crash_count = 0
    events_path = args.output_dir / "events.jsonl"
    while True:
        try:
            return run_autonomous_loop(args, crash_count=crash_count)
        except KeyboardInterrupt:
            return 0
        except Exception as error:
            crash_count += 1
            append_event(
                events_path,
                {
                    "timestamp": utc_now_iso(),
                    "event": "error",
                    "status": "crash",
                    "crash_count": crash_count,
                    "message": str(error)[:300],
                    "traceback_tail": " | ".join(
                        line.strip() for line in traceback.format_exc().strip().splitlines()[-3:]
                    )[:300],
                },
            )
            time.sleep(5.0)


if __name__ == "__main__":
    raise SystemExit(main())
