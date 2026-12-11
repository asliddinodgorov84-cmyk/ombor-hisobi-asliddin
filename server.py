#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Ombor hisobi / Учёт склада: сервер.

Starlette + SQLite. Общая база для всех устройств, вход с настоящими паролями,
права Босса и Администратора проверяются на сервере, push-уведомления Боссу.
Запуск: python server.py   (подробности в README.txt)
"""
from __future__ import annotations

import argparse
import base64
import getpass
import hashlib
import hmac
import json
import os
import queue
import secrets
import sqlite3
import struct
import sys
import threading
import time

try:
    import hashlib
    hashlib.scrypt
except AttributeError:
    # Python < 3.6 or no scrypt - use cryptography
    from cryptography.hazmat.primitives.kdf.scrypt import Scrypt
    _USE_CRYPTO_SCRYPT = True
else:
    _USE_CRYPTO_SCRYPT = False
import traceback
import urllib.error
import urllib.request
import uuid
from contextlib import asynccontextmanager, contextmanager
from datetime import datetime, timedelta, timezone
from pathlib import Path
from urllib.parse import urlparse

from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ec
from cryptography.hazmat.primitives.asymmetric.utils import decode_dss_signature
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.hazmat.primitives.kdf.hkdf import HKDF

# ───────────────────────── настройки ─────────────────────────
BASE = Path(__file__).resolve().parent
DB_PATH = os.environ.get("OMBOR_DB", str(BASE / "data" / "ombor.db"))
STATIC = Path(os.environ.get("OMBOR_STATIC", str(BASE / "static")))
SESSION_DAYS = 30
DUE_DAYS = 14
UNITS = ("kg", "l", "pcs", "bag", "pack")
REASONS = ("damaged", "expired", "own", "other")
NOTE_MAX = 200
VAPID_SUBJECT = os.environ.get("VAPID_SUBJECT", "mailto:admin@example.com")
ALLOW_HTTP_PUSH = os.environ.get("OMBOR_ALLOW_HTTP_PUSH") == "1"  # только для проверок


def _tz():
    name = os.environ.get("SHOP_TZ", "Asia/Dushanbe")
    try:
        from zoneinfo import ZoneInfo
        return ZoneInfo(name)
    except Exception:
        return timezone(timedelta(hours=5))  # Таджикистан: UTC+5 без перехода на летнее время


TZ = _tz()
_clock = [None]  # подмена времени в проверках


def now_ms() -> int:
    return _clock[0] if _clock[0] is not None else int(time.time() * 1000)


def day_of(ms: int) -> str:
    return datetime.fromtimestamp(ms / 1000, TZ).strftime("%Y-%m-%d")


def today() -> str:
    return day_of(now_ms())


def add_days(day: str, n: int) -> str:
    return (datetime.strptime(day, "%Y-%m-%d") + timedelta(days=n)).strftime("%Y-%m-%d")


def day_bounds(day: str):
    d = datetime.strptime(day, "%Y-%m-%d").replace(tzinfo=TZ)
    return int(d.timestamp() * 1000), int((d + timedelta(days=1)).timestamp() * 1000)


def days_between(a: str, b: str) -> int:
    return (datetime.strptime(b, "%Y-%m-%d") - datetime.strptime(a, "%Y-%m-%d")).days


def r2(v): return round(float(v) + 0.0, 2)
def r3(v): return round(float(v) + 0.0, 3)
def uid(): return uuid.uuid4().hex[:12]


def b64u(b: bytes) -> str:
    return base64.urlsafe_b64encode(b).rstrip(b"=").decode()


def unb64u(s: str) -> bytes:
    s = s.strip()
    return base64.urlsafe_b64decode(s + "=" * (-len(s) % 4))


def log(*a):
    print(datetime.now(TZ).strftime("%Y-%m-%d %H:%M:%S"), *a, file=sys.stderr, flush=True)


class ApiError(Exception):
    def __init__(self, code, status=400, **extra):
        super().__init__(code)
        self.code, self.status, self.extra = code, status, extra


# ───────────────────────── база данных ─────────────────────────
SCHEMA = """
CREATE TABLE IF NOT EXISTS users(
  id INTEGER PRIMARY KEY AUTOINCREMENT, username TEXT UNIQUE NOT NULL,
  role TEXT NOT NULL CHECK(role IN ('boss','admin')), pw TEXT NOT NULL, created INTEGER NOT NULL);
CREATE TABLE IF NOT EXISTS sessions(
  token TEXT PRIMARY KEY, user_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE, expires INTEGER NOT NULL);
CREATE TABLE IF NOT EXISTS products(
  id TEXT PRIMARY KEY, name TEXT NOT NULL, grade TEXT NOT NULL DEFAULT '', unit TEXT NOT NULL,
  buy REAL NOT NULL DEFAULT 0, sell REAL NOT NULL DEFAULT 0, min REAL NOT NULL DEFAULT 0, stock REAL NOT NULL DEFAULT 0);
CREATE TABLE IF NOT EXISTS moves(
  id TEXT PRIMARY KEY, pid TEXT NOT NULL, ts INTEGER NOT NULL, type TEXT NOT NULL, qty REAL NOT NULL,
  bal REAL NOT NULL, user TEXT NOT NULL, note TEXT NOT NULL DEFAULT '', reason TEXT NOT NULL DEFAULT '');
CREATE INDEX IF NOT EXISTS moves_pid ON moves(pid, ts);
CREATE TABLE IF NOT EXISTS sales(
  id TEXT PRIMARY KEY, no INTEGER UNIQUE NOT NULL, ts INTEGER NOT NULL, status TEXT NOT NULL, pay TEXT NOT NULL,
  customer TEXT NOT NULL DEFAULT '', phone TEXT NOT NULL DEFAULT '', due TEXT NOT NULL DEFAULT '',
  total REAL NOT NULL, by_user TEXT NOT NULL, by_role TEXT NOT NULL,
  confirmed_by TEXT NOT NULL DEFAULT '', confirmed_ts INTEGER NOT NULL DEFAULT 0, over_notified INTEGER NOT NULL DEFAULT 0);
CREATE TABLE IF NOT EXISTS sale_items(
  id INTEGER PRIMARY KEY AUTOINCREMENT, sale_id TEXT NOT NULL REFERENCES sales(id) ON DELETE CASCADE,
  pid TEXT NOT NULL, name TEXT NOT NULL, grade TEXT NOT NULL DEFAULT '', unit TEXT NOT NULL,
  qty REAL NOT NULL, price REAL NOT NULL, cost REAL NOT NULL DEFAULT 0);
CREATE TABLE IF NOT EXISTS payments(
  id TEXT PRIMARY KEY, sale_id TEXT NOT NULL REFERENCES sales(id) ON DELETE CASCADE, ts INTEGER NOT NULL,
  amount REAL NOT NULL, by_user TEXT NOT NULL, note TEXT NOT NULL DEFAULT '');
CREATE TABLE IF NOT EXISTS notes(
  id TEXT PRIMARY KEY, ts INTEGER NOT NULL, type TEXT NOT NULL, data TEXT NOT NULL, read INTEGER NOT NULL DEFAULT 0);
CREATE TABLE IF NOT EXISTS settings(key TEXT PRIMARY KEY, value TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS push_subs(
  endpoint TEXT PRIMARY KEY, p256dh TEXT NOT NULL, auth TEXT NOT NULL, lang TEXT NOT NULL DEFAULT 'uz',
  user_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE, created INTEGER NOT NULL);
"""

_lock = threading.RLock()
push_queue: "queue.Queue[list]" = queue.Queue()


def connect():
    c = sqlite3.connect(DB_PATH, timeout=15, isolation_level=None)
    c.row_factory = sqlite3.Row
    c.execute("PRAGMA journal_mode=WAL")
    c.execute("PRAGMA foreign_keys=ON")
    c.execute("PRAGMA synchronous=NORMAL")
    return c


def get_setting(c, key, default=None):
    r = c.execute("SELECT value FROM settings WHERE key=?", (key,)).fetchone()
    return r["value"] if r else default


def set_setting(c, key, val):
    c.execute("INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",
              (key, str(val)))


class Ctx:
    def __init__(self, c, dirty):
        self.c, self.dirty, self.notes = c, dirty, []


@contextmanager
def tx(bump=True):
    """Транзакция записи. Номер версии данных (rev) растёт, если что-то изменилось."""
    with _lock:
        c = connect()
        x = Ctx(c, bump)
        try:
            c.execute("BEGIN IMMEDIATE")
            yield x
            if x.dirty:
                set_setting(c, "rev", int(get_setting(c, "rev", "0")) + 1)
            c.execute("COMMIT")
        except BaseException:
            try:
                c.execute("ROLLBACK")
            except Exception:
                pass
            raise
        finally:
            c.close()
    if x.notes:  # push отправляем только после успешной записи
        push_queue.put(list(x.notes))


# ───────────────────────── пароли и сессии ─────────────────────────
def _scrypt_hash(pw: bytes, salt: bytes, dklen: int = 32) -> bytes:
    if _USE_CRYPTO_SCRYPT:
        kdf = Scrypt(salt=salt, length=dklen, n=2 ** 14, r=8, p=1)
        return kdf.derive(pw)
    else:
        return hashlib.scrypt(pw, salt=salt, n=2 ** 14, r=8, p=1, dklen=dklen)


def hash_pw(pw: str) -> str:
    salt = os.urandom(16)
    h = _scrypt_hash(pw.encode(), salt, 32)
    return "scrypt$%s$%s" % (b64u(salt), b64u(h))


def verify_pw(pw: str, stored: str) -> bool:
    try:
        _, s, h = stored.split("$")
        exp = unb64u(h)
        got = _scrypt_hash(pw.encode(), unb64u(s), len(exp))
        return hmac.compare_digest(got, exp)
    except Exception:
        return False


_DUMMY = hash_pw("dummy-password-for-timing")
_fails: dict = {}


def _rate_check(ip, username):
    now = time.time()
    for key, limit in (((ip, username), 8), ((None, username), 30)):
        lst = [t for t in _fails.get(key, []) if now - t < 600]
        _fails[key] = lst
        if len(lst) >= limit:
            raise ApiError("too_many", 429)


def _rate_fail(ip, username):
    for key in ((ip, username), (None, username)):
        _fails.setdefault(key, []).append(time.time())


def sha(t: str) -> str:
    return hashlib.sha256(t.encode()).hexdigest()


def get_user(token):
    if not token:
        return None
    c = connect()
    try:
        r = c.execute("SELECT u.id,u.username,u.role FROM sessions s JOIN users u ON u.id=s.user_id "
                      "WHERE s.token=? AND s.expires>?", (sha(token), now_ms())).fetchone()
        return dict(r) if r else None
    finally:
        c.close()


def do_login(body, ip):
    username = str(body.get("username", "")).strip().lower()[:40]
    pw = str(body.get("password", ""))[:200]
    _rate_check(ip, username)
    c = connect()
    try:
        row = c.execute("SELECT id,username,role,pw FROM users WHERE username=?", (username,)).fetchone()
    finally:
        c.close()
    ok = verify_pw(pw, row["pw"] if row else _DUMMY)
    if not row or not ok:
        _rate_fail(ip, username)
        raise ApiError("wrong_creds", 401)
    _fails.pop((ip, username), None)
    token = secrets.token_urlsafe(32)
    with tx(bump=False) as x:
        x.c.execute("DELETE FROM sessions WHERE expires<?", (now_ms(),))
        x.c.execute("INSERT INTO sessions(token,user_id,expires) VALUES(?,?,?)",
                    (sha(token), row["id"], now_ms() + SESSION_DAYS * 86400 * 1000))
    return {"u": row["username"], "role": row["role"]}, token


# ───────────────────────── проверка данных ─────────────────────────
def num(v, lo=0.0, hi=1e9):
    try:
        n = float(str(v).strip().replace(",", "."))
    except (TypeError, ValueError):
        raise ApiError("bad_number")
    if n != n or n < lo or n > hi:
        raise ApiError("bad_number")
    return n


def txt(v, n):
    return str(v if v is not None else "").strip()[:n]


def status_of(p):
    return "out" if p["stock"] <= 0 else ("low" if p["stock"] <= p["min"] else "ok")


# ───────────────────────── правила склада ─────────────────────────
def notify(x: Ctx, type_, data):
    x.c.execute("INSERT INTO notes(id,ts,type,data,read) VALUES(?,?,?,?,0)",
                (uid(), now_ms(), type_, json.dumps(data, ensure_ascii=False)))
    x.c.execute("DELETE FROM notes WHERE id NOT IN (SELECT id FROM notes ORDER BY ts DESC, rowid DESC LIMIT ?)",
                (NOTE_MAX,))
    x.notes.append((type_, data))
    x.dirty = True


def product_row(x, pid):
    return x.c.execute("SELECT * FROM products WHERE id=?", (pid,)).fetchone()


def check_low(x, pid, before):
    p = product_row(x, pid)
    now = status_of(p)
    if now == "ok" or now == before:
        return
    notify(x, "low", {"name": p["name"], "grade": p["grade"], "qty": p["stock"], "unit": p["unit"],
                      "min": p["min"], "out": now == "out"})


def add_move(x, pid, typ, qty, note, reason, username):
    p = product_row(x, pid)
    before = status_of(p)
    stock = r3(p["stock"] + (-qty if typ in ("out", "sale") else qty))
    x.c.execute("UPDATE products SET stock=? WHERE id=?", (stock, pid))
    x.c.execute("INSERT INTO moves(id,pid,ts,type,qty,bal,user,note,reason) VALUES(?,?,?,?,?,?,?,?,?)",
                (uid(), pid, now_ms(), typ, qty, stock, username, note or "", reason or ""))
    if typ in ("out", "sale"):
        check_low(x, pid, before)


def product_fields(b, boss, creating):
    name = txt(b.get("name"), 120)
    if not name:
        raise ApiError("name_required")
    unit = b.get("unit")
    if unit not in UNITS:
        raise ApiError("bad_request")
    f = {"name": name, "grade": txt(b.get("grade"), 60), "unit": unit, "min": r3(num(b.get("min", 0), 0, 1e9))}
    if boss:
        f["buy"], f["sell"] = r2(num(b.get("buy", 0))), r2(num(b.get("sell", 0)))
    elif creating:
        f["buy"], f["sell"] = 0.0, 0.0
    return f


def create_product(x, u, b):
    f = product_fields(b, u["role"] == "boss", True)
    init = r3(num(b.get("stock", 0), 0, 1e9))
    pid = uid()
    x.c.execute("INSERT INTO products(id,name,grade,unit,buy,sell,min,stock) VALUES(?,?,?,?,?,?,?,0)",
                (pid, f["name"], f["grade"], f["unit"], f["buy"], f["sell"], f["min"]))
    if init > 0:
        add_move(x, pid, "open", init, "", "", u["username"])
    return pid


def update_product(x, u, pid, b):
    p = product_row(x, pid)
    if not p:
        raise ApiError("not_found", 404)
    before = status_of(p)
    f = product_fields(b, u["role"] == "boss", False)
    sets = ", ".join(f"{k}=?" for k in f)
    x.c.execute(f"UPDATE products SET {sets} WHERE id=?", (*f.values(), pid))
    check_low(x, pid, before)


def receive(x, u, pid, b):
    if not product_row(x, pid):
        raise ApiError("not_found", 404)
    qty = r3(num(b.get("qty"), 0, 1e9))
    if qty <= 0:
        raise ApiError("qty_bad")
    add_move(x, pid, "in", qty, txt(b.get("note"), 200), "", u["username"])


def writeoff(x, u, pid, b):
    p = product_row(x, pid)
    if not p:
        raise ApiError("not_found", 404)
    qty = r3(num(b.get("qty"), 0, 1e9))
    if qty <= 0:
        raise ApiError("qty_bad")
    reason = b.get("reason", "other")
    if reason not in REASONS:
        raise ApiError("bad_request")
    if qty > p["stock"]:
        raise ApiError("not_enough", name=p["name"], stock=p["stock"], unit=p["unit"])
    add_move(x, pid, "out", qty, txt(b.get("note"), 200), reason, u["username"])


# ───────────────────────── продажи и долги ─────────────────────────
def _need_stock(x, rows):
    """rows: [(pid, qty)] — проверяем остаток с учётом одинаковых товаров."""
    need = {}
    for pid, qty in rows:
        need[pid] = r3(need.get(pid, 0) + qty)
    for pid, qty in need.items():
        p = product_row(x, pid)
        if not p:
            raise ApiError("product_gone")
        if p["stock"] < qty:
            raise ApiError("not_enough", name=p["name"], stock=p["stock"], unit=p["unit"])


def create_sale(x, u, b):
    raw = b.get("items")
    if not isinstance(raw, list) or not raw or len(raw) > 60:
        raise ApiError("cart_empty")
    pay = b.get("pay")
    if pay not in ("cash", "debt"):
        raise ApiError("bad_request")
    customer, phone, due = "", "", ""
    if pay == "debt":
        customer, phone = txt(b.get("customer"), 80), txt(b.get("phone"), 30)
        if not customer:
            raise ApiError("customer_required")
        due = txt(b.get("due"), 10) or add_days(today(), DUE_DAYS)
        try:
            datetime.strptime(due, "%Y-%m-%d")
        except ValueError:
            raise ApiError("bad_request")
        if due < today():
            raise ApiError("due_past")
    lines = []
    for it in raw:
        if not isinstance(it, dict):
            raise ApiError("bad_request")
        qty = r3(num(it.get("pid") and it.get("qty"), 0, 1e9))
        if qty <= 0:
            raise ApiError("qty_bad")
        p = product_row(x, str(it.get("pid")))
        if not p:
            raise ApiError("product_gone")
        if not p["sell"] > 0:
            raise ApiError("no_price", name=p["name"])
        lines.append((p, qty))
    _need_stock(x, [(p["id"], q) for p, q in lines])
    total = r2(sum(q * p["sell"] for p, q in lines))
    sid = uid()
    no = x.c.execute("SELECT COALESCE(MAX(no),0)+1 FROM sales").fetchone()[0]
    x.c.execute("INSERT INTO sales(id,no,ts,status,pay,customer,phone,due,total,by_user,by_role) "
                "VALUES(?,?,?,?,?,?,?,?,?,?,?)",
                (sid, no, now_ms(), "pending", pay, customer, phone, due, total, u["username"], u["role"]))
    for p, q in lines:
        x.c.execute("INSERT INTO sale_items(sale_id,pid,name,grade,unit,qty,price,cost) VALUES(?,?,?,?,?,?,?,?)",
                    (sid, p["id"], p["name"], p["grade"], p["unit"], q, p["sell"], p["buy"]))
    if u["role"] == "admin":
        confirm_sale(x, u, sid)  # Администратор подтверждает свою продажу сразу
    return sid


def confirm_sale(x, u, sid):
    s = x.c.execute("SELECT * FROM sales WHERE id=?", (sid,)).fetchone()
    if not s:
        raise ApiError("not_found", 404)
    if s["status"] != "pending":
        raise ApiError("not_pending", 409)
    items = x.c.execute("SELECT * FROM sale_items WHERE sale_id=? ORDER BY id", (sid,)).fetchall()
    _need_stock(x, [(i["pid"], i["qty"]) for i in items])
    note = "#%d%s" % (s["no"], (" · " + s["customer"]) if s["customer"] else "")
    for i in items:
        add_move(x, i["pid"], "sale", i["qty"], note, "", u["username"])
    x.c.execute("UPDATE sales SET status='confirmed', confirmed_by=?, confirmed_ts=? WHERE id=?",
                (u["username"], now_ms(), sid))
    notify(x, "sale", {"no": s["no"], "items": [{"name": i["name"], "qty": i["qty"], "unit": i["unit"]} for i in items],
                       "total": s["total"], "pay": s["pay"], "customer": s["customer"], "by": s["by_user"]})
    if s["pay"] == "debt":
        notify(x, "debt_new", {"no": s["no"], "customer": s["customer"], "phone": s["phone"],
                               "amount": s["total"], "due": s["due"]})
    x.dirty = True


def reject_sale(x, u, sid):
    s = x.c.execute("SELECT status FROM sales WHERE id=?", (sid,)).fetchone()
    if not s:
        raise ApiError("not_found", 404)
    if s["status"] != "pending":
        raise ApiError("not_pending", 409)
    x.c.execute("UPDATE sales SET status='rejected', confirmed_by=?, confirmed_ts=? WHERE id=?",
                (u["username"], now_ms(), sid))


def debt_due(s):
    return s["due"] or add_days(day_of(s["confirmed_ts"] or s["ts"]), DUE_DAYS)


def open_debts(c):
    rows = c.execute("SELECT s.*, COALESCE((SELECT SUM(amount) FROM payments p WHERE p.sale_id=s.id),0) AS paid "
                     "FROM sales s WHERE s.pay='debt' AND s.status='confirmed'").fetchall()
    return [(s, r2(s["total"] - s["paid"]), debt_due(s)) for s in rows]


def repay(x, u, sid, b):
    s = x.c.execute("SELECT * FROM sales WHERE id=? AND pay='debt' AND status='confirmed'", (sid,)).fetchone()
    if not s:
        raise ApiError("not_found", 404)
    amount = r2(num(b.get("amount"), 0, 1e9))
    if amount <= 0:
        raise ApiError("qty_bad")
    paid = x.c.execute("SELECT COALESCE(SUM(amount),0) FROM payments WHERE sale_id=?", (sid,)).fetchone()[0]
    if amount > r2(s["total"] - paid) + 0.004:
        raise ApiError("amount_bad")
    x.c.execute("INSERT INTO payments(id,sale_id,ts,amount,by_user,note) VALUES(?,?,?,?,?,?)",
                (uid(), sid, now_ms(), amount, u["username"], txt(b.get("note"), 200)))


# ───────────────────────── по расписанию: просрочка и итог дня ─────────────────────────
def day_stats(c, day):
    s, e = day_bounds(day)
    done = c.execute("SELECT total, pay FROM sales WHERE status='confirmed' AND confirmed_ts>=? AND confirmed_ts<?",
                     (s, e)).fetchall()
    opens = [d for d in open_debts(c) if d[1] > 0]
    t = today()
    return {"day": day, "revenue": r2(sum(r["total"] for r in done)), "count": len(done),
            "cash": r2(sum(r["total"] for r in done if r["pay"] == "cash")),
            "debt": r2(sum(r["total"] for r in done if r["pay"] == "debt")),
            "owed": r2(sum(d[1] for d in opens)), "overdueN": sum(1 for d in opens if d[2] < t),
            "lowN": sum(1 for p in c.execute("SELECT * FROM products") if status_of(p) != "ok")}


def tick():
    """Раз в полминуты: уведомление о просроченных долгах и итог дня в выбранный час."""
    with tx(bump=False) as x:
        t = today()
        for s, rem, due in open_debts(x.c):
            if rem > 0 and due < t and not s["over_notified"]:
                notify(x, "debt_over", {"no": s["no"], "customer": s["customer"], "rem": rem,
                                        "days": days_between(due, t), "due": due})
                x.c.execute("UPDATE sales SET over_notified=1 WHERE id=?", (s["id"],))
        hour = int(get_setting(x.c, "daily_hour", "20"))
        local = datetime.fromtimestamp(now_ms() / 1000, TZ)
        target = t if local.hour >= hour else add_days(t, -1)
        last = get_setting(x.c, "last_daily", "")
        if not last and target != t:
            set_setting(x.c, "last_daily", target)
        elif last < target:
            notify(x, "daily", day_stats(x.c, target))
            set_setting(x.c, "last_daily", target)
            x.dirty = True


def scheduler():
    while True:
        time.sleep(30)
        try:
            tick()
        except Exception:
            log("tick error", traceback.format_exc())


# ───────────────────────── push-уведомления (Web Push, RFC 8030/8291/8292) ─────────────────────────
VAPID = {"priv": None, "pub": ""}

PUSH_L = {
    "uz": {"cur": "somoni", "units": {"kg": "kg", "l": "litr", "pcs": "dona", "bag": "qop", "pack": "paket"},
           "sale": "Sotuv", "low": "Qoldiq kam", "out": "Tovar tugadi", "order": "buyurtma berish kerak",
           "cash": "Naqd", "debt": "Nasiya", "debt_new": "Yangi qarz", "due": "Muddat", "debt_over": "Qarz muddati o'tdi",
           "days": "kun", "daily": "Kun yakuni", "revenue": "Tushum", "pcs": "ta", "cashS": "Naqd", "debtS": "Nasiyaga",
           "owed": "Jami qarz", "overN": "Muddati o'tgan qarzlar", "lowN": "Kam qolgan"},
    "ru": {"cur": "сомони", "units": {"kg": "кг", "l": "л", "pcs": "шт", "bag": "мешок", "pack": "пачка"},
           "sale": "Продажа", "low": "Мало на складе", "out": "Товар закончился", "order": "нужно заказать",
           "cash": "Наличными", "debt": "В долг (насия)", "debt_new": "Новый долг", "due": "Срок",
           "debt_over": "Долг просрочен", "days": "дн.", "daily": "Итог дня", "revenue": "Выручка", "pcs": "шт.",
           "cashS": "Наличные", "debtS": "В долг", "owed": "Общий долг", "overN": "Просроченных долгов",
           "lowN": "Мало на складе"},
}


import re
APOS="'‘’ʻʼ`"
def uz_cyr(s):
    """Ўзбек лотин ёзувини кириллга ўтказади (push-хабарлар учун)."""
    for a in APOS[1:]: s=s.replace(a,"'")
    out=[];i=0;n=len(s)
    V="aeiouAEIOU"
    def up(ch): return ch.isupper()
    def mk(low,up_):  # keep case of the first latin letter; digraph caps if next is also upper
        return low
    while i<n:
        c=s[i];nx=s[i+1] if i+1<n else ''
        two=(c+nx).lower()
        def case(cyr,src):  # src is the latin chunk
            if len(src)==1: return cyr.upper() if src.isupper() else cyr
            if src.isupper(): return cyr.upper()
            if src[0].isupper(): return cyr[0].upper()+cyr[1:]
            return cyr
        if two in("o'","g'") and nx=="'":
            out.append(case({'o':'ў','g':'ғ'}[c.lower()],c));i+=2;continue
        dig={'sh':'ш','ch':'ч','yo':'ё','yu':'ю','ya':'я','ye':'е'}
        if two in dig and not (two in('yo',) and i+2<n and s[i+2]=="'"):
            out.append(case(dig[two],c+nx));i+=2;continue
        if c=="'":
            prev=s[i-1] if i>0 else ''
            out.append('ъ' if prev and prev in V else "'");i+=1;continue
        if c.lower()=='e' and (i==0 or not s[i-1].isalpha()):
            out.append('Э' if c.isupper() else 'э');i+=1;continue
        m={'a':'а','b':'б','d':'д','e':'е','f':'ф','g':'г','h':'ҳ','i':'и','j':'ж','k':'к','l':'л','m':'м','n':'н','o':'о',
           'p':'п','q':'қ','r':'р','s':'с','t':'т','u':'у','v':'в','x':'х','y':'й','z':'з','c':'ц'}
        l=c.lower()
        if l in m:
            r=m[l]; out.append(r.upper() if c.isupper() else r)
        else: out.append(c)
        i+=1
    return ''.join(out)


def _cyr(o):
    if isinstance(o, dict):
        return {k: _cyr(v) for k, v in o.items()}
    return uz_cyr(o)


PUSH_L["uzl"] = PUSH_L["uz"]  # латиница — для тех, кто выбрал UZ
PUSH_L["uz"] = _cyr(PUSH_L["uz"])  # узбекские push-уведомления — кириллицей, как и интерфейс


def fmt(n, d=2):
    s = f"{float(n):.{d}f}"
    if "." in s:
        s = s.rstrip("0").rstrip(".")
    i, _, f = s.partition(".")
    neg = i.startswith("-")
    i = f"{int(i.lstrip('-')):,}".replace(",", " ")
    return ("-" if neg else "") + i + ("," + f if f else "")


def fday(d):
    y, m, x = d.split("-")
    return f"{x}.{m}.{y}"


def push_message(type_, d, lang):
    L = PUSH_L.get(lang) or PUSH_L["uz"]
    cur = L["cur"]
    if type_ == "sale":
        items = ", ".join(f"{i['name']} {fmt(i['qty'], 3)} {L['units'].get(i['unit'], i['unit'])}" for i in d["items"][:3])
        more = f" +{len(d['items']) - 3}" if len(d["items"]) > 3 else ""
        pay = (L["debt"] + (": " + d["customer"] if d["customer"] else "")) if d["pay"] == "debt" else L["cash"]
        return f"{L['sale']} #{d['no']}", f"{items}{more} · {fmt(d['total'])} {cur} · {pay}"
    if type_ == "low":
        g = " · " + d["grade"] if d.get("grade") else ""
        return (L["out"] if d["out"] else L["low"]), \
            f"{d['name']}{g}: {fmt(d['qty'], 3)} {L['units'].get(d['unit'], d['unit'])} — {L['order']}"
    if type_ == "debt_new":
        ph = " · " + d["phone"] if d.get("phone") else ""
        return L["debt_new"], f"{d['customer']}{ph} · {fmt(d['amount'])} {cur} · {L['due']}: {fday(d['due'])}"
    if type_ == "debt_over":
        return L["debt_over"], f"{d['customer']} · {fmt(d['rem'])} {cur} · {d['days']} {L['days']}"
    return f"{L['daily']} · {fday(d['day'])}", "\n".join([
        f"{L['revenue']}: {fmt(d['revenue'])} {cur} ({d['count']} {L['pcs']})",
        f"{L['cashS']}: {fmt(d['cash'])} · {L['debtS']}: {fmt(d['debt'])}",
        f"{L['owed']}: {fmt(d['owed'])} {cur} · {L['overN']}: {d['overdueN']}",
        f"{L['lowN']}: {d['lowN']}"])


def load_vapid(c):
    pem = get_setting(c, "vapid_priv")
    if pem:
        key = serialization.load_pem_private_key(pem.encode(), password=None)
    else:
        key = ec.generate_private_key(ec.SECP256R1())
        set_setting(c, "vapid_priv", key.private_bytes(serialization.Encoding.PEM, serialization.PrivateFormat.PKCS8,
                                                       serialization.NoEncryption()).decode())
    VAPID["priv"] = key
    VAPID["pub"] = b64u(key.public_key().public_bytes(serialization.Encoding.X962,
                                                       serialization.PublicFormat.UncompressedPoint))


def vapid_headers(endpoint):
    u = urlparse(endpoint)
    seg = lambda o: b64u(json.dumps(o, separators=(",", ":")).encode())
    signing = seg({"typ": "JWT", "alg": "ES256"}) + "." + seg(
        {"aud": f"{u.scheme}://{u.netloc}", "exp": int(time.time()) + 12 * 3600, "sub": VAPID_SUBJECT})
    r, s = decode_dss_signature(VAPID["priv"].sign(signing.encode(), ec.ECDSA(hashes.SHA256())))
    sig = r.to_bytes(32, "big") + s.to_bytes(32, "big")
    return {"Authorization": f"vapid t={signing}.{b64u(sig)}, k={VAPID['pub']}"}


def encrypt_push(payload: bytes, p256dh: str, auth: str) -> bytes:
    """aes128gcm по RFC 8291."""
    ua_pub, auth_secret = unb64u(p256dh), unb64u(auth)
    ua_key = ec.EllipticCurvePublicKey.from_encoded_point(ec.SECP256R1(), ua_pub)
    as_priv = ec.generate_private_key(ec.SECP256R1())
    as_pub = as_priv.public_key().public_bytes(serialization.Encoding.X962, serialization.PublicFormat.UncompressedPoint)
    secret = as_priv.exchange(ec.ECDH(), ua_key)
    prk = HKDF(algorithm=hashes.SHA256(), length=32, salt=auth_secret,
               info=b"WebPush: info\x00" + ua_pub + as_pub).derive(secret)
    salt = os.urandom(16)
    cek = HKDF(algorithm=hashes.SHA256(), length=16, salt=salt, info=b"Content-Encoding: aes128gcm\x00").derive(prk)
    nonce = HKDF(algorithm=hashes.SHA256(), length=12, salt=salt, info=b"Content-Encoding: nonce\x00").derive(prk)
    ct = AESGCM(cek).encrypt(nonce, payload + b"\x02", None)
    return salt + struct.pack(">I", 4096) + bytes([len(as_pub)]) + as_pub + ct


def send_push(sub, payload: dict) -> int:
    body = encrypt_push(json.dumps(payload, ensure_ascii=False).encode(), sub["p256dh"], sub["auth"])
    headers = {"Content-Encoding": "aes128gcm", "Content-Type": "application/octet-stream",
               "TTL": "86400", "Urgency": "normal", **vapid_headers(sub["endpoint"])}
    req = urllib.request.Request(sub["endpoint"], data=body, headers=headers, method="POST")
    try:
        with urllib.request.urlopen(req, timeout=15) as r:
            return r.status
    except urllib.error.HTTPError as e:
        return e.code


def push_worker():
    while True:
        notes = push_queue.get()
        try:
            c = connect()
            try:
                subs = [dict(r) for r in c.execute(
                    "SELECT ps.* FROM push_subs ps JOIN users u ON u.id=ps.user_id WHERE u.role='boss'")]
            finally:
                c.close()
            for type_, data in notes:
                for sub in subs:
                    title, body = push_message(type_, data, sub["lang"])
                    try:
                        code = send_push(sub, {"title": title, "body": body[:900], "tag": type_, "url": "./"})
                    except Exception as e:
                        log("push error", type(e).__name__, str(e)[:120]);
                        continue
                    if code in (404, 410):  # подписка больше не действует
                        with tx(bump=False) as x:
                            x.c.execute("DELETE FROM push_subs WHERE endpoint=?", (sub["endpoint"],))
                    elif code >= 300:
                        log("push status", code)
        except Exception:
            log("push worker error", traceback.format_exc())


# ───────────────────────── состояние для интерфейса ─────────────────────────
def build_state(c, u, rev):
    boss = u["role"] == "boss"
    c.execute("BEGIN")
    try:
        products = [{"id": r["id"], "name": r["name"], "grade": r["grade"], "unit": r["unit"],
                     "buy": r["buy"] if boss else 0, "sell": r["sell"], "min": r["min"], "stock": r["stock"]}
                    for r in c.execute("SELECT * FROM products ORDER BY name")]
        moves = [{"id": r["id"], "pid": r["pid"], "ts": r["ts"], "type": r["type"], "qty": r["qty"], "bal": r["bal"],
                  "user": r["user"], "note": r["note"], "reason": r["reason"]}
                 for r in c.execute("SELECT * FROM moves ORDER BY ts, rowid")]
        items: dict = {}
        for r in c.execute("SELECT * FROM sale_items ORDER BY id"):
            items.setdefault(r["sale_id"], []).append(
                {"pid": r["pid"], "name": r["name"], "grade": r["grade"], "unit": r["unit"], "qty": r["qty"],
                 "price": r["price"], "cost": r["cost"] if boss else 0})
        sales = [{"id": r["id"], "no": r["no"], "ts": r["ts"], "items": items.get(r["id"], []), "total": r["total"],
                  "pay": r["pay"], "customer": r["customer"], "phone": r["phone"], "due": r["due"],
                  "status": r["status"], "by": r["by_user"], "byRole": r["by_role"], "confirmedBy": r["confirmed_by"],
                  "confirmedTs": r["confirmed_ts"]} for r in c.execute("SELECT * FROM sales ORDER BY no")]
        payments = [{"id": r["id"], "saleId": r["sale_id"], "ts": r["ts"], "amount": r["amount"], "by": r["by_user"],
                     "note": r["note"]} for r in c.execute("SELECT * FROM payments ORDER BY ts, rowid")]
        notes = []
        if boss:
            notes = [{"id": r["id"], "ts": r["ts"], "type": r["type"], "data": json.loads(r["data"]),
                      "read": bool(r["read"])} for r in c.execute("SELECT * FROM notes ORDER BY ts, rowid")]
        settings = {"dailyHour": int(get_setting(c, "daily_hour", "20"))}
    finally:
        c.execute("COMMIT")
    return {"rev": rev, "me": {"u": u["username"], "role": u["role"]}, "products": products, "moves": moves,
            "sales": sales, "payments": payments, "notes": notes, "settings": settings}


# ───────────────────────── обработчики API ─────────────────────────
def h_health(u, b, p, r):
    return {"ok": True}


def h_login(u, b, p, r):
    from starlette.responses import JSONResponse
    me, token = do_login(b, r.client.host if r.client else "?")
    resp = JSONResponse({"me": me})
    resp.set_cookie("sid", token, max_age=SESSION_DAYS * 86400, httponly=True, samesite="strict",
                    secure=r.url.scheme == "https", path="/")
    return resp


def h_logout(u, b, p, r):
    from starlette.responses import JSONResponse
    tok = r.cookies.get("sid")
    if tok:
        with tx(bump=False) as x:
            x.c.execute("DELETE FROM sessions WHERE token=?", (sha(tok),))
    resp = JSONResponse({"ok": True})
    resp.delete_cookie("sid", path="/")
    return resp


def h_state(u, b, p, r):
    c = connect()
    try:
        rev = int(get_setting(c, "rev", "0"))
        if r.query_params.get("rev") == str(rev):
            return {"unchanged": True, "rev": rev}
        return build_state(c, u, rev)
    finally:
        c.close()


def _check_new_password(pw):
    if len(pw) < 8 or len(pw) > 200:
        raise ApiError("weak_password")


def h_password(u, b, p, r):
    old, new = str(b.get("old", "")), str(b.get("new", ""))
    _check_new_password(new)
    with tx(bump=False) as x:
        row = x.c.execute("SELECT pw FROM users WHERE id=?", (u["id"],)).fetchone()
        if not verify_pw(old, row["pw"]):
            raise ApiError("wrong_password")
        x.c.execute("UPDATE users SET pw=? WHERE id=?", (hash_pw(new), u["id"]))
        x.c.execute("DELETE FROM sessions WHERE user_id=? AND token<>?",
                    (u["id"], sha(r.cookies.get("sid") or "")))
    return {"ok": True}


def h_admin_password(u, b, p, r):
    new = str(b.get("new", ""))
    _check_new_password(new)
    with tx(bump=False) as x:
        row = x.c.execute("SELECT id FROM users WHERE role='admin'").fetchone()
        x.c.execute("UPDATE users SET pw=? WHERE id=?", (hash_pw(new), row["id"]))
        x.c.execute("DELETE FROM sessions WHERE user_id=?", (row["id"],))
    return {"ok": True}


def h_product_create(u, b, p, r):
    with tx() as x:
        return {"id": create_product(x, u, b)}


def h_product_update(u, b, p, r):
    with tx() as x:
        update_product(x, u, p["pid"], b)
    return {"ok": True}


def h_product_delete(u, b, p, r):
    with tx() as x:
        if not product_row(x, p["pid"]):
            raise ApiError("not_found", 404)
        x.c.execute("DELETE FROM moves WHERE pid=?", (p["pid"],))
        x.c.execute("DELETE FROM products WHERE id=?", (p["pid"],))
    return {"ok": True}


def h_receive(u, b, p, r):
    with tx() as x:
        receive(x, u, p["pid"], b)
    return {"ok": True}


def h_writeoff(u, b, p, r):
    with tx() as x:
        writeoff(x, u, p["pid"], b)
    return {"ok": True}


def h_sale_create(u, b, p, r):
    with tx() as x:
        sid = create_sale(x, u, b)
    return {"id": sid}


def h_sale_confirm(u, b, p, r):
    with tx() as x:
        confirm_sale(x, u, p["sid"])
    return {"ok": True}


def h_sale_reject(u, b, p, r):
    with tx() as x:
        reject_sale(x, u, p["sid"])
    return {"ok": True}


def h_repay(u, b, p, r):
    with tx() as x:
        repay(x, u, p["sid"], b)
    return {"ok": True}


def h_notes_read(u, b, p, r):
    with tx() as x:
        x.c.execute("UPDATE notes SET read=1 WHERE read=0")
    return {"ok": True}


def h_settings(u, b, p, r):
    try:
        h = int(b.get("dailyHour"))
    except (TypeError, ValueError):
        raise ApiError("bad_number")
    if not 0 <= h <= 23:
        raise ApiError("bad_number")
    with tx() as x:
        set_setting(x.c, "daily_hour", h)
    tick()  # если время уже наступило — итог дня появится сразу
    return {"ok": True}


def h_push_key(u, b, p, r):
    return {"publicKey": VAPID["pub"]}


def h_push_subscribe(u, b, p, r):
    ep = txt(b.get("endpoint"), 1000)
    keys = b.get("keys") or {}
    lang = b.get("lang") if b.get("lang") in ("uz", "uzl", "ru") else "uz"
    scheme = urlparse(ep).scheme
    if scheme != "https" and not (ALLOW_HTTP_PUSH and scheme == "http"):
        raise ApiError("bad_request")
    try:
        if len(unb64u(str(keys.get("p256dh")))) != 65 or len(unb64u(str(keys.get("auth")))) < 16:
            raise ValueError
    except Exception:
        raise ApiError("bad_request")
    with tx(bump=False) as x:
        x.c.execute("INSERT INTO push_subs(endpoint,p256dh,auth,lang,user_id,created) VALUES(?,?,?,?,?,?) "
                    "ON CONFLICT(endpoint) DO UPDATE SET p256dh=excluded.p256dh, auth=excluded.auth, "
                    "lang=excluded.lang, user_id=excluded.user_id",
                    (ep, str(keys["p256dh"]), str(keys["auth"]), lang, u["id"], now_ms()))
        x.c.execute("DELETE FROM push_subs WHERE user_id=? AND endpoint NOT IN "
                    "(SELECT endpoint FROM push_subs WHERE user_id=? ORDER BY created DESC LIMIT 10)",
                    (u["id"], u["id"]))
    return {"ok": True}


def h_push_unsubscribe(u, b, p, r):
    with tx(bump=False) as x:
        x.c.execute("DELETE FROM push_subs WHERE endpoint=? AND user_id=?", (txt(b.get("endpoint"), 1000), u["id"]))
    return {"ok": True}


# ───────────────────────── запуск ─────────────────────────
def seed_demo():
    with tx() as x:
        if x.c.execute("SELECT COUNT(*) FROM products").fetchone()[0]:
            return
        u = {"username": "boss", "role": "boss"}
        for name, grade, unit, buy, sell, mn, stock in [
            ("Un", "Oliy nav", "kg", 6.5, 8, 50, 420), ("O'simlik yog'i", "Rafinadlangan", "l", 19, 23, 20, 64),
            ("Tuxum", "C1", "pcs", 1.6, 2, 200, 150), ("Guruch", "Lazer", "kg", 14, 17, 40, 260)]:
            create_product(x, u, {"name": name, "grade": grade, "unit": unit, "buy": buy, "sell": sell,
                                  "min": mn, "stock": stock})
        x.notes.clear()


def bootstrap():
    Path(DB_PATH).parent.mkdir(parents=True, exist_ok=True)
    c = connect()
    try:
        c.executescript(SCHEMA)
    finally:
        c.close()
    created = []
    with tx(bump=False) as x:
        if x.c.execute("SELECT COUNT(*) FROM users").fetchone()[0] == 0:
            for name, env in (("boss", "BOSS_PASSWORD"), ("admin", "ADMIN_PASSWORD")):
                given = os.environ.get(env)
                pw = given or secrets.token_urlsafe(9)
                x.c.execute("INSERT INTO users(username,role,pw,created) VALUES(?,?,?,?)",
                            (name, name, hash_pw(pw), now_ms()))
                created.append((name, pw, bool(given)))
        if get_setting(x.c, "rev") is None:
            set_setting(x.c, "rev", 1)
            set_setting(x.c, "daily_hour", 20)
            set_setting(x.c, "last_daily", "")
        load_vapid(x.c)
    if created:
        print("\n" + "=" * 60 + "\n Первый запуск. Логины и пароли (после входа смените их):", file=sys.stderr)
        for name, pw, given in created:
            print(f"   {name:<6} : {pw if not given else '(из переменной окружения)'}", file=sys.stderr)
        print("=" * 60 + "\n", file=sys.stderr, flush=True)
    if os.environ.get("SEED_DEMO") == "1":
        seed_demo()


def create_app():
    from starlette.applications import Starlette
    from starlette.concurrency import run_in_threadpool
    from starlette.datastructures import MutableHeaders
    from starlette.responses import JSONResponse, Response
    from starlette.routing import Mount, Route
    from starlette.staticfiles import StaticFiles

    def csrf(request):
        if request.method in ("GET", "HEAD", "OPTIONS"):
            return
        origin = request.headers.get("origin")
        if origin and urlparse(origin).netloc != request.headers.get("host", ""):
            raise ApiError("forbidden", 403)
        if not request.headers.get("content-type", "").startswith("application/json"):
            raise ApiError("bad_request", 415)

    def api(fn, roles=None, public=False):
        async def handler(request):
            try:
                csrf(request)
                user = None
                if not public:
                    user = await run_in_threadpool(get_user, request.cookies.get("sid"))
                    if not user:
                        raise ApiError("unauthorized", 401)
                    if roles and user["role"] not in roles:
                        raise ApiError("forbidden", 403)
                body = {}
                if request.method in ("POST", "PUT", "DELETE"):
                    raw = await request.body()
                    if len(raw) > 1_000_000:
                        raise ApiError("too_big", 413)
                    try:
                        body = json.loads(raw) if raw else {}
                    except ValueError:
                        raise ApiError("bad_request")
                    if not isinstance(body, dict):
                        raise ApiError("bad_request")
                res = await run_in_threadpool(fn, user, body, request.path_params, request)
                return res if isinstance(res, Response) else JSONResponse(res)
            except ApiError as e:
                return JSONResponse({"error": e.code, **e.extra}, status_code=e.status)
            except Exception:
                log("API error", request.method, request.url.path, traceback.format_exc())
                return JSONResponse({"error": "server_error"}, status_code=500)
        return handler

    boss, admin = ("boss",), ("admin",)
    R = lambda path, fn, methods, **kw: Route(path, api(fn, **kw), methods=methods)
    routes = [
        R("/api/health", h_health, ["GET"], public=True),
        R("/api/login", h_login, ["POST"], public=True),
        R("/api/logout", h_logout, ["POST"]),
        R("/api/state", h_state, ["GET"]),
        R("/api/password", h_password, ["POST"]),
        R("/api/users/admin/password", h_admin_password, ["POST"], roles=boss),
        R("/api/products", h_product_create, ["POST"]),
        R("/api/products/{pid}", h_product_update, ["PUT"]),
        R("/api/products/{pid}", h_product_delete, ["DELETE"], roles=boss),
        R("/api/products/{pid}/receive", h_receive, ["POST"]),
        R("/api/products/{pid}/writeoff", h_writeoff, ["POST"]),
        R("/api/sales", h_sale_create, ["POST"]),
        R("/api/sales/{sid}/confirm", h_sale_confirm, ["POST"], roles=admin),
        R("/api/sales/{sid}/reject", h_sale_reject, ["POST"], roles=admin),
        R("/api/sales/{sid}/payments", h_repay, ["POST"]),
        R("/api/notes/read", h_notes_read, ["POST"], roles=boss),
        R("/api/settings", h_settings, ["PUT"], roles=boss),
        R("/api/push/key", h_push_key, ["GET"], roles=boss),
        R("/api/push/subscribe", h_push_subscribe, ["POST"], roles=boss),
        R("/api/push/unsubscribe", h_push_unsubscribe, ["POST"], roles=boss),
        Mount("/", app=StaticFiles(directory=str(STATIC), html=True), name="static"),
    ]

    CSP = ("default-src 'self'; script-src 'self' 'unsafe-inline'; style-src 'self' 'unsafe-inline'; "
           "img-src 'self' data:; connect-src 'self'; manifest-src 'self'; worker-src 'self'; "
           "frame-ancestors 'none'; base-uri 'self'; form-action 'self'")

    class Headers:
        def __init__(self, app):
            self.app = app

        async def __call__(self, scope, receive, send):
            if scope["type"] != "http":
                return await self.app(scope, receive, send)
            path = scope.get("path", "")

            async def snd(m):
                if m["type"] == "http.response.start":
                    h = MutableHeaders(scope=m)
                    h["X-Content-Type-Options"] = "nosniff"
                    h["Referrer-Policy"] = "same-origin"
                    h["X-Frame-Options"] = "DENY"
                    h["Content-Security-Policy"] = CSP
                    if path.startswith("/api/"):
                        h["Cache-Control"] = "no-store"
                    elif path in ("/", "/index.html", "/sw.js", "/manifest.webmanifest"):
                        h["Cache-Control"] = "no-cache"
                await send(m)
            await self.app(scope, receive, snd)

    @asynccontextmanager
    async def lifespan(app):
        threading.Thread(target=scheduler, daemon=True, name="scheduler").start()
        threading.Thread(target=push_worker, daemon=True, name="push").start()
        yield

    app = Starlette(routes=routes, lifespan=lifespan)
    return Headers(app)


def main():
    ap = argparse.ArgumentParser(description="Ombor hisobi / Учёт склада: сервер")
    ap.add_argument("--host", default=os.environ.get("HOST", "0.0.0.0"))
    ap.add_argument("--port", type=int, default=int(os.environ.get("PORT", "8000")))
    ap.add_argument("--set-password", metavar="USER", help="сменить пароль пользователя boss или admin и выйти")
    args = ap.parse_args()
    bootstrap()
    if args.set_password:
        pw = os.environ.get("NEW_PASSWORD") or getpass.getpass("Новый пароль (не короче 8 символов): ")
        _check_new_password(pw)
        with tx(bump=False) as x:
            cur = x.c.execute("UPDATE users SET pw=? WHERE username=?", (hash_pw(pw), args.set_password.lower()))
            if cur.rowcount == 0:
                sys.exit("Нет такого пользователя (есть: boss, admin)")
            x.c.execute("DELETE FROM sessions WHERE user_id=(SELECT id FROM users WHERE username=?)",
                        (args.set_password.lower(),))
        print("Пароль изменён.")
        return
    import uvicorn
    uvicorn.run(create_app(), host=args.host, port=args.port, proxy_headers=True, forwarded_allow_ips="*",
                log_level="info")


if __name__ == "__main__":
    main()
