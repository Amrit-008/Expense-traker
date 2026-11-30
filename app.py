"""SpendWise: Personal Expense Tracker (single-file edition, 100% Python).

Features: record daily expenses, categorise spending, total & monthly expenses,
highest spending category, save & retrieve records, plus user accounts, budgets,
reports, settings and CSV backup.

Run:      pip install streamlit pandas altair
          streamlit run app.py        (or simply: python app.py)
Data is stored in expenses.db next to this file (override with EXPENSE_DB env var).
"""
from __future__ import annotations

from contextlib import contextmanager
from datetime import date, datetime, timedelta
from pathlib import Path
import calendar
import csv
import hashlib
import hmac
import html
import io
import os
import random
import re
import secrets
import sqlite3
import time

try:
    import altair as alt
except ImportError:  # charts fall back to Streamlit's built-in ones
    alt = None
import pandas as pd
import inspect
import sys

try:
    import streamlit as _st
except ImportError:
    print("\nStreamlit is not installed. Run this once, then start the app again:\n"
          "    python -m pip install -r requirements_1.txt\n")
    input("Press Enter to close...")
    sys.exit(1)


# ---------------------------------------------------------------------------
# Started with "python app.py"? Relaunch through Streamlit automatically.
# ---------------------------------------------------------------------------
def _ensure_streamlit_runtime() -> None:
    try:
        from streamlit.runtime import exists
        running = exists()
    except Exception:
        running = False
    if not running and __name__ == "__main__":
        import subprocess
        try:
            code = subprocess.call([sys.executable, "-m", "streamlit", "run", os.path.abspath(__file__)])
        except Exception as e:
            print("Could not start Streamlit:", e)
            code = 1
        if code:
            input("\nThe app stopped (see the message above). Press Enter to close...")
        sys.exit(code)


_ensure_streamlit_runtime()


# ---------------------------------------------------------------------------
# Compatibility layer: works on old and new Streamlit versions by dropping
# options a version doesn't support and translating use_container_width.
# ---------------------------------------------------------------------------
def _is_dg(obj) -> bool:
    return type(obj).__name__ == "DeltaGenerator"


def _box(res):
    if _is_dg(res):
        return _Compat(res)
    if isinstance(res, (list, tuple)) and res and all(_is_dg(r) for r in res):
        return [_Compat(r) for r in res]
    return res


def _wrap(fn):
    def call(*args, **kwargs):
        try:
            params = inspect.signature(fn).parameters
        except (TypeError, ValueError):
            params = None
        if params is not None and not any(p.kind == p.VAR_KEYWORD for p in params.values()):
            if "use_container_width" in kwargs and "use_container_width" not in params:
                stretch = kwargs.pop("use_container_width")
                if stretch and "width" in params and "width" not in kwargs:
                    kwargs["width"] = "stretch"
            kwargs = {k: v for k, v in kwargs.items() if k in params}
        return _box(fn(*args, **kwargs))
    return call


class _Compat:
    def __init__(self, target):
        object.__setattr__(self, "_t", target)

    def __getattr__(self, name):
        if name == "rerun" and not hasattr(self._t, "rerun"):
            return getattr(self._t, "experimental_rerun")
        attr = getattr(self._t, name)
        if name in ("column_config", "session_state", "query_params"):
            return attr
        if _is_dg(attr):
            return _Compat(attr)
        if callable(attr) and not isinstance(attr, type) and not inspect.ismodule(attr):
            return _wrap(attr)
        return attr

    def __setattr__(self, name, value):
        setattr(self._t, name, value)

    def __enter__(self):
        self._t.__enter__()
        return self

    def __exit__(self, *exc):
        return self._t.__exit__(*exc)


st = _Compat(_st)


def qp_get(name):
    try:
        return st.query_params.get(name)
    except Exception:
        return None


def qp_set(name, value) -> None:
    try:
        st.query_params[name] = value
    except Exception:
        pass


def qp_clear() -> None:
    try:
        st.query_params.clear()
    except Exception:
        pass


# ============================================================================
# core · database
# ============================================================================
def _default_db() -> Path:
    here = Path(__file__).resolve().parent
    try:
        probe = here / ".write_test"
        probe.write_text("x")
        probe.unlink()
        return here / "expenses.db"
    except Exception:
        return Path.home() / "expenses.db"


DB_PATH = Path(os.environ.get("EXPENSE_DB", _default_db()))

DEFAULT_CATEGORIES: dict[str, str] = {
    "Food": "🍔",
    "Groceries": "🛒",
    "Transport": "🚕",
    "Shopping": "🛍️",
    "Bills & Utilities": "💡",
    "Rent": "🏠",
    "Entertainment": "🎬",
    "Health": "💊",
    "Education": "📚",
    "Travel": "✈️",
    "Other": "📦",
}
CUSTOM_ICON = "🏷️"
PAYMENT_METHODS = ["UPI", "Cash", "Debit Card", "Credit Card", "Net Banking", "Wallet", "Other"]
TOTAL_BUDGET = "__total__"
SESSION_DAYS = 14
CSV_FIELDS = ["date", "category", "amount", "payment_method", "description"]


def set_db_path(path) -> None:
    global DB_PATH
    DB_PATH = Path(path)


@contextmanager
def connect():
    conn = sqlite3.connect(DB_PATH)
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA foreign_keys = ON")
    try:
        yield conn
        conn.commit()
    finally:
        conn.close()


SCHEMA = """
CREATE TABLE IF NOT EXISTS users (
    id            INTEGER PRIMARY KEY AUTOINCREMENT,
    username      TEXT NOT NULL UNIQUE COLLATE NOCASE,
    name          TEXT NOT NULL,
    password_hash TEXT NOT NULL,
    salt          TEXT NOT NULL,
    currency      TEXT NOT NULL DEFAULT '₹',
    created_at    TEXT NOT NULL DEFAULT (datetime('now'))
);
CREATE TABLE IF NOT EXISTS expenses (
    id             INTEGER PRIMARY KEY AUTOINCREMENT,
    user_id        INTEGER REFERENCES users(id) ON DELETE CASCADE,
    date           TEXT NOT NULL,
    category       TEXT NOT NULL,
    amount         REAL NOT NULL CHECK (amount > 0),
    payment_method TEXT NOT NULL DEFAULT 'Other',
    description    TEXT DEFAULT '',
    created_at     TEXT NOT NULL DEFAULT (datetime('now'))
);
CREATE INDEX IF NOT EXISTS idx_expenses_user_date ON expenses(user_id, date);
CREATE TABLE IF NOT EXISTS budgets (
    user_id  INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
    category TEXT NOT NULL,
    amount   REAL NOT NULL CHECK (amount > 0),
    PRIMARY KEY (user_id, category)
);
CREATE TABLE IF NOT EXISTS categories (
    user_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
    name    TEXT NOT NULL COLLATE NOCASE,
    icon    TEXT NOT NULL DEFAULT '🏷️',
    PRIMARY KEY (user_id, name)
);
CREATE TABLE IF NOT EXISTS sessions (
    token      TEXT PRIMARY KEY,
    user_id    INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
    expires_at TEXT NOT NULL
);
"""


def init_db() -> None:
    with connect() as conn:
        # Upgrade a database created by the first (single-user) version of the app.
        cols = {r["name"] for r in conn.execute("PRAGMA table_info(expenses)")}
        if cols and "user_id" not in cols:
            conn.execute("ALTER TABLE expenses ADD COLUMN user_id INTEGER")
        if cols and "payment_method" not in cols:
            conn.execute("ALTER TABLE expenses ADD COLUMN payment_method TEXT NOT NULL DEFAULT 'Other'")
        if cols and "created_at" not in cols:
            conn.execute("ALTER TABLE expenses ADD COLUMN created_at TEXT NOT NULL DEFAULT ''")
        conn.executescript(SCHEMA)


# ------------------------------------------------------------------ users
def create_user(username: str, name: str, password_hash: str, salt: str) -> int:
    with connect() as conn:
        cur = conn.execute(
            "INSERT INTO users (username, name, password_hash, salt) VALUES (?, ?, ?, ?)",
            (username.strip(), name.strip(), password_hash, salt),
        )
        uid = cur.lastrowid
        # The very first account inherits records from the old single-user version.
        if conn.execute("SELECT COUNT(*) FROM users").fetchone()[0] == 1:
            conn.execute("UPDATE expenses SET user_id = ? WHERE user_id IS NULL", (uid,))
        return uid


def get_user(user_id: int) -> dict | None:
    with connect() as conn:
        row = conn.execute("SELECT * FROM users WHERE id = ?", (user_id,)).fetchone()
    return dict(row) if row else None


def get_user_by_username(username: str) -> dict | None:
    with connect() as conn:
        row = conn.execute("SELECT * FROM users WHERE username = ?", (username.strip(),)).fetchone()
    return dict(row) if row else None


def update_user(user_id: int, **fields) -> None:
    allowed = {"name", "currency", "password_hash", "salt"}
    fields = {k: v for k, v in fields.items() if k in allowed}
    if not fields:
        return
    sets = ", ".join(f"{k} = ?" for k in fields)
    with connect() as conn:
        conn.execute(f"UPDATE users SET {sets} WHERE id = ?", (*fields.values(), user_id))


def delete_user(user_id: int) -> None:
    with connect() as conn:
        for table in ("expenses", "budgets", "categories", "sessions"):
            conn.execute(f"DELETE FROM {table} WHERE user_id = ?", (user_id,))
        conn.execute("DELETE FROM users WHERE id = ?", (user_id,))


# --------------------------------------------------------------- sessions
def create_session(user_id: int) -> str:
    token = secrets.token_urlsafe(32)
    expires = (datetime.now() + timedelta(days=SESSION_DAYS)).isoformat(timespec="seconds")
    with connect() as conn:
        conn.execute("DELETE FROM sessions WHERE expires_at < ?", (datetime.now().isoformat(),))
        conn.execute("INSERT INTO sessions VALUES (?, ?, ?)", (token, user_id, expires))
    return token


def get_session_user(token: str) -> dict | None:
    with connect() as conn:
        row = conn.execute(
            "SELECT user_id FROM sessions WHERE token = ? AND expires_at > ?",
            (token, datetime.now().isoformat()),
        ).fetchone()
    return get_user(row["user_id"]) if row else None


def delete_session(token: str) -> None:
    with connect() as conn:
        conn.execute("DELETE FROM sessions WHERE token = ?", (token,))


def delete_all_sessions(user_id: int) -> None:
    with connect() as conn:
        conn.execute("DELETE FROM sessions WHERE user_id = ?", (user_id,))


# --------------------------------------------------------------- expenses
def validate_expense(expense_date, category, amount, payment_method="Other"):
    if isinstance(expense_date, datetime):
        expense_date = expense_date.date()
    if isinstance(expense_date, str):
        try:
            expense_date = datetime.strptime(expense_date.strip(), "%Y-%m-%d").date()
        except ValueError:
            raise ValueError(f"Invalid date '{expense_date}' (use YYYY-MM-DD).") from None
    if not isinstance(expense_date, date):
        raise ValueError("Please choose a valid date.")
    if expense_date > date.today():
        raise ValueError("Date can't be in the future.")
    category = (category or "").strip()
    if not category:
        raise ValueError("Please choose a category.")
    try:
        amount = round(float(amount), 2)
    except (TypeError, ValueError):
        raise ValueError(f"Invalid amount '{amount}'.") from None
    if amount <= 0:
        raise ValueError("Amount must be greater than 0.")
    if amount > 100_000_000:
        raise ValueError("That amount looks too large.")
    payment_method = (payment_method or "Other").strip() or "Other"
    return expense_date.isoformat(), category, amount, payment_method


def add_expense(user_id, expense_date, category, amount, payment_method="Other", description="") -> int:
    d, c, a, m = validate_expense(expense_date, category, amount, payment_method)
    with connect() as conn:
        cur = conn.execute(
            "INSERT INTO expenses (user_id, date, category, amount, payment_method, description) "
            "VALUES (?, ?, ?, ?, ?, ?)",
            (user_id, d, c, a, m, (description or "").strip()[:200]),
        )
        return cur.lastrowid


def update_expense(user_id, expense_id, expense_date, category, amount, payment_method, description) -> None:
    d, c, a, m = validate_expense(expense_date, category, amount, payment_method)
    with connect() as conn:
        conn.execute(
            "UPDATE expenses SET date=?, category=?, amount=?, payment_method=?, description=? "
            "WHERE id=? AND user_id=?",
            (d, c, a, m, (description or "").strip()[:200], expense_id, user_id),
        )


def delete_expense(user_id, expense_id) -> None:
    with connect() as conn:
        conn.execute("DELETE FROM expenses WHERE id=? AND user_id=?", (expense_id, user_id))


def delete_all_expenses(user_id) -> int:
    with connect() as conn:
        return conn.execute("DELETE FROM expenses WHERE user_id=?", (user_id,)).rowcount


def get_expenses(user_id, start=None, end=None, categories=None, methods=None,
                 search=None, min_amount=None, max_amount=None) -> list[dict]:
    """Return a user's expenses (newest first) with optional filters."""
    sql, params = "SELECT * FROM expenses WHERE user_id = ?", [user_id]
    if start:
        sql += " AND date >= ?"
        params.append(str(start))
    if end:
        sql += " AND date <= ?"
        params.append(str(end))
    if categories:
        sql += f" AND category IN ({','.join('?' * len(categories))})"
        params.extend(categories)
    if methods:
        sql += f" AND payment_method IN ({','.join('?' * len(methods))})"
        params.extend(methods)
    if search:
        sql += " AND (description LIKE ? OR category LIKE ?)"
        params.extend([f"%{search.strip()}%"] * 2)
    if min_amount is not None:
        sql += " AND amount >= ?"
        params.append(min_amount)
    if max_amount is not None:
        sql += " AND amount <= ?"
        params.append(max_amount)
    sql += " ORDER BY date DESC, id DESC"
    with connect() as conn:
        return [dict(r) for r in conn.execute(sql, params)]


# ------------------------------------------------------------- categories
def get_categories(user_id) -> dict[str, str]:
    """All categories for a user → icon. Defaults, then custom, then any used in records."""
    cats = dict(DEFAULT_CATEGORIES)
    with connect() as conn:
        for r in conn.execute("SELECT name, icon FROM categories WHERE user_id=? ORDER BY name", (user_id,)):
            cats.setdefault(r["name"], r["icon"])
        for r in conn.execute("SELECT DISTINCT category FROM expenses WHERE user_id=?", (user_id,)):
            cats.setdefault(r["category"], CUSTOM_ICON)
    return cats


def get_custom_categories(user_id) -> dict[str, str]:
    with connect() as conn:
        return {r["name"]: r["icon"] for r in
                conn.execute("SELECT name, icon FROM categories WHERE user_id=? ORDER BY name", (user_id,))}


def add_category(user_id, name: str, icon: str = CUSTOM_ICON) -> None:
    name = (name or "").strip()
    if not name:
        raise ValueError("Category name is required.")
    if len(name) > 30:
        raise ValueError("Keep category names under 30 characters.")
    if name.lower() in (c.lower() for c in DEFAULT_CATEGORIES) or name == TOTAL_BUDGET:
        raise ValueError(f"'{name}' already exists.")
    try:
        with connect() as conn:
            conn.execute("INSERT INTO categories VALUES (?, ?, ?)",
                         (user_id, name, (icon or CUSTOM_ICON).strip()[:4] or CUSTOM_ICON))
    except sqlite3.IntegrityError:
        raise ValueError(f"'{name}' already exists.") from None


def delete_category(user_id, name: str) -> None:
    with connect() as conn:
        conn.execute("DELETE FROM categories WHERE user_id=? AND name=?", (user_id, name))


# ---------------------------------------------------------------- budgets
def get_budgets(user_id) -> dict[str, float]:
    with connect() as conn:
        return {r["category"]: r["amount"] for r in
                conn.execute("SELECT category, amount FROM budgets WHERE user_id=?", (user_id,))}


def set_budget(user_id, category: str, amount) -> None:
    """Set a monthly budget; an empty or zero amount removes it."""
    with connect() as conn:
        if not amount or float(amount) <= 0:
            conn.execute("DELETE FROM budgets WHERE user_id=? AND category=?", (user_id, category))
        else:
            conn.execute(
                "INSERT INTO budgets VALUES (?, ?, ?) "
                "ON CONFLICT(user_id, category) DO UPDATE SET amount=excluded.amount",
                (user_id, category, round(float(amount), 2)),
            )


# ------------------------------------------------------------ CSV in/out
def export_csv(expenses: list[dict]) -> str:
    buf = io.StringIO()
    writer = csv.DictWriter(buf, fieldnames=CSV_FIELDS, extrasaction="ignore")
    writer.writeheader()
    for e in sorted(expenses, key=lambda e: (e["date"], e.get("id", 0))):
        writer.writerow(e)
    return buf.getvalue()


def import_csv(user_id, text: str) -> tuple[int, list[str]]:
    reader = csv.DictReader(io.StringIO(text))
    fields = {f.strip().lower() for f in (reader.fieldnames or [])}
    missing = {"date", "category", "amount"} - fields
    if missing:
        return 0, [f"CSV is missing column(s): {', '.join(sorted(missing))}"]
    added, errors = 0, []
    for line_no, raw in enumerate(reader, start=2):
        row = {(k or "").strip().lower(): (v or "") for k, v in raw.items()}
        try:
            add_expense(user_id, row["date"], row["category"], row["amount"],
                        row.get("payment_method") or "Other", row.get("description", ""))
            added += 1
        except ValueError as exc:
            errors.append(f"Row {line_no}: {exc}")
    return added, errors


# ============================================================================
# core · auth
# ============================================================================
ITERATIONS = 200_000
USERNAME_RE = re.compile(r"^[A-Za-z0-9_]{3,20}$")


def hash_password(password: str, salt: str | None = None) -> tuple[str, str]:
    salt = salt or secrets.token_hex(16)
    digest = hashlib.pbkdf2_hmac("sha256", password.encode(), bytes.fromhex(salt), ITERATIONS)
    return digest.hex(), salt


def verify_password(password: str, password_hash: str, salt: str) -> bool:
    return hmac.compare_digest(hash_password(password, salt)[0], password_hash)


def password_problems(password: str) -> list[str]:
    problems = []
    if len(password) < 8:
        problems.append("at least 8 characters")
    if not re.search(r"[A-Za-z]", password):
        problems.append("a letter")
    if not re.search(r"\d", password):
        problems.append("a number")
    return problems


def password_strength(password: str) -> tuple[int, str]:
    """Score 0-4 with a label, for the sign-up strength meter."""
    if not password:
        return 0, ""
    score = sum([
        len(password) >= 8,
        len(password) >= 12,
        bool(re.search(r"[a-z]", password) and re.search(r"[A-Z]", password)),
        bool(re.search(r"\d", password)),
        bool(re.search(r"[^A-Za-z0-9]", password)),
    ])
    score = min(score, 4)
    return score, ["Very weak", "Weak", "Fair", "Good", "Strong"][score]


def sign_up(username: str, name: str, password: str, confirm: str) -> tuple[dict | None, str | None]:
    username, name = (username or "").strip(), (name or "").strip()
    if not name:
        return None, "Please enter your name."
    if not USERNAME_RE.match(username):
        return None, "Username must be 3–20 characters: letters, numbers or _."
    if problems := password_problems(password or ""):
        return None, "Password needs " + ", ".join(problems) + "."
    if password != confirm:
        return None, "Passwords don't match."
    pw_hash, salt = hash_password(password)
    try:
        uid = create_user(username, name, pw_hash, salt)
    except sqlite3.IntegrityError:
        return None, "That username is taken."
    return get_user(uid), None


def log_in(username: str, password: str) -> dict | None:
    user = get_user_by_username(username or "")
    if not user:
        hash_password(password or "x")  # keep timing similar for unknown usernames
        return None
    return user if verify_password(password or "", user["password_hash"], user["salt"]) else None


def change_password(user_id: int, current: str, new: str, confirm: str) -> str | None:
    user = get_user(user_id)
    if not user or not verify_password(current or "", user["password_hash"], user["salt"]):
        return "Current password is incorrect."
    if problems := password_problems(new or ""):
        return "New password needs " + ", ".join(problems) + "."
    if new != confirm:
        return "New passwords don't match."
    pw_hash, salt = hash_password(new)
    update_user(user_id, password_hash=pw_hash, salt=salt)
    return None


# ============================================================================
# core · analytics
# ============================================================================
WEEKDAYS = ["Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun"]


# ------------------------------------------------------------ months
def month_key(d: date) -> str:
    return d.strftime("%Y-%m")


def shift_month(ym: str, n: int) -> str:
    y, m = map(int, ym.split("-"))
    idx = y * 12 + (m - 1) + n
    return f"{idx // 12:04d}-{idx % 12 + 1:02d}"


def month_bounds(ym: str) -> tuple[date, date]:
    y, m = map(int, ym.split("-"))
    return date(y, m, 1), date(y, m, calendar.monthrange(y, m)[1])


def month_label(ym: str, short: bool = False) -> str:
    y, m = map(int, ym.split("-"))
    return date(y, m, 1).strftime("%b %y" if short else "%B %Y")


def last_n_months(ym: str, n: int) -> list[str]:
    return [shift_month(ym, -i) for i in range(n - 1, -1, -1)]


def in_month(expenses: list[dict], ym: str) -> list[dict]:
    return [e for e in expenses if e["date"].startswith(ym)]


# ---------------------------------------------------------- totals
def total(expenses: list[dict]) -> float:
    return round(sum(e["amount"] for e in expenses), 2)


def _group(expenses, key) -> dict[str, float]:
    out: dict[str, float] = {}
    for e in expenses:
        k = key(e)
        out[k] = out.get(k, 0) + e["amount"]
    return {k: round(v, 2) for k, v in out.items()}


def by_category(expenses: list[dict]) -> dict[str, float]:
    """Spending per category, largest first."""
    return dict(sorted(_group(expenses, lambda e: e["category"]).items(), key=lambda kv: -kv[1]))


def by_method(expenses: list[dict]) -> dict[str, float]:
    return dict(sorted(_group(expenses, lambda e: e.get("payment_method") or "Other").items(),
                       key=lambda kv: -kv[1]))


def by_month(expenses: list[dict]) -> dict[str, float]:
    """Spending per YYYY-MM, oldest first."""
    return dict(sorted(_group(expenses, lambda e: e["date"][:7]).items()))


def by_day(expenses: list[dict]) -> dict[str, float]:
    return dict(sorted(_group(expenses, lambda e: e["date"]).items()))


def by_weekday(expenses: list[dict]) -> dict[str, float]:
    g = _group(expenses, lambda e: WEEKDAYS[date.fromisoformat(e["date"]).weekday()])
    return {d: g.get(d, 0.0) for d in WEEKDAYS}


def highest_category(expenses: list[dict]) -> tuple[str, float] | None:
    cats = by_category(expenses)
    if not cats:
        return None
    name = next(iter(cats))
    return name, cats[name]


def pct_change(current: float, previous: float) -> float | None:
    if not previous:
        return None
    return round((current - previous) / previous * 100, 1)


def days_elapsed(ym: str, today: date) -> int:
    """Days of the month that have passed (whole month if it's in the past)."""
    start, end = month_bounds(ym)
    if today < start:
        return 0
    return (min(today, end) - start).days + 1


def daily_average(expenses: list[dict], ym: str, today: date) -> float:
    days = days_elapsed(ym, today)
    return round(total(in_month(expenses, ym)) / days, 2) if days else 0.0


def projected_month_total(expenses: list[dict], ym: str, today: date) -> float:
    start, end = month_bounds(ym)
    spent = total(in_month(expenses, ym))
    days = days_elapsed(ym, today)
    if not days or today > end:
        return spent
    return round(spent / days * end.day, 2)


# ---------------------------------------------------------- budgets
def budget_status(month_expenses: list[dict], budgets: dict[str, float],
                  total_key: str = "__total__") -> list[dict]:
    """One row per budget: spent, remaining, percentage and a status label."""
    cats = by_category(month_expenses)
    rows = []
    for cat, limit in budgets.items():
        spent = total(month_expenses) if cat == total_key else cats.get(cat, 0.0)
        pct = spent / limit * 100 if limit else 0
        status = "over" if pct > 100 else "warning" if pct >= 80 else "ok"
        rows.append({"category": cat, "budget": limit, "spent": round(spent, 2),
                     "remaining": round(limit - spent, 2), "pct": round(pct, 1), "status": status})
    rows.sort(key=lambda r: (r["category"] != total_key, -r["pct"]))
    return rows


# ---------------------------------------------------------- insights
def insights(expenses: list[dict], ym: str, today: date, money) -> list[tuple[str, str]]:
    """Short, human-readable observations → list of (icon, text)."""
    out: list[tuple[str, str]] = []
    cur, prev = in_month(expenses, ym), in_month(expenses, shift_month(ym, -1))
    if not cur:
        return out
    t_cur, t_prev = total(cur), total(prev)
    change = pct_change(t_cur, t_prev)
    if change is not None:
        word = "more" if change > 0 else "less"
        out.append(("📈" if change > 0 else "📉",
                    f"You've spent {abs(change):.0f}% {word} than last month "
                    f"({money(t_cur)} vs {money(t_prev)})."))
    top = highest_category(cur)
    if top:
        share = top[1] / t_cur * 100
        out.append(("🏆", f"{top[0]} is your biggest category — {share:.0f}% of this month's spending."))
    cats_now, cats_prev = by_category(cur), by_category(prev)
    jumps = [(c, v - cats_prev.get(c, 0)) for c, v in cats_now.items() if cats_prev.get(c)]
    if jumps:
        c, diff = max(jumps, key=lambda x: x[1])
        if diff > 0:
            out.append(("⚠️", f"{c} is up by {money(diff)} compared with last month."))
    biggest = max(cur, key=lambda e: e["amount"])
    label = biggest["description"] or biggest["category"]
    out.append(("💸", f"Largest single expense: {money(biggest['amount'])} on {label}."))
    wk = by_weekday(cur)
    if any(wk.values()):
        day = max(wk, key=wk.get)
        full = calendar.day_name[WEEKDAYS.index(day)]
        out.append(("📅", f"You spend the most on {full}s."))
    return out


# ============================================================================
# core · sample_data
# ============================================================================
TEMPLATES = [
    ("Food", (80, 650), ["Lunch", "Swiggy order", "Zomato dinner", "Chai & snacks", "Cafe"], 0.9),
    ("Groceries", (150, 1200), ["BigBasket", "Vegetables", "Supermarket", "Milk & bread"], 0.35),
    ("Transport", (40, 450), ["Uber", "Ola auto", "Metro card", "Petrol", "Rapido"], 0.6),
    ("Shopping", (300, 4000), ["Amazon order", "Clothes", "Shoes", "Myntra"], 0.12),
    ("Entertainment", (150, 1200), ["Movie tickets", "Netflix", "Spotify", "Concert"], 0.1),
    ("Health", (100, 1500), ["Pharmacy", "Doctor visit", "Gym"], 0.06),
    ("Education", (200, 3000), ["Udemy course", "Books", "Stationery"], 0.05),
]
MONTHLY = [("Rent", 12000, "Monthly rent", 1), ("Bills & Utilities", 1450, "Electricity bill", 5),
           ("Bills & Utilities", 599, "Phone & internet", 8)]


def add_sample_data(user_id: int, months: int = 4, seed: int | None = None) -> int:
    rng = random.Random(seed)
    today = date.today()
    start = (today.replace(day=1) - timedelta(days=28 * (months - 1))).replace(day=1)
    count, d = 0, start
    while d <= today:
        for cat, amount, desc, day in MONTHLY:
            if d.day == day:
                add_expense(user_id, d, cat, amount, "Net Banking", desc)
                count += 1
        for cat, (lo, hi), descs, prob in TEMPLATES:
            if rng.random() < prob:
                method = rng.choice(["UPI", "UPI", "UPI", "Cash", "Credit Card", "Debit Card"])
                add_expense(user_id, d, cat, round(rng.uniform(lo, hi) / 10) * 10, method, rng.choice(descs))
                count += 1
        d += timedelta(days=1)
    return count


# ============================================================================
# ui · components
# ============================================================================
APP_NAME = "SpendWise"
APP_TAGLINE = "Know where every rupee goes."
VERSION = "2.0"
PRIMARY = "#059669"
PRIMARY_SOFT = "rgba(5, 150, 105, 0.28)"
PALETTE = ["#059669", "#3B82F6", "#F59E0B", "#EF4444", "#8B5CF6", "#EC4899",
           "#14B8A6", "#F97316", "#6366F1", "#84CC16", "#64748B", "#0EA5E9"]
STATUS_COLORS = {"ok": "#10B981", "warning": "#F59E0B", "over": "#EF4444"}
CURRENCIES = {"₹": "Indian Rupee (₹)", "$": "US Dollar ($)", "€": "Euro (€)", "£": "British Pound (£)",
              "¥": "Japanese Yen (¥)", "AED ": "UAE Dirham (AED)", "A$": "Australian Dollar (A$)",
              "C$": "Canadian Dollar (C$)"}

esc = html.escape


# ------------------------------------------------------------ formatting
def _indian_grouping(whole: str) -> str:
    if len(whole) <= 3:
        return whole
    head, tail = whole[:-3], whole[-3:]
    parts = []
    while len(head) > 2:
        parts.insert(0, head[-2:])
        head = head[:-2]
    if head:
        parts.insert(0, head)
    return ",".join(parts) + "," + tail


def money(amount: float, currency: str = "₹", decimals: int = 2) -> str:
    sign = "-" if amount < 0 else ""
    whole, _, frac = f"{abs(amount):.{decimals}f}".partition(".")
    whole = _indian_grouping(whole) if currency == "₹" else f"{int(whole):,}"
    return f"{sign}{currency}{whole}{'.' + frac if frac else ''}"


def money_fn(currency: str):
    return lambda x, d=2: money(x, currency, d)


def nice_date(iso: str) -> str:
    d = date.fromisoformat(iso)
    today = date.today()
    if d == today:
        return "Today"
    if (today - d).days == 1:
        return "Yesterday"
    return d.strftime("%d %b %Y") if d.year != today.year else d.strftime("%d %b")


def greeting() -> str:
    h = datetime.now().hour
    return "Good morning" if h < 12 else "Good afternoon" if h < 17 else "Good evening"


def category_colors(names: list[str]) -> dict[str, str]:
    return {n: PALETTE[i % len(PALETTE)] for i, n in enumerate(names)}


# ----------------------------------------------------------------- state
def flash(message: str, icon: str = "✅") -> None:
    """Queue a toast for the next rerun."""
    st.session_state["_flash"] = (message, icon)


def show_flash() -> None:
    if item := st.session_state.pop("_flash", None):
        try:
            st.toast(item[0], icon=item[1])
        except Exception:
            st.success(f"{item[1]} {item[0]}")


def current_user() -> dict:
    return st.session_state["user"]


# ------------------------------------------------------------------- CSS
def inject_css() -> None:
    st.markdown(
        """
<style>
@import url('https://fonts.googleapis.com/css2?family=Plus+Jakarta+Sans:wght@400;500;600;700;800&display=swap');

html, body, .stApp, .stApp p, .stApp li, .stApp label, .stApp input, .stApp textarea,
.stApp h1, .stApp h2, .stApp h3, .stApp h4, .stApp h5, .stApp button p,
[data-testid="stMetricValue"], [data-testid="stMetricLabel"] p {
  font-family: 'Plus Jakarta Sans', system-ui, sans-serif !important;
}
.block-container { padding-top: 2.2rem; padding-bottom: 1rem; max-width: 1240px; }
.stAppDeployButton, [data-testid="stStatusWidget"] { display: none !important; }
button[kind="primary"], button[kind="primaryFormSubmit"] {
  background: #059669 !important; border-color: #059669 !important; color: #fff !important; }
button[kind="primary"]:hover, button[kind="primaryFormSubmit"]:hover {
  background: #047857 !important; border-color: #047857 !important; }
.stTabs [aria-selected="true"] { color: #059669 !important; }
.stTabs [data-baseweb="tab-highlight"] { background-color: #059669 !important; }
h1, h2, h3 { letter-spacing: -0.02em; }

/* cards */
[data-testid="stVerticalBlockBorderWrapper"] { border-radius: 16px !important; }
[data-testid="stMetric"] { padding: 4px 2px; }
[data-testid="stMetricValue"] { font-weight: 800; font-size: 1.75rem; letter-spacing: -0.02em; }
[data-testid="stMetricLabel"] p { font-weight: 600; opacity: .7; font-size: .85rem; }

/* buttons & inputs */
.stButton > button, .stDownloadButton > button, .stFormSubmitButton > button,
[data-testid="stPageLink-NavLink"] { border-radius: 10px !important; font-weight: 600; }
.stTextInput input, .stNumberInput input, .stDateInput input,
[data-baseweb="select"] > div { border-radius: 10px !important; }

/* sidebar */
section[data-testid="stSidebar"] { border-right: 1px solid rgba(128,128,128,.15); }
section[data-testid="stSidebar"] [role="radiogroup"] { gap: .25rem; }
section[data-testid="stSidebar"] [role="radiogroup"] label { padding: .55rem .7rem; border-radius: 10px;
  width: 100%; cursor: pointer; transition: background .15s; }
section[data-testid="stSidebar"] [role="radiogroup"] label:hover { background: rgba(5,150,105,.08); }
section[data-testid="stSidebar"] [role="radiogroup"] label:has(input:checked) {
  background: rgba(5,150,105,.14); font-weight: 700; }
.sw-brand { display:flex; align-items:center; gap:.6rem; padding:.2rem 0 1rem; }
.sw-logo { width:38px; height:38px; border-radius:11px; display:grid; place-items:center;
  background: linear-gradient(135deg,#10B981,#0E7490); color:#fff; font-weight:800; font-size:1.1rem; }
.sw-brand-name { font-weight:800; font-size:1.15rem; letter-spacing:-.02em; }
.sw-brand-tag { font-size:.75rem; opacity:.6; margin-top:-2px; }
.sw-user { display:flex; align-items:center; gap:.65rem; padding:.7rem; border-radius:14px;
  background: rgba(128,128,128,.08); margin-bottom:.6rem; }
.sw-avatar { width:36px; height:36px; border-radius:50%; display:grid; place-items:center;
  background:#059669; color:#fff; font-weight:700; flex-shrink:0; }
.sw-user-name { font-weight:700; font-size:.92rem; line-height:1.1; }
.sw-user-handle { font-size:.75rem; opacity:.6; }

/* page header */
.sw-header h1 { font-size: 1.9rem; font-weight: 800; margin: 0; padding: 0; }
.sw-header p { opacity: .65; margin: .15rem 0 0; font-size: .98rem; }

/* hero (landing page) */
.sw-hero { border-radius: 24px; padding: 2.4rem 2.2rem; color: #fff; height: 100%;
  background: radial-gradient(circle at 85% 15%, rgba(255,255,255,.18), transparent 40%),
              linear-gradient(140deg, #047857 0%, #0F766E 55%, #155E75 100%); }
.sw-hero h1 { color:#fff; font-size: 2.5rem; font-weight: 800; line-height:1.1; margin:.6rem 0 .6rem; }
.sw-hero p.lead { color: rgba(255,255,255,.85); font-size: 1.05rem; margin-bottom: 1.4rem; }
.sw-pill { display:inline-block; padding:.28rem .7rem; border-radius:999px; font-size:.78rem;
  font-weight:600; background: rgba(255,255,255,.16); color:#fff; }
.sw-feature { display:flex; gap:.8rem; align-items:flex-start; margin:.85rem 0; }
.sw-feature .ico { width:36px; height:36px; border-radius:10px; background:rgba(255,255,255,.15);
  display:grid; place-items:center; flex-shrink:0; font-size:1.05rem; }
.sw-feature b { color:#fff; display:block; font-size:.95rem; }
.sw-feature span { color: rgba(255,255,255,.75); font-size:.85rem; }

/* lists */
.sw-row { display:flex; align-items:center; gap:.75rem; padding:.62rem 0;
  border-bottom: 1px solid rgba(128,128,128,.12); }
.sw-row:last-child { border-bottom: none; }
.sw-ico { width:38px; height:38px; border-radius:11px; display:grid; place-items:center;
  font-size:1.1rem; flex-shrink:0; }
.sw-main { flex:1; min-width:0; }
.sw-title { font-weight:600; font-size:.92rem; white-space:nowrap; overflow:hidden; text-overflow:ellipsis; }
.sw-sub { font-size:.78rem; opacity:.6; }
.sw-amt { font-weight:700; font-size:.95rem; white-space:nowrap; }
.sw-dot { width:10px; height:10px; border-radius:50%; flex-shrink:0; }

/* progress bars */
.sw-bar { height:9px; border-radius:99px; background: rgba(128,128,128,.15); overflow:hidden; margin:.35rem 0 .2rem; }
.sw-bar > div { height:100%; border-radius:99px; }
.sw-chip { display:inline-block; font-size:.72rem; font-weight:700; padding:.12rem .55rem; border-radius:99px; }

/* misc */
.sw-card-title { font-weight:700; font-size:1.02rem; margin-bottom:.25rem; }
.sw-card-sub { font-size:.82rem; opacity:.6; margin-top:-.2rem; margin-bottom:.5rem; }
.sw-empty { text-align:center; padding: 2.6rem 1rem; }
.sw-empty .big { font-size: 2.6rem; }
.sw-empty h3 { margin:.4rem 0 .2rem; }
.sw-empty p { opacity:.65; }
.sw-insight { display:flex; gap:.7rem; padding:.55rem 0; font-size:.92rem; }
.sw-footer { text-align:center; opacity:.5; font-size:.8rem; padding: 2.5rem 0 .5rem; }
.sw-strength { height:6px; border-radius:99px; background:rgba(128,128,128,.15); overflow:hidden; margin-top:-.4rem; }
.sw-strength > div { height:100%; border-radius:99px; transition: width .3s; }
</style>
""",
        unsafe_allow_html=True,
    )


# ------------------------------------------------------------- widgets
def page_header(title: str, subtitle: str | None = None) -> None:
    sub = f"<p>{esc(subtitle)}</p>" if subtitle else ""
    st.markdown(f'<div class="sw-header"><h1>{esc(title)}</h1>{sub}</div>', unsafe_allow_html=True)


def card_title(title: str, subtitle: str | None = None) -> None:
    sub = f'<div class="sw-card-sub">{esc(subtitle)}</div>' if subtitle else ""
    st.markdown(f'<div class="sw-card-title">{esc(title)}</div>{sub}', unsafe_allow_html=True)


def empty_state(icon: str, title: str, text: str) -> None:
    st.markdown(
        f'<div class="sw-empty"><div class="big">{icon}</div><h3>{esc(title)}</h3><p>{esc(text)}</p></div>',
        unsafe_allow_html=True,
    )


def brand() -> None:
    st.markdown(
        f'<div class="sw-brand"><div class="sw-logo">₹</div><div>'
        f'<div class="sw-brand-name">{APP_NAME}</div><div class="sw-brand-tag">Expense tracker</div>'
        f'</div></div>',
        unsafe_allow_html=True,
    )


def sidebar_user(user: dict) -> None:
    initials = "".join(p[0] for p in user["name"].split()[:2]).upper() or "?"
    st.markdown(
        f'<div class="sw-user"><div class="sw-avatar">{esc(initials)}</div><div>'
        f'<div class="sw-user-name">{esc(user["name"])}</div>'
        f'<div class="sw-user-handle">@{esc(user["username"])}</div></div></div>',
        unsafe_allow_html=True,
    )


def footer() -> None:
    st.markdown(
        f'<div class="sw-footer">© {date.today().year} {APP_NAME} · v{VERSION} · '
        f'Made with Python & Streamlit</div>',
        unsafe_allow_html=True,
    )


def progress_html(pct: float, color: str) -> str:
    width = max(0.0, min(pct, 100.0))
    return f'<div class="sw-bar"><div style="width:{width:.1f}%;background:{color}"></div></div>'


def status_chip(status: str) -> str:
    label = {"ok": "On track", "warning": "Near limit", "over": "Over budget"}[status]
    c = STATUS_COLORS[status]
    return f'<span class="sw-chip" style="background:{c}22;color:{c}">{label}</span>'


def budget_row(label: str, icon: str, row: dict, fmt) -> None:
    color = STATUS_COLORS[row["status"]]
    left = (f"{fmt(row['remaining'])} left" if row["remaining"] >= 0
            else f"{fmt(-row['remaining'])} over")
    st.markdown(
        f'<div style="margin:.55rem 0 1rem">'
        f'<div style="display:flex;justify-content:space-between;align-items:center;gap:.5rem">'
        f'<div style="font-weight:600">{icon} {esc(label)} {status_chip(row["status"])}</div>'
        f'<div style="font-size:.85rem"><b>{fmt(row["spent"])}</b>'
        f'<span style="opacity:.6"> / {fmt(row["budget"])}</span></div></div>'
        f'{progress_html(row["pct"], color)}'
        f'<div style="display:flex;justify-content:space-between;font-size:.76rem;opacity:.65">'
        f'<span>{row["pct"]:.0f}% used</span><span>{left}</span></div></div>',
        unsafe_allow_html=True,
    )


def transaction_list(rows: list[dict], icons: dict, colors: dict, fmt) -> None:
    items = []
    for e in rows:
        icon = icons.get(e["category"], "🏷️")
        color = colors.get(e["category"], "#64748B")
        title = esc(e["description"] or e["category"])
        sub = f'{esc(e["category"])} · {esc(e.get("payment_method") or "Other")} · {nice_date(e["date"])}'
        items.append(
            f'<div class="sw-row"><div class="sw-ico" style="background:{color}1f">{icon}</div>'
            f'<div class="sw-main"><div class="sw-title">{title}</div><div class="sw-sub">{sub}</div></div>'
            f'<div class="sw-amt">−{fmt(e["amount"])}</div></div>'
        )
    st.markdown("".join(items), unsafe_allow_html=True)


def breakdown_list(totals: dict[str, float], icons: dict, colors: dict, fmt, limit: int = 6) -> None:
    grand = sum(totals.values()) or 1
    items = []
    for cat, amt in list(totals.items())[:limit]:
        items.append(
            f'<div class="sw-row"><div class="sw-dot" style="background:{colors.get(cat, "#64748B")}"></div>'
            f'<div class="sw-main"><div class="sw-title">{icons.get(cat, "🏷️")} {esc(cat)}</div></div>'
            f'<div class="sw-sub" style="margin-right:.4rem">{amt / grand * 100:.0f}%</div>'
            f'<div class="sw-amt">{fmt(amt)}</div></div>'
        )
    if len(totals) > limit:
        rest = sum(list(totals.values())[limit:])
        items.append(f'<div class="sw-row"><div class="sw-dot" style="background:#94A3B8"></div>'
                     f'<div class="sw-main"><div class="sw-title">+{len(totals) - limit} more</div></div>'
                     f'<div class="sw-amt">{fmt(rest)}</div></div>')
    st.markdown("".join(items), unsafe_allow_html=True)


def stat(label: str, value, sub: str | None = None) -> None:
    """A metric with a plain caption underneath (no up/down arrow)."""
    st.metric(label, value)
    st.caption(sub if sub else "\u00a0")


def password_meter(score: int, label: str) -> None:
    if not label:
        return
    color = ["#EF4444", "#EF4444", "#F59E0B", "#10B981", "#059669"][score]
    st.markdown(
        f'<div class="sw-strength"><div style="width:{(score + 1) * 20}%;background:{color}"></div></div>'
        f'<div style="font-size:.75rem;color:{color};margin:.2rem 0 .6rem;font-weight:600">{label}</div>',
        unsafe_allow_html=True,
    )


# --------------------------------------------------------------- charts
def _show(chart, height: int) -> None:
    st.altair_chart(chart.properties(height=height).configure_view(strokeWidth=0)
                    .configure_axis(grid=False, domain=False, ticks=False, labelPadding=8),
                    use_container_width=True)


def donut_chart(totals: dict[str, float], colors: dict, center_text: str, height: int = 260) -> None:
    if alt is None:
        return st.bar_chart(pd.Series(totals, name="Amount"))
    df = pd.DataFrame({"Category": list(totals), "Amount": list(totals.values())})
    domain = list(totals)
    arc = alt.Chart(df).mark_arc(innerRadius=78, outerRadius=118, cornerRadius=5, padAngle=0.015).encode(
        theta=alt.Theta("Amount:Q", stack=True),
        color=alt.Color("Category:N", legend=None,
                        scale=alt.Scale(domain=domain, range=[colors.get(c, "#64748B") for c in domain])),
        order=alt.Order("Amount:Q", sort="descending"),
        tooltip=["Category:N", alt.Tooltip("Amount:Q", format=",.2f")],
    )
    text = alt.Chart(pd.DataFrame({"t": [center_text], "s": ["total"]}))
    big = text.mark_text(fontSize=19, fontWeight="bold", dy=-7).encode(text="t:N")
    small = text.mark_text(fontSize=12, opacity=0.6, dy=14).encode(text="s:N")
    _show(alt.layer(arc, big, small), height)


def month_bar_chart(series: dict[str, float], highlight: str | None, labels: dict[str, str],
                    height: int = 260) -> None:
    if alt is None:
        return st.bar_chart(pd.Series({labels[m]: v for m, v in series.items()}, name="Amount"))
    df = pd.DataFrame({"Month": list(series), "Amount": list(series.values())})
    df["Label"] = df["Month"].map(labels)
    color = (alt.condition(alt.datum.Month == highlight, alt.value(PRIMARY), alt.value(PRIMARY_SOFT))
             if highlight else alt.value(PRIMARY))
    chart = alt.Chart(df).mark_bar(cornerRadiusTopLeft=7, cornerRadiusTopRight=7, size=30).encode(
        x=alt.X("Label:N", sort=list(df["Label"]), title=None, axis=alt.Axis(labelAngle=0)),
        y=alt.Y("Amount:Q", title=None, axis=alt.Axis(format="~s", tickCount=4, grid=True,
                                                     gridOpacity=0.15)),
        color=color,
        tooltip=[alt.Tooltip("Label:N", title="Month"), alt.Tooltip("Amount:Q", format=",.2f")],
    )
    _show(chart, height)


def daily_area_chart(daily: dict[str, float], start: date, end: date, height: int = 240) -> None:
    if alt is None:
        days = pd.date_range(start, end, freq="D")
        return st.area_chart(pd.Series([daily.get(d.date().isoformat(), 0.0) for d in days], index=days,
                                       name="Amount"))
    days = pd.date_range(start, end, freq="D")
    df = pd.DataFrame({"Date": days})
    df["Amount"] = [daily.get(d.date().isoformat(), 0.0) for d in days]
    chart = alt.Chart(df).mark_area(
        line={"color": PRIMARY, "strokeWidth": 2.5},
        interpolate="monotone",
        color=alt.Gradient(gradient="linear", x1=1, x2=1, y1=1, y2=0,
                           stops=[alt.GradientStop(color="rgba(5,150,105,0.02)", offset=0),
                                  alt.GradientStop(color="rgba(5,150,105,0.35)", offset=1)]),
    ).encode(
        x=alt.X("Date:T", title=None, axis=alt.Axis(format="%d %b", tickCount=6)),
        y=alt.Y("Amount:Q", title=None, axis=alt.Axis(format="~s", tickCount=4, grid=True,
                                                     gridOpacity=0.15)),
        tooltip=[alt.Tooltip("Date:T", format="%a, %d %b"), alt.Tooltip("Amount:Q", format=",.2f")],
    )
    _show(chart, height)


def stacked_month_chart(expenses: list[dict], months: list[str], labels: dict[str, str],
                        colors: dict, height: int = 320) -> None:
    if alt is None:
        df = pd.DataFrame([{"Month": labels[e["date"][:7]], "Category": e["category"], "Amount": e["amount"]}
                           for e in expenses if e["date"][:7] in months])
        return st.bar_chart(df.pivot_table(index="Month", columns="Category", values="Amount", aggfunc="sum")
                            .reindex([labels[m] for m in months]).fillna(0))
    rows = [{"Month": e["date"][:7], "Category": e["category"], "Amount": e["amount"]}
            for e in expenses if e["date"][:7] in months]
    df = pd.DataFrame(rows, columns=["Month", "Category", "Amount"])
    df = df.groupby(["Month", "Category"], as_index=False)["Amount"].sum()
    df["Label"] = df["Month"].map(labels)
    domain = sorted(df["Category"].unique(), key=lambda c: list(colors).index(c) if c in colors else 99)
    chart = alt.Chart(df).mark_bar(size=30).encode(
        x=alt.X("Label:N", sort=[labels[m] for m in months], title=None, axis=alt.Axis(labelAngle=0)),
        y=alt.Y("sum(Amount):Q", title=None, axis=alt.Axis(format="~s", tickCount=4, grid=True,
                                                          gridOpacity=0.15)),
        color=alt.Color("Category:N", scale=alt.Scale(domain=domain,
                                                      range=[colors.get(c, "#64748B") for c in domain]),
                        legend=alt.Legend(orient="bottom", title=None, columns=4, symbolType="circle")),
        tooltip=[alt.Tooltip("Label:N", title="Month"), "Category:N",
                 alt.Tooltip("sum(Amount):Q", title="Amount", format=",.2f")],
    )
    _show(chart, height)


def hbar_chart(series: dict[str, float], color: str = PRIMARY, height: int | None = None) -> None:
    if alt is None:
        return st.bar_chart(pd.Series(series, name="Amount"))
    df = pd.DataFrame({"Name": list(series), "Amount": list(series.values())})
    chart = alt.Chart(df).mark_bar(cornerRadiusTopRight=6, cornerRadiusBottomRight=6, size=18,
                                   color=color).encode(
        y=alt.Y("Name:N", sort=list(series), title=None),
        x=alt.X("Amount:Q", title=None, axis=alt.Axis(format="~s", tickCount=4, grid=True,
                                                     gridOpacity=0.15)),
        tooltip=["Name:N", alt.Tooltip("Amount:Q", format=",.2f")],
    )
    _show(chart, height or max(140, 36 * len(series)))


def column_chart(series: dict[str, float], color: str = PRIMARY, height: int = 240) -> None:
    if alt is None:
        return st.bar_chart(pd.Series(series, name="Amount"))
    df = pd.DataFrame({"Name": list(series), "Amount": list(series.values())})
    chart = alt.Chart(df).mark_bar(cornerRadiusTopLeft=6, cornerRadiusTopRight=6, size=26,
                                   color=color).encode(
        x=alt.X("Name:N", sort=list(series), title=None, axis=alt.Axis(labelAngle=0)),
        y=alt.Y("Amount:Q", title=None, axis=alt.Axis(format="~s", tickCount=4, grid=True,
                                                     gridOpacity=0.15)),
        tooltip=["Name:N", alt.Tooltip("Amount:Q", format=",.2f")],
    )
    _show(chart, height)


# ============================================================================
# ui · nav
# ============================================================================
def go(key: str) -> None:
    """Switch to another page."""
    st.session_state["page"] = key
    st.rerun()


def nav_button(key: str, label: str, target=None) -> None:
    if (target or st).button(label, key=f"nav_{key}_{label}", use_container_width=True):
        go(key)


# ============================================================================
# views · auth_page
# ============================================================================
MAX_ATTEMPTS = 5
LOCKOUT_SECONDS = 60

FEATURES = [
    ("✍️", "Record in seconds", "Log daily expenses with category, payment method and notes."),
    ("📊", "See the big picture", "Totals, monthly trends and your highest-spending category."),
    ("🎯", "Stay on budget", "Monthly budgets with alerts before you overspend."),
    ("🔒", "Private & saved", "Your own account, encrypted passwords, CSV backup any time."),
]


def _start_session(user: dict, remember: bool) -> None:
    st.session_state["user_id"] = user["id"]
    if remember:
        token = create_session(user["id"])
        st.session_state["token"] = token
        qp_set("session", token)
    st.session_state["_flash"] = (f"Welcome, {user['name'].split()[0]}!", "👋")
    st.rerun()


def page_welcome() -> None:
    left, right = st.columns([1.15, 1], gap="large")

    with left:
        feats = "".join(
            f'<div class="sw-feature"><div class="ico">{i}</div><div><b>{t}</b><span>{d}</span></div></div>'
            for i, t, d in FEATURES
        )
        st.markdown(
            f'<div class="sw-hero"><span class="sw-pill">💰 {APP_NAME} · Personal finance</span>'
            f'<h1>{APP_TAGLINE}</h1>'
            f'<p class="lead">A simple, beautiful expense tracker. Record spending, understand your '
            f'habits and save more every month.</p>{feats}</div>',
            unsafe_allow_html=True,
        )

    with right:
        st.write("")
        with st.container(border=True):
            login_tab, signup_tab = st.tabs(["Log in", "Create account"])

            with login_tab:
                locked_until = st.session_state.get("lock_until", 0)
                with st.form("login_form"):
                    st.markdown("#### Welcome back")
                    username = st.text_input("Username", placeholder="your_username")
                    password = st.text_input("Password", type="password", placeholder="••••••••")
                    remember = st.checkbox("Keep me signed in", value=True)
                    submitted = st.form_submit_button("Log in", type="primary", use_container_width=True)
                if submitted:
                    if time.time() < locked_until:
                        st.error(f"Too many attempts. Try again in {int(locked_until - time.time())}s.")
                    elif not username or not password:
                        st.warning("Enter your username and password.")
                    elif user := log_in(username, password):
                        st.session_state.pop("attempts", None)
                        _start_session(user, remember)
                    else:
                        tries = st.session_state.get("attempts", 0) + 1
                        st.session_state["attempts"] = tries
                        if tries >= MAX_ATTEMPTS:
                            st.session_state["lock_until"] = time.time() + LOCKOUT_SECONDS
                            st.session_state["attempts"] = 0
                            st.error(f"Too many failed attempts. Locked for {LOCKOUT_SECONDS} seconds.")
                        else:
                            st.error(f"Wrong username or password. {MAX_ATTEMPTS - tries} attempt(s) left.")
                st.caption("Forgot your password? Ask the app admin to reset it — there's no email "
                           "recovery in this version.")

            with signup_tab:
                st.markdown("#### Create your free account")
                name = st.text_input("Full name", placeholder="Aarav Sharma", key="su_name")
                new_user = st.text_input("Username", placeholder="aarav_s", key="su_user",
                                         help="3–20 characters: letters, numbers or underscore.")
                new_pw = st.text_input("Password", type="password", key="su_pw",
                                       help="At least 8 characters with a letter and a number.")
                password_meter(*password_strength(new_pw))
                confirm = st.text_input("Confirm password", type="password", key="su_confirm")
                agree = st.checkbox("I agree to keep my login details safe", key="su_agree")
                if st.button("Create account", type="primary", use_container_width=True,
                             disabled=not agree):
                    user, err = sign_up(new_user, name, new_pw, confirm)
                    if err:
                        st.error(err)
                    else:
                        _start_session(user, remember=True)


# ============================================================================
# views · dashboard
# ============================================================================
def page_dashboard() -> None:
    user = current_user()
    uid, fmt = user["id"], money_fn(user["currency"])
    today = date.today()
    expenses = get_expenses(uid)
    icons = get_categories(uid)
    colors = category_colors(list(icons))

    head, action = st.columns([3, 1], vertical_alignment="bottom")
    with head:
        page_header(f"{greeting()}, {user['name'].split()[0]} 👋",
                       today.strftime("Here's your spending overview · %A, %d %B %Y"))
    with action:
        nav_button("add", "➕ Add expense")

    if not expenses:
        with st.container(border=True):
            empty_state("🧾", "No expenses yet",
                           "Add your first expense, or load sample data from Settings → Data to explore.")
            c = st.columns([1, 1, 1])[1]
            nav_button("add", "➕ Add your first expense", c)
        return

    this_month = month_key(today)
    months = sorted({e["date"][:7] for e in expenses} | {this_month}, reverse=True)
    ym = st.selectbox("Month", months, format_func=month_label, label_visibility="collapsed",
                      key="dash_month")
    month_rows = in_month(expenses, ym)
    prev_rows = in_month(expenses, shift_month(ym, -1))
    spent, prev_spent = total(month_rows), total(prev_rows)
    change = pct_change(spent, prev_spent)
    top = highest_category(month_rows)

    # ---------------------------------------------------------------- KPIs
    k = st.columns(4)
    with k[0].container(border=True):
        st.metric(f"Spent in {month_label(ym, short=True)}", fmt(spent, 0),
                  f"{change:+.1f}% vs last month" if change is not None else None, delta_color="inverse")
        if change is None:
            st.caption("No data for last month")
    with k[1].container(border=True):
        stat("All-time total", fmt(total(expenses), 0), f"{len(expenses)} expenses recorded")
    with k[2].container(border=True):
        stat("Daily average", fmt(daily_average(expenses, ym, today), 0),
                f"{len(month_rows)} expenses this month")
    with k[3].container(border=True):
        stat("Top category", f"{icons.get(top[0], '🏷️')} {top[0]}" if top else "—",
                f"{fmt(top[1], 0)} spent" if top else None)

    # -------------------------------------------------------------- budget
    budgets = get_budgets(uid)
    if TOTAL_BUDGET in budgets:
        row = budget_status(month_rows, {TOTAL_BUDGET: budgets[TOTAL_BUDGET]})[0]
        with st.container(border=True):
            budget_row("Monthly budget", "🎯", row, fmt)
            if ym == this_month and row["status"] != "over":
                proj = projected_month_total(expenses, ym, today)
                if proj > row["budget"]:
                    st.caption(f"⚠️ At this pace you'll spend about {fmt(proj, 0)} this month — "
                               f"{fmt(proj - row['budget'], 0)} over budget.")

    # -------------------------------------------------------------- charts
    left, right = st.columns([1, 1.25])
    with left, st.container(border=True):
        card_title("Spending by category", month_label(ym))
        if month_rows:
            cats = by_category(month_rows)
            donut_chart(cats, colors, fmt(spent, 0))
            breakdown_list(cats, icons, colors, fmt, limit=5)
        else:
            empty_state("🌱", "Nothing spent", "No expenses recorded for this month.")
    with right:
        with st.container(border=True):
            card_title("Monthly trend", "Last 6 months")
            last6 = last_n_months(ym, 6)
            monthly = by_month(expenses)
            month_bar_chart({m: monthly.get(m, 0.0) for m in last6}, ym,
                               {m: month_label(m, short=True) for m in last6}, height=230)
        with st.container(border=True):
            card_title("Daily spending", month_label(ym))
            start, end = month_bounds(ym)
            daily_area_chart(by_day(month_rows), start, min(end, today) if ym == this_month else end,
                                height=190)

    # ------------------------------------------------ recent & insights
    left, right = st.columns([1.25, 1])
    with left, st.container(border=True):
        c1, c2 = st.columns([2, 1], vertical_alignment="center")
        c1.markdown('<div class="sw-card-title">Recent transactions</div>', unsafe_allow_html=True)
        nav_button("transactions", "View all →", c2)
        transaction_list(expenses[:6], icons, colors, fmt)
    with right, st.container(border=True):
        card_title("Insights", "Smart observations about this month")
        notes = insights(expenses, ym, today, lambda x: fmt(x, 0))
        if notes:
            st.markdown("".join(f'<div class="sw-insight"><span>{i}</span><span>{esc(t)}</span></div>'
                                for i, t in notes), unsafe_allow_html=True)
        else:
            st.caption("Add a few expenses this month to see insights.")


# ============================================================================
# views · add_expense
# ============================================================================
def page_add() -> None:
    user = current_user()
    uid, fmt = user["id"], money_fn(user["currency"])
    icons = get_categories(uid)
    colors = category_colors(list(icons))
    today = date.today()

    page_header("Add expense", "Record what you spent — it's saved instantly.")
    st.write("")

    form_col, side_col = st.columns([1.6, 1], gap="large")
    with form_col, st.container(border=True):
        with st.form("add_expense", clear_on_submit=True, border=False):
            amount = st.number_input(f"Amount ({user['currency'].strip()})", min_value=0.0, step=50.0,
                                     format="%.2f", value=0.0)
            c1, c2 = st.columns(2)
            exp_date = c1.date_input("Date", value=today, max_value=today, format="DD/MM/YYYY")
            category = c2.selectbox("Category", list(icons),
                                    format_func=lambda c: f"{icons[c]}  {c}")
            method = st.radio("Payment method", PAYMENT_METHODS, horizontal=True)
            desc = st.text_input("Description", placeholder="e.g. Dinner with friends", max_chars=200)
            b1, b2 = st.columns(2)
            save = b1.form_submit_button("Save expense", type="primary", use_container_width=True)
            save_more = b2.form_submit_button("Save & add another", use_container_width=True)

        if save or save_more:
            try:
                if not amount:
                    raise ValueError("Please enter an amount.")
                add_expense(uid, exp_date, category, amount, method or "Other", desc)
                flash(f"Saved {fmt(amount)} · {category}")
                if save:
                    go("dashboard")
                st.rerun()
            except ValueError as e:
                st.error(str(e))

    with side_col:
        month_rows = in_month(get_expenses(uid), month_key(today))
        today_rows = [e for e in month_rows if e["date"] == today.isoformat()]
        with st.container(border=True):
            c1, c2 = st.columns(2)
            c1.metric("Today", fmt(total(today_rows), 0))
            c2.metric("This month", fmt(total(month_rows), 0))
        with st.container(border=True):
            card_title("Added today")
            if today_rows:
                transaction_list(today_rows[:5], icons, colors, fmt)
            else:
                st.caption("Nothing yet today. 🌤️")
        with st.container(border=True):
            card_title("💡 Tips")
            st.caption("• Record expenses the same day so nothing slips.\n\n"
                       "• Add a custom category in **Settings → Categories**.\n\n"
                       "• Set a monthly budget in **Budgets** to get alerts.")


# ============================================================================
# views · transactions
# ============================================================================
PRESETS = ["All time", "This month", "Last month", "Last 7 days", "Last 30 days", "This year", "Custom"]


def _preset_range(preset: str, today: date):
    ym = month_key(today)
    if preset == "This month":
        return month_bounds(ym)
    if preset == "Last month":
        return month_bounds(shift_month(ym, -1))
    if preset == "Last 7 days":
        return today - timedelta(days=6), today
    if preset == "Last 30 days":
        return today - timedelta(days=29), today
    if preset == "This year":
        return date(today.year, 1, 1), today
    return None, None


def edit_dialog(uid: int, exp: dict, icons: dict, currency: str) -> None:
    st.markdown("#### ✏️ Edit expense")
    with st.form("edit_expense", border=False):
        amount = st.number_input(f"Amount ({currency.strip()})", min_value=0.01, step=50.0,
                                 value=float(exp["amount"]), format="%.2f")
        c1, c2 = st.columns(2)
        d = c1.date_input("Date", value=date.fromisoformat(exp["date"]), max_value=date.today(),
                          format="DD/MM/YYYY")
        cats = list(icons)
        cat = c2.selectbox("Category", cats, index=cats.index(exp["category"]) if exp["category"] in cats else 0,
                           format_func=lambda c: f"{icons[c]}  {c}")
        methods = PAYMENT_METHODS
        current = exp.get("payment_method") or "Other"
        method = st.selectbox("Payment method", methods,
                              index=methods.index(current) if current in methods else len(methods) - 1)
        desc = st.text_input("Description", value=exp.get("description") or "", max_chars=200)
        s1, s2 = st.columns(2)
        save = s1.form_submit_button("Save changes", type="primary", use_container_width=True)
        cancel = s2.form_submit_button("Cancel", use_container_width=True)
    if cancel:
        st.session_state.pop("tx_action", None)
        st.rerun()
    if save:
        try:
            update_expense(uid, exp["id"], d, cat, amount, method, desc)
            st.session_state.pop("tx_action", None)
            flash("Expense updated")
            st.rerun()
        except ValueError as e:
            st.error(str(e))


def delete_dialog(uid: int, exp: dict, fmt) -> None:
    st.markdown("#### 🗑️ Delete this expense?")
    st.write(f"**{fmt(exp['amount'])}** · {exp['category']} · {nice_date(exp['date'])}")
    if exp.get("description"):
        st.caption(exp["description"])
    st.warning("This can't be undone.")
    c1, c2 = st.columns(2)
    if c1.button("Cancel", key="del_cancel", use_container_width=True):
        st.session_state.pop("tx_action", None)
        st.rerun()
    if c2.button("Yes, delete", key="del_confirm", type="primary", use_container_width=True):
        delete_expense(uid, exp["id"])
        st.session_state.pop("tx_action", None)
        flash("Expense deleted", "🗑️")
        st.rerun()


def page_transactions() -> None:
    user = current_user()
    uid, cur = user["id"], user["currency"]
    fmt = money_fn(cur)
    icons = get_categories(uid)
    today = date.today()

    head, action = st.columns([3, 1], vertical_alignment="bottom")
    with head:
        page_header("Transactions", "Search, filter, edit and export your expense records.")
    with action:
        nav_button("add", "➕ Add expense")

    if not get_expenses(uid):
        with st.container(border=True):
            empty_state("📭", "No transactions yet", "Expenses you add will appear here.")
        return

    # ------------------------------------------------------------ filters
    with st.container(border=True):
        c1, c2, c3 = st.columns([2, 1.2, 1.2])
        search = c1.text_input("Search", placeholder="Search description or category…",
                               label_visibility="collapsed")
        preset = c2.selectbox("Period", PRESETS, index=1, label_visibility="collapsed")
        sort = c3.selectbox("Sort", ["Newest first", "Oldest first", "Highest amount", "Lowest amount"],
                            label_visibility="collapsed")
        start, end = _preset_range(preset, today)
        with st.expander("More filters"):
            f1, f2, f3 = st.columns([1.2, 1.2, 1])
            if preset == "Custom":
                rng = f1.date_input("Date range", value=(today - timedelta(days=30), today),
                                    max_value=today, format="DD/MM/YYYY")
                if isinstance(rng, (tuple, list)) and rng:
                    start, end = rng[0], rng[-1]
            cats = f2.multiselect("Categories", list(icons), format_func=lambda c: f"{icons[c]} {c}")
            methods = f3.multiselect("Payment methods", PAYMENT_METHODS)
            a1, a2 = st.columns(2)
            min_amt = a1.number_input("Min amount (0 = any)", min_value=0.0, value=0.0, step=100.0)
            max_amt = a2.number_input("Max amount (0 = any)", min_value=0.0, value=0.0, step=100.0)

    rows = get_expenses(uid, start, end, cats or None, methods or None, search or None,
                        min_amt or None, max_amt or None)
    key, reverse = {"Newest first": ("date", True), "Oldest first": ("date", False),
                    "Highest amount": ("amount", True), "Lowest amount": ("amount", False)}[sort]
    rows.sort(key=lambda e: (e[key], e["id"]), reverse=reverse)

    # ------------------------------------------------------------ summary
    m = st.columns(4)
    for col, (label, value) in zip(m, [
        ("Total", fmt(total(rows))),
        ("Transactions", f"{len(rows)}"),
        ("Average", fmt(total(rows) / len(rows)) if rows else fmt(0)),
        ("Largest", fmt(max((e["amount"] for e in rows), default=0))),
    ]):
        with col.container(border=True):
            st.metric(label, value)

    if not rows:
        with st.container(border=True):
            empty_state("🔍", "No matches", "Try a different search or clear some filters.")
        return

    # -------------------------------------------------------------- table
    df = pd.DataFrame(rows)
    df["Date"] = pd.to_datetime(df["date"])
    df["Category"] = df["category"].map(lambda c: f"{icons.get(c, '🏷️')} {c}")
    df = df.rename(columns={"description": "Description", "payment_method": "Payment",
                            "amount": "Amount"})
    with st.container(border=True):
        st.dataframe(
            df[["Date", "Category", "Description", "Payment", "Amount"]],
            hide_index=True, use_container_width=True, height=min(42 + 35 * len(df), 520),
            column_config={
                "Date": st.column_config.DateColumn(format="DD MMM YYYY", width="small"),
                "Amount": st.column_config.NumberColumn(format=f"{cur}%.2f", width="small"),
                "Description": st.column_config.TextColumn(width="large"),
            },
        )
        st.download_button("⬇️ Export these as CSV", export_csv(rows), file_name=f"expenses_{today}.csv",
                           mime="text/csv")

    with st.container(border=True):
        card_title("Edit or delete an expense")
        by_id = {e["id"]: e for e in rows}
        pick = st.selectbox("Choose an expense", list(by_id),
                            format_func=lambda i: f"{nice_date(by_id[i]['date'])} · {by_id[i]['category']} · "
                                                  f"{fmt(by_id[i]['amount'])} · {by_id[i]['description'] or '—'}")
        b1, b2 = st.columns(2)
        if b1.button("✏️ Edit", use_container_width=True):
            st.session_state["tx_action"] = ("edit", pick)
        if b2.button("🗑️ Delete", use_container_width=True):
            st.session_state["tx_action"] = ("delete", pick)
        action = st.session_state.get("tx_action")
        if action and action[1] in by_id:
            exp = by_id[action[1]]
            if action[0] == "edit":
                edit_dialog(uid, exp, icons, cur)
            else:
                delete_dialog(uid, exp, fmt)


# ============================================================================
# views · budgets
# ============================================================================
def page_budgets() -> None:
    user = current_user()
    uid, cur = user["id"], user["currency"]
    fmt = money_fn(cur)
    icons = get_categories(uid)
    today = date.today()
    ym = month_key(today)
    month_rows = in_month(get_expenses(uid), ym)
    budgets = get_budgets(uid)

    page_header("Budgets", f"Set monthly limits and track them · {month_label(ym)}")
    st.write("")

    status_col, edit_col = st.columns([1.4, 1], gap="large")

    with edit_col, st.container(border=True):
        card_title("Set your budgets", "Leave blank or 0 to remove a budget.")
        with st.form("budgets_form", border=False):
            total_budget = st.number_input("🎯 Overall monthly budget", min_value=0.0, step=1000.0,
                                           value=float(budgets.get(TOTAL_BUDGET, 0.0)))
            table = pd.DataFrame({
                "Category": [f"{icons[c]} {c}" for c in icons],
                "Budget": pd.Series([budgets.get(c, float("nan")) for c in icons], dtype="float64"),
            })
            edited = st.data_editor(
                table, hide_index=True, use_container_width=True, disabled=["Category"],
                column_config={"Budget": st.column_config.NumberColumn(
                    f"Monthly limit ({cur.strip()})", min_value=0, step=500, format="%.0f")},
                key="budget_editor",
            )
            if st.form_submit_button("Save budgets", type="primary", use_container_width=True):
                set_budget(uid, TOTAL_BUDGET, total_budget)
                for cat, val in zip(icons, edited["Budget"]):
                    set_budget(uid, cat, None if pd.isna(val) else val)
                flash("Budgets saved")
                st.rerun()

    with status_col:
        if not budgets:
            with st.container(border=True):
                empty_state("🎯", "No budgets yet",
                               "Set an overall or per-category budget to start tracking.")
            return

        rows = budget_status(month_rows, budgets, TOTAL_BUDGET)
        over = [r for r in rows if r["status"] == "over"]
        near = [r for r in rows if r["status"] == "warning"]
        if over:
            st.error(f"Over budget in: {', '.join(r['category'].replace(TOTAL_BUDGET, 'Overall') for r in over)}")
        elif near:
            st.warning(f"Close to the limit in: "
                       f"{', '.join(r['category'].replace(TOTAL_BUDGET, 'Overall') for r in near)}")

        overall = next((r for r in rows if r["category"] == TOTAL_BUDGET), None)
        if overall:
            start, end = month_bounds(ym)
            days_left = (end - today).days + 1
            proj = projected_month_total(month_rows, ym, today)
            with st.container(border=True):
                budget_row("Overall", "🎯", overall, fmt)
                c = st.columns(3)
                c[0].metric("Days left", days_left)
                c[1].metric("Can spend / day",
                            fmt(max(overall["remaining"], 0) / days_left, 0) if days_left else "—")
                with c[2]:
                    stat("Projected month-end", fmt(proj, 0),
                            "⚠️ Over budget at this pace" if proj > overall["budget"] else "✅ Within budget")

        cat_rows = [r for r in rows if r["category"] != TOTAL_BUDGET]
        if cat_rows:
            with st.container(border=True):
                card_title("By category")
                for r in cat_rows:
                    budget_row(r["category"], icons.get(r["category"], "🏷️"), r, fmt)

        unbudgeted = {c: v for c, v in by_category(month_rows).items() if c not in budgets}
        if unbudgeted:
            with st.container(border=True):
                card_title("Spending without a budget", "Consider setting limits for these.")
                breakdown_list(unbudgeted, icons, category_colors(list(icons)), fmt)


# ============================================================================
# views · reports
# ============================================================================
PERIODS = {"Last 3 months": 3, "Last 6 months": 6, "Last 12 months": 12, "This year": None, "All time": 0}


def page_reports() -> None:
    user = current_user()
    uid, cur = user["id"], user["currency"]
    fmt = money_fn(cur)
    icons = get_categories(uid)
    colors = category_colors(list(icons))
    today = date.today()
    this_month = month_key(today)
    expenses = get_expenses(uid)

    head, sel = st.columns([3, 1], vertical_alignment="bottom")
    with head:
        page_header("Reports", "Understand your spending patterns over time.")
    period = sel.selectbox("Period", list(PERIODS), index=1, label_visibility="collapsed")

    if not expenses:
        with st.container(border=True):
            empty_state("📊", "No data to report", "Reports appear once you've added expenses.")
        return

    n = PERIODS[period]
    if n:
        months = last_n_months(this_month, n)
    elif n is None:
        months = [f"{today.year}-{m:02d}" for m in range(1, today.month + 1)]
    else:
        first = min(e["date"][:7] for e in expenses)
        months, m = [], first
        while m <= this_month:
            months.append(m)
            m = shift_month(m, 1)
    rows = [e for e in expenses if e["date"][:7] in months]
    labels = {m: month_label(m, short=True) for m in months}
    monthly = by_month(rows)
    top = highest_category(rows)
    best_month = max(monthly, key=monthly.get) if monthly else None

    k = st.columns(4)
    for col, (label, value, sub) in zip(k, [
        ("Total spent", fmt(total(rows), 0), f"{len(rows)} expenses"),
        ("Monthly average", fmt(total(rows) / len(months), 0), f"over {len(months)} months"),
        ("Highest category", f"{icons.get(top[0], '🏷️')} {top[0]}" if top else "—",
         f"{fmt(top[1], 0)} spent" if top else None),
        ("Most expensive month", month_label(best_month, short=True) if best_month else "—",
         f"{fmt(monthly[best_month], 0)} spent" if best_month else None),
    ]):
        with col.container(border=True):
            stat(label, value, sub)

    if not rows:
        with st.container(border=True):
            empty_state("🗓️", "No expenses in this period", "Try a longer period.")
        return

    with st.container(border=True):
        card_title("Monthly spending by category", period)
        stacked_month_chart(rows, months, labels, colors)

    c1, c2 = st.columns(2)
    with c1, st.container(border=True):
        card_title("Category totals", period)
        hbar_chart(by_category(rows))
    with c2:
        with st.container(border=True):
            card_title("Payment methods")
            hbar_chart(by_method(rows), color="#3B82F6")
        with st.container(border=True):
            card_title("Spending by weekday")
            column_chart(by_weekday(rows), color="#8B5CF6", height=200)

    # month-over-month comparison
    with st.container(border=True):
        prev_ym = shift_month(this_month, -1)
        card_title("This month vs last month",
                      f"{month_label(this_month)} compared with {month_label(prev_ym)}")
        now_c = by_category(in_month(expenses, this_month))
        prev_c = by_category(in_month(expenses, prev_ym))
        cats = sorted(set(now_c) | set(prev_c), key=lambda c: -(now_c.get(c, 0) + prev_c.get(c, 0)))
        if cats:
            comp = pd.DataFrame({
                "Category": [f"{icons.get(c, '🏷️')} {c}" for c in cats],
                "Last month": [prev_c.get(c, 0.0) for c in cats],
                "This month": [now_c.get(c, 0.0) for c in cats],
            })
            comp["Change"] = comp["This month"] - comp["Last month"]
            comp["Change %"] = [pct_change(t, l) for t, l in zip(comp["This month"], comp["Last month"])]
            money_col = st.column_config.NumberColumn(format=f"{cur}%.0f")
            st.dataframe(comp, hide_index=True, use_container_width=True, column_config={
                "Last month": money_col, "This month": money_col,
                "Change": st.column_config.NumberColumn(format=f"%+.0f"),
                "Change %": st.column_config.NumberColumn(format="%+.1f%%"),
            })
        else:
            st.caption("No spending in either month yet.")

    with st.container(border=True):
        card_title("Top 10 largest expenses", period)
        top10 = sorted(rows, key=lambda e: -e["amount"])[:10]
        transaction_list(top10, icons, colors, fmt)


# ============================================================================
# views · settings
# ============================================================================
def _logout_everywhere() -> None:
    st.session_state.clear()
    qp_clear()
    st.rerun()


def page_settings() -> None:
    user = current_user()
    uid = user["id"]
    page_header("Settings", "Manage your profile, categories, data and security.")
    st.write("")

    profile, categories, data, security = st.tabs(
        ["👤 Profile", "🏷️ Categories", "💾 Data", "🔒 Security"])

    # ------------------------------------------------------------ profile
    with profile, st.container(border=True):
        with st.form("profile_form", border=False):
            name = st.text_input("Display name", value=user["name"], max_chars=40)
            st.text_input("Username", value=user["username"], disabled=True,
                          help="Usernames can't be changed.")
            codes = list(CURRENCIES)
            currency = st.selectbox("Currency", codes, format_func=CURRENCIES.get,
                                    index=codes.index(user["currency"]) if user["currency"] in codes else 0)
            st.caption(f"Member since {user['created_at'][:10]}")
            if st.form_submit_button("Save profile", type="primary"):
                if not name.strip():
                    st.error("Name can't be empty.")
                else:
                    update_user(uid, name=name.strip(), currency=currency)
                    flash("Profile updated")
                    st.rerun()

    # --------------------------------------------------------- categories
    with categories:
        c1, c2 = st.columns([1, 1], gap="large")
        with c1, st.container(border=True):
            card_title("Add a category")
            with st.form("cat_form", clear_on_submit=True, border=False):
                a, b = st.columns([1, 3])
                icon = a.text_input("Emoji", value="🏷️", max_chars=4)
                name = b.text_input("Name", placeholder="e.g. Pets", max_chars=30)
                if st.form_submit_button("Add category", type="primary"):
                    try:
                        add_category(uid, name, icon)
                        flash(f"Added {name.strip()}")
                        st.rerun()
                    except ValueError as e:
                        st.error(str(e))
        with c2, st.container(border=True):
            card_title("Your categories")
            custom = get_custom_categories(uid)
            if custom:
                for cname, cicon in custom.items():
                    x, y = st.columns([4, 1], vertical_alignment="center")
                    x.write(f"{cicon} {cname}")
                    if y.button("Remove", key=f"del_cat_{cname}", type="secondary"):
                        delete_category(uid, cname)
                        flash(f"Removed {cname}", "🗑️")
                        st.rerun()
                st.caption("Removing a category keeps the expenses already recorded under it.")
            else:
                st.caption("No custom categories yet.")
            st.markdown("**Built-in:** " + " · ".join(f"{i} {c}" for c, i in DEFAULT_CATEGORIES.items()))

    # --------------------------------------------------------------- data
    with data:
        expenses = get_expenses(uid)
        c1, c2 = st.columns(2, gap="large")
        with c1, st.container(border=True):
            card_title("Export (save)", f"{len(expenses)} expenses stored in your account")
            st.download_button("Download all expenses (CSV)", export_csv(expenses),
                               file_name=f"spendwise_{user['username']}_{date.today()}.csv", mime="text/csv", disabled=not expenses, use_container_width=True)
            st.caption("Keep a backup copy, or open it in Excel / Google Sheets.")
        with c2, st.container(border=True):
            card_title("Import (retrieve)", "CSV columns: date, category, amount, payment_method, description")
            up = st.file_uploader("Upload CSV", type="csv", label_visibility="collapsed")
            if up is not None and st.button("Import records", type="primary", use_container_width=True):
                added, errors = import_csv(uid, up.getvalue().decode("utf-8-sig"))
                for err in errors[:8]:
                    st.warning(err)
                if added:
                    flash(f"Imported {added} expense(s)")
                    if not errors:
                        st.rerun()
                    st.success(f"Imported {added} expense(s). Some rows were skipped.")
                elif not errors:
                    st.info("The file had no rows.")

        with st.container(border=True):
            card_title("Demo data", "Fill your account with ~4 months of realistic sample expenses.")
            if st.button("Add sample data"):
                n = add_sample_data(uid)
                flash(f"Added {n} sample expenses", "✨")
                st.rerun()

        with st.container(border=True):
            card_title("Danger zone", "Permanently delete all your expense records.")
            confirm = st.text_input("Type DELETE to confirm", key="confirm_delete_all")
            if st.button("Delete all expenses", disabled=confirm != "DELETE"):
                n = delete_all_expenses(uid)
                flash(f"Deleted {n} expenses", "🗑️")
                st.rerun()

    # ----------------------------------------------------------- security
    with security:
        c1, c2 = st.columns(2, gap="large")
        with c1, st.container(border=True):
            card_title("Change password")
            with st.form("pw_form", clear_on_submit=True, border=False):
                current = st.text_input("Current password", type="password")
                new = st.text_input("New password", type="password")
                confirm = st.text_input("Confirm new password", type="password")
                if st.form_submit_button("Update password", type="primary"):
                    if err := change_password(uid, current, new, confirm):
                        st.error(err)
                    else:
                        flash("Password changed", "🔒")
                        st.rerun()
        with c2:
            with st.container(border=True):
                card_title("Sessions", "Sign out on every device where you chose 'Keep me signed in'.")
                if st.button("Sign out of all devices"):
                    delete_all_sessions(uid)
                    _logout_everywhere()
            with st.container(border=True):
                card_title("Delete account", "Removes your account and all its data. This can't be undone.")
                pw = st.text_input("Enter your password to confirm", type="password", key="del_acc_pw")
                if st.button("Delete my account", type="primary", disabled=not pw):
                    if verify_password(pw, user["password_hash"], user["salt"]):
                        delete_user(uid)
                        _logout_everywhere()
                    else:
                        st.error("Incorrect password.")


# ============================================================================
# views · help
# ============================================================================
FAQ = [
    ("How do I record an expense?",
     "Open **Add expense** from the sidebar (or the button on the Dashboard), enter the amount, "
     "date, category and payment method, then press **Save expense**."),
    ("Can I edit or delete an expense?",
     "Yes. Go to **Transactions**, click a row in the table to select it, then use **Edit** or **Delete**."),
    ("How are totals and the highest category calculated?",
     "The Dashboard adds up every expense in the selected month. The highest category is the one with "
     "the largest total in that month. **Reports** shows the same for longer periods."),
    ("How do budgets work?",
     "In **Budgets**, set an overall monthly limit and/or limits per category. Bars turn amber at 80% "
     "and red when you go over. The app also projects your month-end total from your current pace."),
    ("Is my data saved?",
     "Every change is saved immediately to the app's database under your account. You can download a "
     "CSV backup any time from **Settings → Data**, and import it back later."),
    ("Can I add my own categories?", "Yes — **Settings → Categories** lets you add categories with an emoji."),
    ("Is my password safe?",
     "Passwords are never stored directly. They're hashed with PBKDF2-SHA256 and a unique salt."),
    ("Can I use dark mode?",
     "Yes. Open the ⋮ menu at the top right → **Settings** → choose Light, Dark or your system theme."),
]


def page_help() -> None:
    page_header("Help & FAQ", "Everything you need to get the most out of SpendWise.")
    st.write("")
    left, right = st.columns([1.6, 1], gap="large")
    with left:
        for q, a in FAQ:
            with st.expander(q):
                st.markdown(a)
    with right:
        with st.container(border=True):
            card_title("Quick start")
            st.markdown("1. Add a few expenses\n2. Set a monthly budget\n3. Check the Dashboard daily\n"
                        "4. Review **Reports** at month end")
        with st.container(border=True):
            card_title(f"About {APP_NAME}")
            st.caption(f"Version {VERSION}. A personal expense tracker built entirely in Python with "
                       "Streamlit and SQLite.")


# ============================================================================
# app
# ============================================================================
st.set_page_config(page_title=f"{APP_NAME} · Expense Tracker", page_icon="💰",
                   layout="wide", initial_sidebar_state="expanded")
init_db()
inject_css()


def restore_user() -> dict | None:
    """Logged-in user from this session, or from a 'Keep me signed in' token in the URL."""
    if uid := st.session_state.get("user_id"):
        if user := get_user(uid):
            return user
        st.session_state.clear()
    if token := qp_get("session"):
        if user := get_session_user(token):
            st.session_state["user_id"] = user["id"]
            st.session_state["token"] = token
            return user
        qp_clear()
    return None


def logout() -> None:
    if token := st.session_state.get("token"):
        delete_session(token)
    st.session_state.clear()
    qp_clear()
    st.session_state["_flash"] = ("You've been logged out", "👋")
    st.rerun()


MENU = {
    "dashboard": ("📊  Dashboard", page_dashboard),
    "reports": ("📈  Reports", page_reports),
    "add": ("➕  Add expense", page_add),
    "transactions": ("🧾  Transactions", page_transactions),
    "budgets": ("🎯  Budgets", page_budgets),
    "settings": ("⚙️  Settings", page_settings),
    "help": ("❓  Help & FAQ", page_help),
}

user = restore_user()
show_flash()

if not user:
    page_welcome()
    footer()
    st.stop()

st.session_state["user"] = user
if token := st.session_state.get("token"):
    qp_set("session", token)  # stay logged in after a refresh

current = st.session_state.get("page", "dashboard")
if current not in MENU:
    current = "dashboard"
keys = list(MENU)

with st.sidebar:
    brand()
    sidebar_user(user)
    choice = st.radio("Menu", keys, index=keys.index(current), format_func=lambda k: MENU[k][0],
                      label_visibility="collapsed", key=f"menu_{current}")
    st.divider()
    if st.button("🚪 Log out", use_container_width=True):
        logout()

if choice != current:
    st.session_state["page"] = choice
    st.session_state.pop("tx_action", None)
    st.rerun()

MENU[current][1]()
footer()
