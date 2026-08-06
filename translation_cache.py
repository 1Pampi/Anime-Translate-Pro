"""SQLite-backed cache of translated subtitle lines, keyed by (prompt version, genre, source
text) so repeated/stock phrases across an episode - or across re-runs after a prompt
improvement - skip the Ollama call entirely."""
import os
import json
import hashlib
import sqlite3
import threading
import logging

from config import TRANSLATION_CACHE_DB, TRANSLATION_CACHE_FILE, TRANSLATION_PROMPT_VERSION

class TranslationCache:
    """Persists translated lines keyed by (genre, text) so repeated/stock phrases
    - common across anime episodes and re-runs of the same file - skip the Ollama call.

    Backed by SQLite (WAL mode) instead of a single JSON blob: the old JSON design
    rewrote the ENTIRE cache to disk on every single translated line, which is an
    O(n) write for every line and becomes the actual bottleneck of the translation
    loop once the cache grows past a few hundred entries (a full season can easily
    produce tens of thousands). SQLite gives an indexed O(1) point lookup on `key`
    and an O(1) incremental write per line, with durable auto-commit - no separate
    "save" step is needed and no corruption risk from a write landing mid-batch."""
    _conn = None
    _lock = threading.Lock()

    @classmethod
    def _get_conn(cls):
        if cls._conn is None:
            with cls._lock:
                if cls._conn is None:
                    conn = sqlite3.connect(TRANSLATION_CACHE_DB, check_same_thread=False)
                    conn.execute("PRAGMA journal_mode=WAL")
                    conn.execute("PRAGMA synchronous=NORMAL")
                    conn.execute(
                        "CREATE TABLE IF NOT EXISTS cache ("
                        "key TEXT PRIMARY KEY, value TEXT NOT NULL, prompt_version TEXT)"
                    )
                    conn.commit()
                    cls._conn = conn
                    cls._migrate_legacy_json(conn)
                    cls._migrate_add_prompt_version_column(conn)
        return cls._conn

    @staticmethod
    def _migrate_add_prompt_version_column(conn):
        """A DB created before prompt_version existed (any file this app produced before
        2026-07-26) has the column missing entirely, not just NULL-valued - SQLite has no
        "ADD COLUMN IF NOT EXISTS", so this checks PRAGMA table_info first rather than relying
        on catching the duplicate-column error, which older sqlite3 builds don't always raise
        the same way. Rows added before this migration end up with prompt_version = NULL, which
        prune_stale_versions() below correctly treats as unreachable-by-any-current-key (there
        is no way to tell which version, if any, actually produced them) and prunes."""
        try:
            columns = {row[1] for row in conn.execute("PRAGMA table_info(cache)")}
            if "prompt_version" not in columns:
                conn.execute("ALTER TABLE cache ADD COLUMN prompt_version TEXT")
                conn.commit()
        except Exception as e:
            logging.error(f"Failed to migrate translation cache schema (prompt_version column): {e}")

    @staticmethod
    def _migrate_legacy_json(conn):
        """One-time best-effort import of an old translation_cache.json, then rename
        it aside so this only ever runs once."""
        if not os.path.exists(TRANSLATION_CACHE_FILE):
            return
        try:
            with open(TRANSLATION_CACHE_FILE, "r", encoding="utf-8") as f:
                legacy = json.load(f)
            if legacy:
                conn.executemany(
                    "INSERT OR IGNORE INTO cache (key, value) VALUES (?, ?)",
                    list(legacy.items())
                )
                conn.commit()
            os.replace(TRANSLATION_CACHE_FILE, TRANSLATION_CACHE_FILE + ".migrated")
        except Exception as e:
            logging.error(f"Failed to migrate legacy JSON translation cache: {e}")

    @staticmethod
    def make_key(genre, text):
        return hashlib.sha256(f"{TRANSLATION_PROMPT_VERSION}::{genre}::{text}".encode("utf-8")).hexdigest()

    @classmethod
    def get(cls, key):
        conn = cls._get_conn()
        with cls._lock:
            row = conn.execute("SELECT value FROM cache WHERE key = ?", (key,)).fetchone()
        return row[0] if row else None

    @classmethod
    def set(cls, key, value):
        conn = cls._get_conn()
        with cls._lock:
            try:
                conn.execute(
                    "INSERT INTO cache (key, value, prompt_version) VALUES (?, ?, ?) "
                    "ON CONFLICT(key) DO UPDATE SET value = excluded.value, prompt_version = excluded.prompt_version",
                    (key, value, TRANSLATION_PROMPT_VERSION)
                )
                conn.commit()
            except Exception as e:
                logging.error(f"Failed to persist translation cache entry: {e}")

    @classmethod
    def prune_stale_versions(cls):
        """Deletes every cache row that isn't under the CURRENT TRANSLATION_PROMPT_VERSION -
        make_key() folds that version into the key itself, so a row from an older version can
        mathematically never be looked up again the moment the version is bumped (this project's
        history already bumped it v3->v7, each time specifically to force old, since-fixed
        translations to stop being silently reused - see TRANSLATION_PROMPT_VERSION's own
        comment). Those rows are pure dead weight that only ever grows: nothing before this
        pruned them, so a long-lived install could accumulate years of unreachable rows across
        every prompt improvement ever shipped. Safe by construction (unlike a generic age/size-
        based eviction, this can never delete a row that could still produce a cache hit) - only
        needs to run once per app start, not on every cache write, since prompt_version cannot
        change mid-session. Best-effort: a failure here just means stale rows linger a bit
        longer, never something worth failing startup over."""
        conn = cls._get_conn()
        with cls._lock:
            try:
                cur = conn.execute(
                    "DELETE FROM cache WHERE prompt_version IS NULL OR prompt_version != ?",
                    (TRANSLATION_PROMPT_VERSION,)
                )
                deleted = cur.rowcount
                conn.commit()
                if deleted > 0:
                    # Reclaims the actual disk space DELETE leaves behind (SQLite doesn't shrink
                    # the file on its own) - only worth the (one-time, startup-time) cost when
                    # something was actually deleted.
                    conn.execute("VACUUM")
                    logging.info(f"Translation cache: pruned {deleted} entr{'y' if deleted == 1 else 'ies'} from superseded prompt versions")
            except Exception as e:
                logging.error(f"Failed to prune stale translation cache entries: {e}")

