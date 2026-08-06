"""Pre-flight checks (disk space, Ollama reachability, write permissions), filename/output
verification, per-source-file transcript checkpoints, stale-temp-file/process cleanup, and
genre detection used to pick a translation tone.
"""
import os
import sys
import time
import json
import hashlib
import tempfile
import logging
import psutil
import requests

from config import OLLAMA_URL, CHECKPOINTS_DIR, FFMPEG_PATH, BASE_DIR

def check_disk_space(file_path, target_dir=None, multiplier=1.5):
    """target_dir lets pre-flight checks verify space on the actual OUTPUT drive,
    which can differ from the source file's drive when a custom output folder is set."""
    try:
        file_size = os.path.getsize(file_path)
        disk_usage = shutil.disk_usage(target_dir or os.path.dirname(file_path))
        return disk_usage.free >= file_size * multiplier
    except Exception as e:
        logging.error(f"Failed to check disk space: {e}")
        return False


def check_ollama_reachable():
    """Quick reachability probe (short timeout) so a fully-down Ollama service is caught
    before the batch starts, instead of discovering it line-by-line deep inside file #1's
    translation loop (see the circuit breaker in _translate_core for the mid-batch case,
    e.g. Ollama crashing after file #1 already started)."""
    try:
        resp = requests.get(OLLAMA_URL.replace("/api/generate", "/api/tags"), timeout=4)
        return resp.status_code == 200
    except Exception:
        return False


def check_ollama_model_installed(model_name):
    """Confirms model_name is actually pulled in Ollama (not just that the Ollama service is
    reachable - see check_ollama_reachable) via /api/tags' exact "name" listing. Checked once
    up front (see _run_preflight_checks) so a vision model that was never `ollama pull`-ed
    fails fast with one clear message, instead of surfacing as two silent per-checkpoint
    failures deep inside _run_vision_pass's consecutive-failure abort."""
    try:
        resp = requests.get(OLLAMA_URL.replace("/api/generate", "/api/tags"), timeout=4)
        resp.raise_for_status()
        installed_names = {m.get("name", "") for m in resp.json().get("models", [])}
        return model_name in installed_names
    except Exception:
        return False


def check_write_permission(directory):
    try:
        os.makedirs(directory, exist_ok=True)
        test_path = os.path.join(directory, f".atp_write_test_{os.getpid()}.tmp")
        with open(test_path, "w") as f:
            f.write("x")
        os.remove(test_path)
        return True
    except Exception as e:
        logging.error(f"Write permission check failed for {directory}: {e}")
        return False


def check_file_lock(file_path):
    """Best-effort check that a source file isn't still being written/copied by another process."""
    try:
        with open(file_path, "r+b"):
            pass
        return True
    except Exception:
        return False


_ILLEGAL_FILENAME_CHARS = '<>:"/\\|?*'


def sanitize_filename_component(name):
    """Strip characters that are illegal in Windows filenames or control characters,
    so an unusual source filename can never produce a broken output path."""
    cleaned = "".join(c for c in name if c not in _ILLEGAL_FILENAME_CHARS and ord(c) >= 32)
    cleaned = cleaned.strip(" .")
    return cleaned or "video"


def verify_output_file(out_path):
    """Post-process QA: confirm the export actually produced a real, non-empty file."""
    return os.path.exists(out_path) and os.path.getsize(out_path) > 0


def _checkpoint_path_for(video_path):
    """Stable per-source-file checkpoint path, keyed by a hash of its absolute path rather
    than the filename - avoids collisions between same-named files in different folders and
    sidesteps illegal-filename-character issues entirely."""
    digest = hashlib.sha256(os.path.abspath(video_path).encode("utf-8")).hexdigest()
    return os.path.join(CHECKPOINTS_DIR, f"{digest}.json")


def load_transcript_checkpoint(video_path):
    """Returns (subtitle_lines, character_genders) saved before translation started on a
    PREVIOUS run of this exact source file, or None if there is no usable checkpoint. This is
    what lets a crash/disconnect mid-translation skip straight back to translation on the next
    run instead of re-running audio extraction/Whisper transcription - the slow part - all over
    again, AND resume with the same character/gender registry (see CharacterRegistry) instead
    of losing gender-consistency knowledge the run had already built up."""
    path = _checkpoint_path_for(video_path)
    if not os.path.exists(path):
        return None
    try:
        with open(path, "r", encoding="utf-8") as f:
            data = json.load(f)
        return data["subtitle_lines"], data.get("character_genders") or {}
    except Exception as e:
        logging.error(f"Failed to read transcript checkpoint for {video_path}: {e}")
        return None


def save_transcript_checkpoint(video_path, subtitle_lines, character_genders=None):
    try:
        os.makedirs(CHECKPOINTS_DIR, exist_ok=True)
        with open(_checkpoint_path_for(video_path), "w", encoding="utf-8") as f:
            json.dump(
                {"subtitle_lines": subtitle_lines, "character_genders": character_genders or {}},
                f, ensure_ascii=False
            )
    except Exception as e:
        logging.error(f"Failed to save transcript checkpoint for {video_path}: {e}")


def clear_transcript_checkpoint(video_path):
    try:
        path = _checkpoint_path_for(video_path)
        if os.path.exists(path):
            os.remove(path)
    except Exception as e:
        logging.error(f"Failed to clear transcript checkpoint for {video_path}: {e}")


def cleanup_stale_temp_files():
    """Wipe leftover atp_temp_* artifacts from a previous run or crash on every launch."""
    try:
        temp_dir = tempfile.gettempdir()
        for name in os.listdir(temp_dir):
            if name.startswith("atp_temp_") or name.startswith("atp_quicktest_clip_"):
                try:
                    os.remove(os.path.join(temp_dir, name))
                except Exception:
                    pass
    except Exception as e:
        logging.error(f"Failed to clean stale temp files: {e}")


def detect_stale_processes():
    """DETECTS (does NOT kill) leftover ffmpeg.exe / previous-instance processes from a prior
    run or crash, so this app can warn about a stuck zombie that might block this run's FFmpeg
    calls or keep holding GPU/VRAM a fresh Whisper load then can't get. Deliberately narrow
    matching - only processes clearly belonging to THIS app (our bundled ffmpeg.exe path or our
    atp_ temp-file naming convention in the command line, or a previous
    AnimeTranslatorPro/app.py instance) are ever reported; this never touches unrelated
    ffmpeg/python processes on the machine.

    Used to auto-terminate matches outright (proc.terminate()/kill()) - changed to detect-and-
    warn only (2026-07-24) after real, reproducible evidence that abruptly killing a process
    while it holds a GPU/CUDA or Tcl/Tk resource can corrupt shared state badly enough to crash
    a DIFFERENT, unrelated process started shortly after: Windows' own Application Error log
    showed repeated 0xC0000005 (access violation) crashes in python314.dll at a consistent
    memory offset, clustered in bursts that lined up with repeated launch/kill cycles during
    testing. Auto-killing was also independently confirmed to cross-kill a legitimate sibling
    project (AnimeTranslator-Lite) via a basename-substring matching bug, fixed separately but
    illustrating the same underlying risk: silently terminating another process based on a
    heuristic match is inherently higher-risk than it looks. The convenience of "it cleans
    itself up automatically" isn't worth either failure mode - a real stale zombie is now
    surfaced as a clear, actionable log message instead, and the user closes it themselves
    (Task Manager) if it's actually a problem.

    Matches on the full absolute BASE_DIR path, not just its basename - a basename-only check
    (e.g. "animetranslator") is a substring of any sibling project whose folder name happens to
    extend it (e.g. "AnimeTranslator-Lite").

    Candidates younger than STALE_PROCESS_MIN_AGE_SECONDS are excluded - some environments
    (sandboxed launchers, certain AV/EDR process monitors) legitimately start a second process
    with an identical command line within the same instant a process is launched; a genuinely
    stale leftover from a previous run or crash is always at least seconds-to-minutes old by
    the time this runs, so the age check tells the two apart instead of flagging a live sibling
    of the process currently starting up.

    Returns a list of (pid, name) tuples for whatever it found - empty if nothing looks stale."""
    STALE_PROCESS_MIN_AGE_SECONDS = 15
    current_pid = os.getpid()
    detected = []
    try:
        now = time.time()
        for proc in psutil.process_iter(["pid", "name", "cmdline", "create_time"]):
            try:
                if proc.info["pid"] == current_pid:
                    continue
                if now - proc.info.get("create_time", now) < STALE_PROCESS_MIN_AGE_SECONDS:
                    continue
                name = (proc.info.get("name") or "").lower()
                cmdline = " ".join(proc.info.get("cmdline") or []).lower()

                is_our_ffmpeg = name == "ffmpeg.exe" and (
                    FFMPEG_PATH.lower() in cmdline or "atp_" in cmdline
                )
                is_prev_app_instance = name == "animetranslatorpro.exe" or (
                    name in ("python.exe", "pythonw.exe")
                    and "app.py" in cmdline
                    and os.path.normcase(os.path.abspath(BASE_DIR)) in os.path.normcase(cmdline)
                )

                if is_our_ffmpeg or is_prev_app_instance:
                    detected.append((proc.info["pid"], name))
            except (psutil.NoSuchProcess, psutil.AccessDenied):
                continue
    except Exception as e:
        logging.error(f"Stale process detection failed: {e}")
    return detected


GENRE_KEYWORDS = {
    "action": ["action", "battle", "fight", "war", "blade", "sword", "kill", "attack",
               "hunter", "slayer", "guard", "soldier", "hero academia", "titan", "assassin"],
    "romance": ["romance", "love", "koi", "heart", "confession", "crush", "kiss", "wedding"],
    "comedy": ["comedy", "gag", "funny", "parody", "slapstick", "nichijou", "gakuen comedy"],
    "horror": ["horror", "curse", "zombie", "ghost", "dead", "blood", "terror", "nightmare",
               "corpse", "another", "junji"],
    "fantasy": ["fantasy", "magic", "dragon", "isekai", "reincarnat", "demon", "witch",
                "sword art", "elf", "kingdom", "sorcer"],
    "scifi": ["sci-fi", "scifi", "space", "robot", "mecha", "cyber", "android", "future",
              "gundam", "evangelion", "planet"],
    "drama": ["drama", "tears", "life", "story", "diary"],
    "sports": ["sport", "soccer", "football", "basketball", "volleyball", "race", "league",
               "haikyuu", "slam dunk", "marathon"],
}

def detect_genre_from_filename(path):
    name = os.path.basename(path).lower()
    best_genre, best_score = "default", 0
    for genre, keywords in GENRE_KEYWORDS.items():
        score = sum(1 for kw in keywords if kw in name)
        if score > best_score:
            best_genre, best_score = genre, score
    return best_genre


GENRE_DISPLAY_HE = {
    "action": "אקשן", "romance": "רומנטיקה", "comedy": "קומדיה", "horror": "אימה",
    "fantasy": "פנטזיה", "scifi": "מדע בדיוני", "drama": "דרמה", "sports": "ספורט",
    "default": "כללי",
}

GENRE_STYLE_HE = {
    "action": "זוהי סדרת אקשן. תרגם בשפה תכליתית, קצבית ואגרסיבית המתאימה לקרבות ולסצנות מתח, עם משפטים חדים וקצרים.",
    "romance": "זוהי סדרת רומנטיקה. תרגם בשפה רכה, רגישה וטבעית המתאימה לדיאלוגים רומנטיים ורגעים אינטימיים.",
    "comedy": "זוהי סדרת קומדיה. תרגם בסלנג קליל, שנון והומוריסטי בעברית מודרנית ויומיומית, תוך שמירה על הבדיחה.",
    "horror": "זוהי סדרת אימה. תרגם בשפה קודרת, מותחת ומטרידה שמעצימה את אווירת האימה.",
    "fantasy": "זוהי סדרת פנטזיה. תרגם בשפה עשירה ומרשימה המתאימה לעולם קסום, עם מונחים דרמטיים במידה.",
    "scifi": "זוהי סדרת מדע בדיוני. תרגם בשפה טכנולוגית ומדויקת המתאימה לעולם עתידני.",
    "drama": "זוהי סדרת דרמה. תרגם בשפה רגשית ומעמיקה המתאימה לרגעים כבדים ומשמעותיים.",
    "sports": "זוהי סדרת ספורט. תרגם בשפה נמרצת ומעודדת המתאימה לתחרות ולרוח קבוצתית.",
    "default": "תרגם בעברית טבעית, זורמת ומודרנית המתאימה לאנימה כללית.",
}
