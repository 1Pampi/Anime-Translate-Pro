"""App-wide configuration: paths, tunable constants, and resource resolution.

Split out of the former monolithic app.py (2026-07-27 refactor) - this is the lowest-level
module in the app (imports only stdlib + PIL/customtkinter for the logo helper), so every other
module can safely import from here without risking a circular import.
"""
import os
import sys
import re
import logging
from PIL import Image
import customtkinter as ctk

APP_VERSION = "v1.4"
VIDEO_EXTENSIONS = {".mp4", ".mkv", ".avi", ".mov", ".flv"}
if getattr(sys, "frozen", False):
    bundle_dir = getattr(sys, "_MEIPASS", os.path.dirname(sys.executable))
    internal_dir = os.path.join(bundle_dir, "_internal")
    BASE_DIR = internal_dir if os.path.isdir(internal_dir) else bundle_dir
    # Read-only bundled resources (ffmpeg.exe, icon, fonts) live under _internal/ - but that is
    # NOT necessarily where this process's writable state should go. APP_DATA_DIR is always the
    # folder the .exe itself sits in (dist/AnimeTranslatorPro/), matching where a user actually
    # looks for error_log.txt/history.json next to the exe.
    APP_DATA_DIR = os.path.dirname(sys.executable)
else:
    BASE_DIR = os.path.dirname(os.path.abspath(__file__))
    APP_DATA_DIR = BASE_DIR

# Every one of these used to be a bare relative filename, which `open()`/`sqlite3.connect()`
# resolve against the process's CURRENT WORKING DIRECTORY - NOT against wherever the exe/script
# actually lives. The working directory depends on how the app was launched (double-click vs. a
# shortcut with a different "Start in" folder vs. a terminal cd'd elsewhere) and is not something
# this app controls, so a relative path here means these files can silently end up written to (or
# read from) the wrong folder, or fail outright if that folder isn't writable - which is exactly
# how "error_log.txt was never created" happens even though the code does write to it. Anchoring
# to APP_DATA_DIR makes "next to the exe" mean the same thing regardless of how it was launched.
LOG_FILE = os.path.join(APP_DATA_DIR, "error_log.txt")
SESSION_LOG_FILE = os.path.join(APP_DATA_DIR, "session_log.txt")
HISTORY_FILE = os.path.join(APP_DATA_DIR, "history.json")
TRANSLATION_CACHE_FILE = os.path.join(APP_DATA_DIR, "translation_cache.json")  # legacy format, auto-migrated into the DB below
TRANSLATION_CACHE_DB = os.path.join(APP_DATA_DIR, "translation_cache.db")
STATE_FILE = os.path.join(APP_DATA_DIR, "state.json")
CHECKPOINTS_DIR = os.path.join(APP_DATA_DIR, "checkpoints")  # per-source-file transcripts, saved
                                                              # right before translation starts

def resource_path(relative_path):
    """Resolve asset paths for normal execution and PyInstaller bundles."""
    candidate = os.path.join(BASE_DIR, relative_path)
    if os.path.exists(candidate):
        return candidate

    # Fallback for onedir builds where data may be placed next to the exe
    exe_dir = os.path.dirname(sys.executable) if getattr(sys, "frozen", False) else os.path.dirname(os.path.abspath(__file__))
    return os.path.join(exe_dir, relative_path)


_APP_LOGO_CACHE = {}


def get_app_logo_image(size=32):
    """Load icon.png as a CTkImage, cached per size, for use as the one consistent app logo
    across the UI (main header, disclaimer/guide modals, tray icon) instead of a generic emoji
    standing in for branding. Returns None if the icon is missing so callers can skip it
    gracefully rather than crash a modal over a missing asset."""
    if size not in _APP_LOGO_CACHE:
        try:
            img = Image.open(resource_path("icon.png"))
            _APP_LOGO_CACHE[size] = ctk.CTkImage(light_image=img, dark_image=img, size=(size, size))
        except Exception as e:
            logging.error(f"Failed to load app logo image: {e}")
            _APP_LOGO_CACHE[size] = None
    return _APP_LOGO_CACHE[size]



FFMPEG_PATH = resource_path("ffmpeg.exe")
FONTS_DIR = os.path.join(BASE_DIR, "fonts")

# VLC core (libvlc/libvlccore + codec plugins) is bundled directly under vlc/ - see app.spec's
# datas - so the Subtitle Editor's video+audio player (VlcVideoPlayer) works on any machine with
# zero separate VLC install. These env vars must be set BEFORE `import vlc` (python-vlc's own
# find_lib() reads them first, before falling back to a system-wide install/registry lookup).
VLC_DIR = os.path.join(BASE_DIR, "vlc")
os.environ.setdefault("PYTHON_VLC_LIB_PATH", os.path.join(VLC_DIR, "libvlc.dll"))
os.environ.setdefault("PYTHON_VLC_MODULE_PATH", os.path.join(VLC_DIR, "plugins"))
try:
    import vlc
    VLC_AVAILABLE = True
except Exception:
    vlc = None
    VLC_AVAILABLE = False

try:
    # Used only as a fallback safety net if libvlc's video output module ignores set_hwnd()
    # embedding and pops out its own separate top-level window instead (see
    # VlcVideoPlayer._ensure_video_embedded) - guarded so a missing/broken pywin32 install just
    # disables the fallback instead of crashing the whole Subtitle Editor.
    import win32gui
    import win32con
    import win32process
    WIN32_AVAILABLE = True
except Exception:
    win32gui = None
    win32con = None
    win32process = None
    WIN32_AVAILABLE = False

OLLAMA_URL = "http://localhost:11434/api/generate"
# Translation uses /api/chat (system+user messages), not /api/generate (one flat prompt) -
# verified empirically against the local deepseek-r1:8b model: a flat prompt is frequently
# answered as if it were a conversational question ("I can't understand your language...")
# instead of being translated, while the same instruction as a system message + the subtitle
# line as a user message reliably produces just the translation.
OLLAMA_CHAT_URL = "http://localhost:11434/api/chat"
OLLAMA_TIMEOUT_SECONDS = 300
OLLAMA_MAX_RETRIES = 3
OLLAMA_RETRY_DELAY_SECONDS = 3
OLLAMA_CIRCUIT_BREAKER_THRESHOLD = 3  # consecutive hard-failed lines before aborting the file
OLLAMA_BATCH_SIZE = 15  # subtitle lines translated per Ollama request when not already cached -
                         # turns a 1500-line file into ~100 requests instead of 1500

# Bump this whenever _build_system_prompt/_HARDENING_RULES_HE/_GRAMMAR_RULES_HE, or the Ollama
# generation options in _ollama_call (temperature, etc.), change meaningfully. TranslationCache's
# key incorporates it (see TranslationCache.make_key) specifically so a prompt/settings
# improvement can never be silently masked by a stale cached translation produced under the OLD
# prompt - confirmed happening in practice (2026-07-17): a line translated under an earlier,
# looser prompt kept coming back garbled from cache long after the prompt was tightened, since
# the cache key was only ever (genre, source text) with no notion of "which prompt produced this".
TRANSLATION_PROMPT_VERSION = "v7"  # v4: added the Stage-2 critic/editor pass and the dictaBERT
                                    # fluency-retry check (see _critic_edit_batch and
                                    # HebrewFluencyScorer) - lines cached under v3 were never
                                    # reviewed by either, so the version bump forces them to be
                                    # retranslated through the full new pipeline instead of
                                    # silently reusing an unreviewed v3 result forever.
                                    # v5: added the Zero-Explanation Policy hardening rules (both
                                    # translator and critic prompts) and the vision-hint context
                                    # clause to the batch prompt - same reasoning, so lines cached
                                    # under v4 (which could contain leaked model commentary, per
                                    # the 2026-07-17 bug report) are never silently reused.
                                    # v6: added grammar rule (5) for Japanese-honorific-derived
                                    # family address terms and dialectal/baby-talk spelling
                                    # recognition, plus the explicit underscore/system-artifact
                                    # ban - lines cached under v5 could contain either the
                                    # hallucinated-mistranslation or the "SR_"-style leaked
                                    # artifact both fixed here (2026-07-17 bug report).
                                    # v7: rule 5 alone proved insufficient on live-testing (still
                                    # produced a garbled "Onee-chan" and a wrong father/brother
                                    # relation) - added the deterministic mark_known_address_terms
                                    # bracket-substitution pre-pass plus the matching "square
                                    # brackets are pre-translated, don't touch" prompt clause.
                                    # Lines cached under v6 could still carry either failure.
TRANSLATION_CONTEXT_WINDOW = 3  # preceding lines (source + ACTUAL translation) shown to the
                                 # model as continuity/gender context for each batch - see
                                 # CharacterRegistry and _translate_batch. Batches are processed
                                 # strictly sequentially so this context is always the real
                                 # prior translation, not a guess - correctness over throughput.
ETA_EMA_ALPHA = 0.3  # weight given to each newly-completed file's duration in the ETA average
QUICK_TEST_CLIP_SECONDS = 120  # "Quick Test Run" - process only the first N seconds of each file
FFMPEG_TIMEOUT_SECONDS = 1800  # hard ceiling on any single FFmpeg call (30 min) - a genuinely
                                # stuck FFmpeg process (e.g. blocked on a lingering zombie still
                                # holding the GPU decoder/encoder, or a corrupt input file) used
                                # to hang _run_ffmpeg's communicate() forever with no way out;
                                # this guarantees the batch fails loudly instead of freezing at
                                # whatever % it was on. Generous on purpose - real encodes of a
                                # full episode/movie can legitimately take many minutes.

# Vision-context pass (see _run_vision_pass): a staged, non-interleaved step between subtitle
# extraction and translation that pulls a handful of video frames and asks a local vision model
# for the apparent gender of visible characters, to help the translation model choose correctly
# gendered Hebrew verbs/pronouns for ambiguous "I"/"you"/"we" lines. Deliberately staged rather
# than interleaved per-line: calling a second, different Ollama model back-to-back with the
# translation model on every line would force Ollama to swap model weights in and out of VRAM
# on every single call (see the same concern already documented for the critic stage, just below
# _CRITIC_HARDENING_RULES_HE) - here the vision model loads once, runs its whole batch of
# checkpoints, and Ollama swaps it out for the translation model exactly once for the rest of
# the file. Validated empirically (2026-07-17) against real frames from the user's own anime
# library before being wired into the pipeline: Qwen2.5-VL 7B correctly enumerated every visible
# character's gender across 10 adversarial test frames (including frames with zero people, where
# it correctly reported none rather than hallucinating one) - a much smaller model (moondream,
# ~1.6GB) was tried first and rejected for misgendering characters and only ever describing one
# person per frame even when several were visible.
VISION_FRAME_EXTRACT_TIMEOUT_SECONDS = 30  # single-frame FFmpeg grabs are near-instant - this is
                                             # a fast-fail ceiling, not the generous general
                                             # FFMPEG_TIMEOUT_SECONDS used for full encodes.
VISION_TIMEOUT_SECONDS = 60  # one frame's inference: ~5-6s steady-state once the model is loaded
                              # in VRAM, up to ~25s for the very first call in a file (cold load).
VISION_HINT_VALIDITY_SECONDS = 12.0  # dual-purpose throttle: (a) minimum gap since the last
                                       # checkpoint before a new ambiguous line is allowed to
                                       # trigger another one, and (b) how long a checkpoint's
                                       # description keeps being attached to subsequent lines
                                       # before it's considered stale. This is a fixed time
                                       # window, NOT real scene-cut detection (no frame-diffing
                                       # or shot-boundary analysis) - it's a deliberately simple
                                       # v1 heuristic that trades some precision (a same-window
                                       # cut to a different character won't be caught) for zero
                                       # extra cost and no new failure modes.
_AMBIGUOUS_PRONOUN_RE = re.compile(
    r"\b(i|i'm|i've|i'll|i'd|my|mine|myself|you|you're|you've|you'll|you'd|your|yours|"
    r"yourself|yourselves|we|we're|we've|we'll|we'd|our|ours|us)\b",
    re.IGNORECASE
)  # selects which lines are even worth a vision checkpoint (see _select_vision_checkpoints) -
   # Hebrew grammar requires gendering almost every first/second-person verb, so only these
   # pronouns actually create translation ambiguity worth spending a frame+inference call on.

# On-screen sign/text OCR pass (see _run_sign_ocr_pass): a second staged, GPU-sequential pass
# (EasyOCR, not Ollama) that scans the whole video for on-screen text - independent of subtitle
# line timestamps, since a sign can appear at any point regardless of dialogue. Off by default
# (Settings 'enable_sign_translation') and only relevant to the Netflix-style hardsub export
# mode, since positioned per-region overlays don't survive the plain-SRT or soft-sub MKV paths.
OCR_SCAN_INTERVAL_SECONDS = 1.5  # NOT the more aggressive 0.5s originally discussed: measured
                                   # EasyOCR throughput (~0.2-0.8s/frame on this GPU, 2026-07-17
                                   # isolation test) means 0.5s sampling across a 25-minute
                                   # episode would add on the order of 15 minutes of processing -
                                   # a real, now-quantified cost that wasn't known when the
                                   # tighter interval was first agreed. 1.5s keeps the scan's
                                   # added time roughly proportional to the rest of the pipeline
                                   # while still sampling any sign on screen for >=2 intervals
                                   # (see OCR_MIN_PERSISTENCE_SAMPLES) at least twice.
OCR_CONFIDENCE_THRESHOLD = 0.6  # validated empirically (2026-07-17, 4 real anime frames): every
                                  # correct detection scored >=0.62, every wrong one <=0.56
                                  # (mostly exactly 0.0) - this threshold cleanly separates real
                                  # text from OCR noise/misreads without needing anything fancier.
OCR_MIN_TEXT_LENGTH = 2  # single-character detections are almost always noise (stray strokes,
                          # punctuation), not an actual sign worth a translation call
OCR_POSITION_DRIFT_TOLERANCE_PX = 40  # how far a detection's bbox center may move between
                                        # consecutive samples and still count as "the same sign,
                                        # camera is static" - beyond this, treat it as a camera
                                        # pan and drop it rather than track it (v1 is deliberately
                                        # scoped to static-camera signs only, see the OCR/sign
                                        # architecture discussion this was built from).
OCR_MIN_PERSISTENCE_SAMPLES = 2  # a sign must be (re-)detected across at least this many
                                   # consecutive samples to be trusted - filters out one-off OCR
                                   # flukes on a single frame, and naturally drops fast pans
                                   # (which won't track continuously enough to reach this).

# Fixed, automatic Netflix-style subtitle look - white text, black outline, positioned near
# the bottom of frame. Not user-configurable: matches the standard professional anime subtitle
# convention, so every export looks right without anyone having to tune it.
SUBTITLE_POS_Y_PERCENT = 85  # % of frame height from the TOP where the subtitle baseline sits
SUBTITLE_COLOR_HEX = "#FFFFFF"  # white

import tempfile


# Three user-facing pipeline stages. Whisper transcription and subtitle extraction are both
# just different ways of arriving at "extract" - the user only needs to know which of the
# three broad phases is currently running, not every internal sub-step.
PIPELINE_STAGES = [
    ("extract", "1. חילוץ כתוביות"),
    ("ocr_signs", "2. OCR שלטים"),
    ("vision", "3. ניתוח חזותי"),
    ("translate", "4. תרגום לעברית"),
    ("export", "5. ייצוא קובץ"),
]

# Logging Setup
try:
    logging.basicConfig(
        filename=LOG_FILE,
        level=logging.ERROR,
        format="%(asctime)s - %(levelname)s - %(message)s"
    )
except Exception as _log_init_error:
    # If APP_DATA_DIR turns out not to be writable (e.g. installed under a permission-restricted
    # folder), a broken log file must never be able to stop the app from starting at all - fall
    # back to the OS temp dir, which is always writable, rather than crash at import time.
    LOG_FILE = os.path.join(tempfile.gettempdir(), "AnimeTranslatorPro_error_log.txt")
    logging.basicConfig(
        filename=LOG_FILE,
        level=logging.ERROR,
        format="%(asctime)s - %(levelname)s - %(message)s"
    )
    # print(..., file=sys.stderr) would raise "RuntimeError: lost sys.stdout" in a windowed
    # (console=False) build, where Windows sets sys.stderr to None - guard instead of assuming
    # a console exists to print to.
    if sys.stderr is not None:
        print(f"WARNING: could not open the log file next to the app ({_log_init_error}); "
              f"logging to {LOG_FILE} instead", file=sys.stderr)

# The file handler above is deliberately ERROR-only, so error_log.txt stays a lean, actionable
# record instead of ballooning with routine step-by-step noise across a long batch. DEBUG-level
# pipeline tracing (every FFmpeg command, Whisper model load/transcribe, Ollama request) goes
# only to a console handler at DEBUG, so running the app from a terminal shows exactly where a
# run is second-by-second - this is what turns a silent stuck/frozen step into something
# diagnosable instead of an unexplained hang.
_root_logger = logging.getLogger()
_root_logger.setLevel(logging.DEBUG)
for _h in _root_logger.handlers:
    _h.setLevel(logging.ERROR)
# Both handlers below are skipped entirely when their stream is None - a windowed
# (console=False) build has no terminal at all, and Windows sets sys.stdout/sys.stderr to None
# in that case. logging's own Handler.emit() swallows write failures against a None stream
# rather than crashing, but silently wiring up a handler with nothing to write to is pointless
# and better made explicit than relied on as an implementation detail.
if sys.stdout is not None:
    _console_handler = logging.StreamHandler(sys.stdout)
    _console_handler.setLevel(logging.DEBUG)
    _console_handler.setFormatter(logging.Formatter("%(asctime)s [%(levelname)s] %(message)s", "%H:%M:%S"))
    # Only this app's own logging.debug()/error() calls use the bare root logger directly (its
    # records carry logger name "root"); bumping root's level to DEBUG also makes every imported
    # library's own DEBUG chatter that propagates up to root pass through the same handler (PIL
    # alone logs a line per image codec it probes on import) unless filtered out here.
    _console_handler.addFilter(lambda record: record.name == "root")
    _root_logger.addHandler(_console_handler)

# Errors (exceptions from create_netflix_style_ass, FFmpeg failures, etc.) are duplicated
# straight to stderr - not just the log file - so they're visible live in the terminal the
# instant they happen, not only after opening error_log.txt afterward.
if sys.stderr is not None:
    _stderr_handler = logging.StreamHandler(sys.stderr)
    _stderr_handler.setLevel(logging.ERROR)
    _stderr_handler.setFormatter(logging.Formatter("%(asctime)s [%(levelname)s] %(message)s", "%H:%M:%S"))
    _root_logger.addHandler(_stderr_handler)

# Errors (exceptions from create_netflix_style_ass, FFmpeg failures, etc.) are duplicated
# straight to stderr - not just the log file - so they're visible live in the terminal the
