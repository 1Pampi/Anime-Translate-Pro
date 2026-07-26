
import os
import sys
import json
import base64
import threading
import shutil
import subprocess
import requests
import tempfile
import time
import logging
import hashlib
import gc
import re
import sqlite3
import random
import webbrowser
from datetime import datetime, timedelta
import tkinter as tk
from tkinter import filedialog, messagebox, ttk
import customtkinter as ctk
from PIL import Image, ImageDraw, ImageFont, ImageTk, ImageGrab
import psutil
from faster_whisper import WhisperModel
from pystray import MenuItem as item, Icon as icon

try:
    from tkinterdnd2 import TkinterDnD, DND_FILES
    DND_AVAILABLE = True
except Exception:
    TkinterDnD = None
    DND_FILES = None
    DND_AVAILABLE = False

try:
    from bidi.algorithm import get_display
    import arabic_reshaper
    RTL_SHAPING_AVAILABLE = True
except Exception:
    get_display = None
    arabic_reshaper = None
    RTL_SHAPING_AVAILABLE = False

# Workaround for transformers (5.14.1 here) unconditionally calling
# importlib.metadata.version("torchcodec") at import time (transformers/utils/audio_utils.py),
# even to resolve text-only classes like BertForMaskedLM - this app never uses torchcodec
# (faster-whisper/av handle all audio decoding), so torchcodec being absent is the correct,
# expected state, not an error. Left unpatched, that PackageNotFoundError propagates through
# transformers' lazy module loader as a generic "Could not import module 'BertForMaskedLM'"
# ModuleNotFoundError, which silently disables HebrewFluencyScorer (_ensure_loaded below catches
# it and just turns fluency checks off for the session) - confirmed in the packaged EXE's
# error_log.txt (2026-07-25). Scoped to only the "torchcodec" name so any other genuinely
# missing package still raises normally.
import importlib.metadata as _importlib_metadata
_orig_metadata_version = _importlib_metadata.version


def _metadata_version_tolerate_missing_torchcodec(name, *args, **kwargs):
    try:
        return _orig_metadata_version(name, *args, **kwargs)
    except _importlib_metadata.PackageNotFoundError:
        if name == "torchcodec":
            return "0.0.0"
        raise


_importlib_metadata.version = _metadata_version_tolerate_missing_torchcodec

# --------------------------
# Widget-level RTL fix
# --------------------------
# The real, root-cause bug (confirmed 2026-07-16 via a long series of isolated, side-by-side
# native-Tk render tests - not guesswork): this customtkinter/Tk build silently reorders HEBREW
# WORD TOKENS within any widget string. Precisely: collect every Hebrew-containing token BY
# POSITION (not by adjacency - separate Hebrew "islands" broken up by English/number/punctuation
# tokens all participate in ONE combined reversal), reverse that subsequence, and place the
# reversed values back into the exact same positions - non-Hebrew tokens (English words,
# numbers, standalone punctuation, parens) are fixed anchors, never moved or reordered
# themselves, even when a non-Hebrew "island" has multiple words of its own (e.g. "Legal
# Disclaimer" keeps its own internal order - only the Hebrew subsequence reverses around it).
#
# Two earlier, simpler attempts were each falsified by a real counter-example before this one was
# accepted: (a) reversing the WHOLE flat token list broke any line with a multi-word English
# clause ("Legal Disclaimer" -> "Disclaimer Legal"); (b) reversing words only WITHIN each
# contiguous Hebrew run (never touching cross-run order) broke any line with 2+ separate Hebrew
# islands (their relative order needed to swap too). A prior attempt at fixing this a different
# way entirely - applying get_display()/arabic_reshaper (full character-level BiDi reshaping,
# correct for the PIL raster canvas - see shape_rtl_for_raster) to every widget's text - was
# categorically the wrong tool and produced full character-mirror garbage; it was reverted.
#
# Tokenization detail that also required a real counter-example to find: sentence punctuation
# (. , ; : ! ?) directly attached to a Hebrew word (no space) must be peeled into its own token
# before the Hebrew/non-Hebrew classification above, or a long multi-clause paragraph reorders
# wrong. Parentheses and hyphens are deliberately NOT peeled - they stay attached to whatever
# they're touching (this is what correctly keeps a Hebrew grammatical prefix glued to a
# following foreign word, e.g. "ל-Anime", and keeps "(MP4"/"ישירה)" intact).
#
# A SEPARATE bug, found later (2026-07-24) via an actual rendered screenshot, not just staring at
# strings: a "(...)" span wrapping MULTIPLE whitespace-separated Hebrew words - e.g. "(זה מבחן)"
# - used to come apart. The word carrying "(" and the word carrying ")" are two different
# tokens, so the per-token reversal above could (and did, confirmed visually) reorder them
# relative to EACH OTHER along with every other Hebrew word on the line, leaving a stray "(" and
# ")" no longer next to their own content - mismatched brackets, exactly what a bad BiDi
# implementation looks like. A single-word parenthetical ("(MP4", "(מצטער)") never had this
# problem - there's only one token, nothing to come apart. Fixed by protecting any "(...)" span
# that contains Hebrew ANYWHERE inside as ONE atomic token (see _BRACKET_SPAN_RE below) before
# the whitespace tokenizer ever sees it, so its internal word order - and its bracket pairing -
# can never be touched by the per-token reversal; the whole span still moves as a unit relative
# to other Hebrew content outside it, same as any other single Hebrew token. A paren span with no
# Hebrew inside (e.g. "(Anime Translator)") is deliberately left OUT of this protection and still
# tokenizes normally - it was never broken (non-Hebrew tokens are fixed anchors, see above) and
# leaving it alone matches the existing, already-verified behavior for that case.
#
# Extended (2026-07-25, user report) to "[...]" square-bracket spans too - the Subtitle Editor's
# table (SubtitleEditorDialog._insert_row) showed the exact same came-apart symptom on a line
# whose SOURCE subtitle carried a bracketed speaker annotation translated into a multi-word
# Hebrew span, e.g. "[אח גדול]" - identical failure mode to the parenthetical case above, just a
# different bracket character, so it gets the same atomic-span treatment rather than a new one.
#
# The whole operation is a true involution (reversing the same subsequence twice is always an
# exact identity), which is why pre-applying it once, here, cancels Tk's own pass out perfectly -
# with zero round-trip ambiguity, unlike character reshaping. Verified correct against 25+ real
# strings from this file: plain Hebrew, digits, parentheses/slashes, mixed Hebrew+English
# abbreviations (MP4/MKV/SRT), bilingual "Hebrew / English" titles, a Hebrew prefix glued to a
# foreign word, multi-clause comma/period-heavy paragraphs, and pure-ASCII lines (untouched) -
# plus, as of the multi-word-parenthetical fix above, a real rendered-and-screenshotted check of
# both single- and multi-word Hebrew parentheticals and an English parenthetical.
_HEBREW_CHAR_RE = re.compile('[א-ת]')
_SENTENCE_PUNCT_CHARS = ".,;:!?"
_BRACKET_SPAN_RE = re.compile(r'(\([^()\n]*\)|\[[^\[\]\n]*\])')


def _split_off_sentence_punct(token):
    """Peel LEADING/TRAILING sentence punctuation (. , ; : ! ?) off a whitespace-delimited token
    into their own separate tokens, without touching internal structure - so "שהיא." becomes
    ["שהיא", "."] but "ל-Anime" and "(MP4" stay as single tokens (their hyphen/paren isn't at the
    very edge of a Hebrew-vs-non-Hebrew classification the same way trailing sentence punctuation
    is). See fix_rtl_word_order for why this specific split was needed."""
    lead_len = 0
    while lead_len < len(token) and token[lead_len] in _SENTENCE_PUNCT_CHARS:
        lead_len += 1
    trail_len = 0
    while trail_len < len(token) - lead_len and token[len(token) - 1 - trail_len] in _SENTENCE_PUNCT_CHARS:
        trail_len += 1
    lead = token[:lead_len]
    trail = token[len(token) - trail_len:] if trail_len else ""
    core = token[lead_len:len(token) - trail_len] if trail_len else token[lead_len:]
    return [part for part in (lead, core, trail) if part]


def fix_rtl_word_order(text):
    """Applied to Tk widget text (CTkLabel/CTkButton/CTkCheckBox/CTkRadioButton/CTkTextbox - see
    _patch_ctk_widgets_for_rtl) so Tk's own word-order bug renders it correctly. Processes a
    multi-line string one line at a time (never reorders across line breaks); lines with no
    Hebrew are returned completely unchanged. See the module comment above for the precise
    algorithm and the counter-examples that shaped it."""
    if not text or not isinstance(text, str):
        return text
    lines = text.split("\n")
    fixed_lines = []
    for line in lines:
        if not _HEBREW_CHAR_RE.search(line):
            fixed_lines.append(line)
            continue
        tokens = []
        # Odd-indexed parts from this split are "(...)"/"[...]" spans (the capturing group),
        # even-indexed parts are everything outside them - see _BRACKET_SPAN_RE's comment above.
        for part_idx, part in enumerate(_BRACKET_SPAN_RE.split(line)):
            if not part:
                continue
            if part_idx % 2 == 1 and _HEBREW_CHAR_RE.search(part):
                # Recurse on the INNER content too, not just protect the span verbatim: Tk's own
                # word-order bug still acts on whatever flat text it ends up rendering, regardless
                # of how this function grouped tokens internally - it has no notion of "this span
                # is atomic". Leaving the inside untouched meant Tk's bug alone reordered the
                # words inside the brackets (confirmed via a rendered screenshot: "(זה מבחן)" came
                # out showing "(מבחן זה)" - internally swapped). Recursing pre-swaps the inside
                # exactly like every other Hebrew run on the line, so Tk's pass un-swaps it back
                # to the original, correct order - while the outer loop below still only ever
                # moves the whole span as ONE position, never touching its content again. Uses
                # whichever bracket character this particular span actually opened/closed with
                # (part[0]/part[-1]) so "(...)" and "[...]" both round-trip correctly.
                tokens.append(part[0] + fix_rtl_word_order(part[1:-1]) + part[-1])
                continue
            for tok in re.split(r'(\s+)', part):
                if not tok:
                    continue
                if tok.isspace():
                    tokens.append(tok)
                else:
                    tokens.extend(_split_off_sentence_punct(tok))
        hebrew_positions = [i for i, tok in enumerate(tokens) if _HEBREW_CHAR_RE.search(tok)]
        hebrew_values = [tokens[i] for i in hebrew_positions]
        for pos, val in zip(hebrew_positions, reversed(hebrew_values)):
            tokens[pos] = val
        fixed_lines.append("".join(tokens))
    return "\n".join(fixed_lines)


def _patch_ctk_widgets_for_rtl():
    def patch_text_kwarg(cls):
        original_init = cls.__init__
        original_configure = cls.configure

        def new_init(self, *args, **kwargs):
            if "text" in kwargs:
                kwargs["text"] = fix_rtl_word_order(kwargs["text"])
            original_init(self, *args, **kwargs)

        def new_configure(self, *args, **kwargs):
            if "text" in kwargs:
                kwargs["text"] = fix_rtl_word_order(kwargs["text"])
            return original_configure(self, *args, **kwargs)

        cls.__init__ = new_init
        cls.configure = new_configure

    for widget_cls in (ctk.CTkLabel, ctk.CTkButton, ctk.CTkCheckBox, ctk.CTkRadioButton):
        patch_text_kwarg(widget_cls)

    # CTkSegmentedButton (LivePreviewFrame's קטן/בינוני/גדול font-size control) is deliberately
    # NOT patched: its `values` list is used as DATA, not just a label - FONT_SIZES[value] is
    # looked up directly by whatever string the segmented button reports as selected. A single
    # word's word-order "reversal" is a no-op anyway (a 1-element list reversed is itself), so
    # there's nothing to fix there regardless.

    # CTkTextbox.insert() is patched too, with an opt-out: two textboxes are genuinely EDITABLE
    # user input read back via .get() and reused as data (the text-utility tool's input box, and
    # the Subtitle Editor's correction textbox) - those set `box._rtl_raw = True` right after
    # construction to skip the fix entirely and stay in plain logical order, since live-typing
    # into a word-order-swapped buffer has no well-defined "correct" behavior to preserve.
    original_textbox_insert = ctk.CTkTextbox.insert

    def new_textbox_insert(self, index, text, *args, **kwargs):
        if not getattr(self, "_rtl_raw", False):
            text = fix_rtl_word_order(text)
        return original_textbox_insert(self, index, text, *args, **kwargs)

    ctk.CTkTextbox.insert = new_textbox_insert


_patch_ctk_widgets_for_rtl()


# --------------------------
# Configuration & Setup
# --------------------------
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


def rtl_mirror_indicator(widget):
    """Mirror a CTkCheckBox/CTkRadioButton's internal layout for RTL. customtkinter always
    grids the checkbox/radio indicator at column 0 (the left) and its text at column 2
    (extending rightward) - correct for an LTR UI, but backwards for a right-to-left Hebrew
    one, where the indicator belongs on the side a Hebrew reader's eye reaches last (the
    left), with the label reading rightward from it. There's no public constructor option for
    this, so this re-grids the same two internal widgets customtkinter already created."""
    try:
        widget._canvas.grid(row=0, column=2)
        widget._text_label.grid(row=0, column=0, sticky="e")
        widget.grid_columnconfigure(0, weight=1)
        widget.grid_columnconfigure(2, weight=0)
    except Exception as e:
        logging.error(f"Failed to RTL-mirror indicator widget: {e}")
    return widget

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

# --------------------------
# Premium Dark Theme Palette
# --------------------------
class Theme:
    BG = "#0B0C10"
    CARD = "#15161F"
    CARD_ALT = "#1B1C28"
    BORDER = "#262838"
    BORDER_ACCENT = "#00C2FF"
    ACCENT_BLUE = "#00C2FF"
    ACCENT_BLUE_HOVER = "#009FD6"
    ACCENT_PURPLE = "#7B2FFF"
    ACCENT_PURPLE_HOVER = "#611FD9"
    SUCCESS = "#2ED573"
    WARNING = "#FFB020"
    DANGER = "#FF4757"
    DANGER_HOVER = "#D8384A"
    TEXT_PRIMARY = "#F4F5F9"
    TEXT_MUTED = "#8B8D9B"
    NEUTRAL = "#3A3C4C"
    NEUTRAL_HOVER = "#2A2C38"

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


_APP_INSTANCE = None  # set once AnimeTranslatorApp.__init__ finishes, so the safety-net hooks
                      # below can show the user an actual dialog instead of only ever writing
                      # to error_log.txt, which nobody but a developer would think to open
_last_crash_dialog_time = 0.0
_CRASH_DIALOG_MIN_INTERVAL_SECONDS = 10  # avoid a dialog storm if failures repeat in a tight loop


def _show_crash_dialog(context, exc_value):
    """Surface an unexpected/unhandled error to the user as a real dialog, not just a line in a
    log file. Rate-limited and best-effort: if Tk itself is in a bad state this must never raise
    and take down the process it's trying to protect."""
    global _last_crash_dialog_time
    now = time.time()
    if now - _last_crash_dialog_time < _CRASH_DIALOG_MIN_INTERVAL_SECONDS:
        return
    _last_crash_dialog_time = now

    def _show():
        try:
            messagebox.showerror(
                "שגיאה לא צפויה",
                f"אירעה שגיאה לא צפויה ({context}).\n\n{exc_value}\n\n"
                f"הפרטים המלאים נשמרו ב-{LOG_FILE}. האפליקציה ממשיכה לפעול."
            )
        except Exception:
            pass

    if _APP_INSTANCE is not None:
        try:
            _APP_INSTANCE.after(0, _show)
        except Exception:
            pass


def _log_uncaught_exception(exc_type, exc_value, exc_tb):
    """Last-resort safety net for the main thread. Python's default top-level exception
    handler only ever prints to stderr - it never calls into the logging module - so any
    exception that reaches it (e.g. during startup, before the Tk mainloop/its callback
    handler below is even running) would leave zero trace in error_log.txt. This is exactly
    how a run can appear to silently die/freeze with nothing in the log to explain why."""
    if issubclass(exc_type, KeyboardInterrupt):
        sys.__excepthook__(exc_type, exc_value, exc_tb)
        return
    logging.error("Uncaught exception (main thread)", exc_info=(exc_type, exc_value, exc_tb))
    _show_crash_dialog("main thread", exc_value)


sys.excepthook = _log_uncaught_exception


def _log_thread_exception(args):
    """Same safety net as _log_uncaught_exception, for background threads (the batch worker
    started by _start_batch). threading's own default excepthook has the identical gap -
    stderr only, never logged - and _run_batch's per-item try/except doesn't cover code
    that runs before/after that loop (e.g. queue setup, the final self.after(0, ...) hop)."""
    thread_name = args.thread.name if args.thread else "?"
    logging.error(
        f"Uncaught exception in thread '{thread_name}'",
        exc_info=(args.exc_type, args.exc_value, args.exc_traceback)
    )
    _show_crash_dialog(f"thread '{thread_name}'", args.exc_value)


threading.excepthook = _log_thread_exception

if RTL_SHAPING_AVAILABLE:
    logging.debug("RTL shaping (python-bidi + arabic-reshaper) available - live preview will render Hebrew correctly")
else:
    # Not fatal (shape_rtl_for_raster degrades to returning the raw string), but silent
    # degradation here is exactly how "the Hebrew preview is backwards again" bugs come back
    # in a packaged build where a dependency quietly failed to bundle - surface it loudly.
    logging.error("RTL shaping NOT available (bidi/arabic_reshaper failed to import) - live preview Hebrew text will render backwards")

# CustomTkinter Setup
ctk.set_appearance_mode("dark")
ctk.set_default_color_theme("blue")

# Add NVIDIA CUDA libs to PATH
if sys.platform == "win32":
    import site
    site_packages = site.getsitepackages()
    for pkg in site_packages:
        nvidia_path = os.path.join(pkg, "nvidia")
        if os.path.exists(nvidia_path):
            for root, dirs, files in os.walk(nvidia_path):
                if "bin" in dirs:
                    bin_path = os.path.join(root, "bin")
                    os.environ["PATH"] = bin_path + os.pathsep + os.environ["PATH"]


# --------------------------
# Helper Classes & Functions
# --------------------------
class BatchCancelled(Exception):
    """Raised to unwind out of a single-file translation when the user cancels the batch."""
    pass


class Settings:
    DEFAULTS = {
        "device": "cuda",
        "model": "gemma2:9b",  # sole supported translation model since 2026-07-18. deepseek-r1:8b
                               # (the previous default) was confirmed in practice to be unreliable
                               # for Hebrew output on this pipeline - frequent Chinese/Russian token
                               # leakage into the Hebrew translation, occasional empty responses,
                               # and - since it's a reasoning model that emits <think> blocks - it
                               # could trigger a real Ollama-side crash ("model produced output
                               # that does not match the expected peg-native format", HTTP 500)
                               # under this app's system-prompt-heavy translation calls. gemma2:9b
                               # is not a reasoning model (no <think> blocks) and produced clean,
                               # correct Hebrew translations in direct testing against the same
                               # prompts. Removed from the model dropdown entirely (see
                               # SettingsFrame's model_card) rather than merely re-defaulted, so a
                               # stray click can't silently regress translation quality/stability.
        "output_mode": "next_to_video",
        "output_folder": "",
        "subtitle_pos": 80,
        "first_launch": True,
        "disclaimer_accepted": False,
        "manual_review_enabled": False,
        "enable_critic_stage": False,  # dual-stage ensemble: same Ollama model re-run with a
                                       # dedicated proofreading-only prompt after Stage-1 translates.
                                       # Off by default since 2026-07-17: the critic stage sends the
                                       # largest/most complex prompts this app makes, and they were
                                       # disproportionately responsible for triggering a peg-parser
                                       # crash bug in Ollama's own <think> handling (see
                                       # common_chat_peg_parse in Ollama's server log) that caused
                                       # HTTP 500s and, in sustained runs, full request hangs.
        "enable_fluency_check": True,  # local dictaBERT pseudo-perplexity pass flagging unnatural
                                       # Hebrew phrasing for one bounded auto-retry
        "vision_model": "qwen2.5vl:7b",  # local vision model for the gender-context pass, see
                                          # VISION_HINT_VALIDITY_SECONDS
        "enable_vision_context": False,  # staged frame-analysis pass feeding soft gender hints
                                        # into the translation prompt, see _run_vision_pass. Off
                                        # by default since 2026-07-26 (user report): a real
                                        # 653-line/86-checkpoint episode spent ~8 of its ~22 total
                                        # processing minutes here alone - the single biggest time
                                        # cost in the whole pipeline, for a SUPPLEMENTARY gender
                                        # signal (the text-only grammar/gender-agreement checks in
                                        # _translate_batch - looks_like_gender_mismatch,
                                        # HebrewFluencyScorer - run regardless and are what
                                        # actually keeps Hebrew output correct). Still available
                                        # as a toggle in Settings for anyone who wants the extra
                                        # accuracy and can spare the time.
        "enable_sign_translation": False,  # EasyOCR sign/on-screen-text detection + translation
                                           # pass, see _run_sign_ocr_pass. Off by default: unlike
                                           # the vision pass, this adds real, multi-minute time to
                                           # a full episode (see OCR_SCAN_INTERVAL_SECONDS) and
                                           # only affects the Netflix-style hardsub export mode.
        "max_signs_per_file": 15,  # hard cap on how many detected signs actually get an Ollama
                                    # translation call, see _translate_sign_texts. Confirmed
                                    # necessary in practice (2026-07-17): an OP/ED credits
                                    # sequence alone produced 44 individually-detected "signs"
                                    # (each staff name/role is its own short-lived text overlay)
                                    # in just the first 2 minutes of a real episode, at ~4-17s
                                    # per Ollama call - over 5 minutes spent translating credits
                                    # nobody wants translated as if they were in-story signs.
    }

    @staticmethod
    def load():
        if not os.path.exists(HISTORY_FILE):
            return Settings.DEFAULTS.copy()
        try:
            with open(HISTORY_FILE, "r", encoding="utf-8") as f:
                saved = json.load(f)
                return {**Settings.DEFAULTS, **saved}
        except Exception as e:
            logging.error(f"Failed to load settings: {e}")
            return Settings.DEFAULTS.copy()

    @staticmethod
    def save(settings):
        try:
            with open(HISTORY_FILE, "w", encoding="utf-8") as f:
                json.dump(settings, f, ensure_ascii=False, indent=2)
        except Exception as e:
            logging.error(f"Failed to save settings: {e}")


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


class CharacterRegistry:
    """Tracks character names -> detected Hebrew gender (זכר/נקבה) across a single file's
    translation run. Ollama reports newly-identified characters at the end of each batch (a
    trailing 'דמויות: name=gender; ...' line - see _parse_batch_response), and this merges them
    into a running registry that gets fed back as context on every LATER batch (see
    _build_batch_user_content). This is what keeps a character's gender consistent for the rest
    of the episode instead of the model re-guessing blind, independently, batch by batch."""

    _ENTRY_RE = re.compile(r'([^=;,\n]+?)\s*=\s*(זכר|נקבה)')

    def __init__(self, genders=None):
        self._genders = dict(genders) if genders else {}

    def update_from_report(self, report_text):
        if not report_text:
            return
        for name, gender in self._ENTRY_RE.findall(report_text):
            name = name.strip()
            if name:
                self._genders[name] = gender

    def as_context_text(self):
        if not self._genders:
            return None
        return "; ".join(f"{name}={gender}" for name, gender in self._genders.items())

    def to_dict(self):
        return dict(self._genders)


# Heuristic, not a full Hebrew parser: flags the single most common and clearest gender-
# agreement mistake a local model makes - a masculine 3rd-person pronoun (הוא/הם) immediately
# followed by a verb carrying a FEMININE suffix (past tense "-ה", present/participle "-ת"), e.g.
# "הוא לא קיבלה". Short words are excluded (\S{3,}) to skip common non-verb ה/ת-final words
# (זה, לה, את...) that would otherwise false-positive. A false positive here only costs one
# cheap extra Ollama call (see _auto_correct_gender) that returns the line unchanged if it was
# already correct - so a heuristic that over-triggers slightly is safe, not just tolerated.
_GENDER_MISMATCH_RE = re.compile(r'\b(?:הוא|הם)\b(?:\s+לא)?\s+\S{3,}[הת]\b')


def looks_like_gender_mismatch(hebrew_text):
    return bool(_GENDER_MISMATCH_RE.search(hebrew_text))


class ThermalMonitor:
    # Real overheating starting point for a consumer CPU or NVIDIA GPU under sustained load -
    # both commonly throttle somewhere in the high 80s/low 90s, so this sits below that with
    # margin to actually mean something rather than reacting only once throttling has begun.
    UNSAFE_TEMP_C = 85

    @staticmethod
    def get_temp():
        temps = []
        # Not implemented on Windows at all in most psutil builds (confirmed empirically,
        # 2026-07-26: hasattr(psutil, 'sensors_temperatures') itself is False here) - wrapped in
        # try/except anyway since psutil's actual behavior varies by build/platform, and this
        # must never be able to raise into is_safe()'s caller.
        if hasattr(psutil, "sensors_temperatures"):
            try:
                for _name, entries in psutil.sensors_temperatures().items():
                    for entry in entries:
                        temps.append(entry.current)
            except Exception:
                pass
        # The actually-available, meaningful signal on this app's target hardware: this app's
        # own heavy-load steps (FFmpeg NVENC hardsub encoding, Whisper CUDA transcription) are
        # GPU-bound, not CPU-bound, and GPU temperature IS queryable via nvidia-smi on Windows
        # even though psutil's CPU sensor path above is not - see _query_nvidia_gpu_temp.
        gpu_temp = _query_nvidia_gpu_temp()
        if gpu_temp is not None:
            temps.append(gpu_temp)
        return max(temps) if temps else 40

    @staticmethod
    def is_safe():
        return ThermalMonitor.get_temp() < ThermalMonitor.UNSAFE_TEMP_C

    @staticmethod
    def is_battery_powered():
        try:
            battery = psutil.sensors_battery()
            return battery is not None and battery.power_plugged is False
        except Exception:
            return False


WHISPER_MODEL_ORDER = ["tiny", "base", "small", "medium", "large-v3"]
LAPTOP_BATTERY_MAX_MODEL = "small"

# Cross-hardware compatibility: the app used to hard-require CUDA at startup (see the old
# show_critical_gpu_error gate, now removed) and hardcode device="cuda"/compute_type="float16"
# everywhere. It now detects the real hardware per-machine (HardwareProfile.whisper_backend)
# and runs on CPU (int8) when no usable GPU is present, so it can actually be handed to someone
# without an RTX card instead of refusing to launch.
CPU_AUTO_TUNE_MODEL = "small"  # default auto-picked model with no GPU - memory is rarely the
                               # constraint on CPU, raw compute speed is; "the biggest model
                               # that technically fits in RAM" could run many times slower
                               # than realtime. Manual mode can still pick a bigger model.

WHISPER_MODEL_REQUIREMENTS = {
    "tiny":     {"vram_gb": 1, "ram_gb": 2},
    "base":     {"vram_gb": 1, "ram_gb": 2},
    "small":    {"vram_gb": 2, "ram_gb": 4},
    "medium":   {"vram_gb": 5, "ram_gb": 8},
    # Real-world faster-whisper large-v3 (float16, CUDA) usage is ~6-8GB, not 10 - the old
    # figure silently downgraded capable 10-12GB cards (e.g. an RTX 4070) to "medium" any time
    # a couple GB of VRAM was already claimed by the desktop/browser/etc., which is the normal
    # case on a real machine, not a rare exception.
    "large-v3": {"vram_gb": 8, "ram_gb": 16},
}
WHISPER_MODEL_DISPLAY_HE = {
    "tiny": "Tiny (הכי מהיר, פחות מדויק)",
    "base": "Base",
    "small": "Small",
    "medium": "Medium",
    "large-v3": "Large-v3 (המדויק ביותר, דורש חומרה חזקה)",
}


def _query_nvidia_smi():
    """Ask nvidia-smi directly for the GPU name + total/free VRAM. This works regardless of
    which torch/ctranslate2 build happens to be installed, since it talks to the driver
    directly. Free VRAM is queried live (not cached) so a game or other GPU app already
    holding memory is correctly accounted for before we decide how big a model to load."""
    try:
        creationflags = subprocess.CREATE_NO_WINDOW if sys.platform == "win32" else 0
        result = subprocess.run(
            ["nvidia-smi", "--query-gpu=name,memory.total,memory.free", "--format=csv,noheader,nounits"],
            capture_output=True, text=True, timeout=5, creationflags=creationflags
        )
        if result.returncode == 0 and result.stdout.strip():
            name, vram_total_mb, vram_free_mb = [p.strip() for p in result.stdout.strip().splitlines()[0].split(",")]
            return name, float(vram_total_mb) / 1024, float(vram_free_mb) / 1024
    except Exception:
        pass
    return None, None, None


def _query_nvidia_gpu_temp():
    """GPU die temperature in °C via nvidia-smi, or None if unavailable/no NVIDIA GPU. Separate
    from _query_nvidia_smi (VRAM/name) since it's called from a different place (ThermalMonitor,
    see below) for a different reason - this app's actual heavy-load bottleneck (FFmpeg NVENC
    encoding, Whisper CUDA inference) is GPU-bound, not CPU-bound, so GPU temperature is the
    thermally meaningful signal, and psutil.sensors_temperatures() (ThermalMonitor's only other
    source) is not implemented on Windows at all - confirmed empirically (2026-07-26): even
    hasattr(psutil, 'sensors_temperatures') is False on this platform/psutil build, so
    ThermalMonitor.get_temp() was silently returning its 40°C fallback forever, meaning
    is_safe() could never actually detect real overheating on Windows before this."""
    try:
        creationflags = subprocess.CREATE_NO_WINDOW if sys.platform == "win32" else 0
        result = subprocess.run(
            ["nvidia-smi", "--query-gpu=temperature.gpu", "--format=csv,noheader,nounits"],
            capture_output=True, text=True, timeout=5, creationflags=creationflags
        )
        if result.returncode == 0 and result.stdout.strip():
            return float(result.stdout.strip().splitlines()[0].strip())
    except Exception:
        pass
    return None


class HardwareProfile:
    """GPU-only hardware probe. faster-whisper actually runs on ctranslate2 (not raw torch), so
    ctranslate2's own CUDA device count is the authoritative signal for whether inference can
    use the GPU; torch is a secondary signal, and nvidia-smi supplies the display name/VRAM."""

    VRAM_SAFETY_MARGIN_GB = 1.5  # headroom left un-claimed so a concurrently running game/app
                                   # (or the desktop compositor) never gets starved of VRAM

    @staticmethod
    def detect():
        profile = {
            "cuda_available": False, "cpu_count": os.cpu_count() or 4,
            "ram_gb": 8.0, "vram_gb": 0.0, "vram_free_gb": 0.0, "gpu_name": None,
        }
        try:
            profile["ram_gb"] = psutil.virtual_memory().total / (1024 ** 3)
        except Exception as e:
            logging.error(f"RAM detection failed, assuming 8GB: {e}")

        gpu_name, smi_vram_total_gb, smi_vram_free_gb = _query_nvidia_smi()
        if gpu_name:
            profile["gpu_name"] = gpu_name
            profile["vram_gb"] = smi_vram_total_gb or 0.0
            profile["vram_free_gb"] = smi_vram_free_gb if smi_vram_free_gb is not None else profile["vram_gb"]

        ct2_cuda = False
        try:
            import ctranslate2
            ct2_cuda = ctranslate2.get_cuda_device_count() > 0
        except Exception as e:
            logging.error(f"ctranslate2 CUDA device check failed: {e}")

        torch_cuda = False
        try:
            import torch
            torch_cuda = bool(torch.cuda.is_available())
            if torch_cuda:
                if not profile["vram_gb"]:
                    profile["vram_gb"] = torch.cuda.get_device_properties(0).total_memory / (1024 ** 3)
                if not profile["vram_free_gb"]:
                    try:
                        free_bytes, _total_bytes = torch.cuda.mem_get_info(0)
                        profile["vram_free_gb"] = free_bytes / (1024 ** 3)
                    except Exception:
                        profile["vram_free_gb"] = profile["vram_gb"]
                if not profile["gpu_name"]:
                    profile["gpu_name"] = torch.cuda.get_device_name(0)
        except Exception as e:
            logging.error(f"torch CUDA check failed: {e}")

        # Either backend actually being able to use CUDA is what matters for real inference.
        profile["cuda_available"] = ct2_cuda or torch_cuda
        return profile

    @staticmethod
    def refresh_free_vram(profile):
        """Re-query just the live free-VRAM figure (cheap, ~tens of ms). Called right before
        loading each Whisper model in a batch, since VRAM usage can shift between when the
        batch was queued and when file #5 actually starts (e.g. the user launched a game)."""
        _name, _total, free_gb = _query_nvidia_smi()
        if free_gb is not None:
            profile["vram_free_gb"] = free_gb
        return profile

    @staticmethod
    def whisper_backend(profile):
        """(device, compute_type) for faster-whisper, chosen from the detected hardware -
        CUDA+float16 when a usable GPU is present (float16 is what engages NVIDIA Tensor
        Cores), otherwise CPU+int8 (ctranslate2's efficient, universally-supported CPU
        compute type). This is the single place that decides GPU vs CPU for Whisper - nothing
        else in the app should hardcode "cuda" or "cpu"."""
        if profile.get("cuda_available"):
            return "cuda", "float16"
        return "cpu", "int8"

    @staticmethod
    def select_whisper_model(profile):
        """Smart Auto-Tune: on a GPU, pick the strongest Whisper model that FREE (not total)
        VRAM can safely run, minus a safety margin, so a concurrently running game or app
        never gets starved of VRAM by this app claiming memory that looks free at startup but
        isn't by the time a later file in the batch loads its model. GPU thresholds are read
        from WHISPER_MODEL_REQUIREMENTS - the same table meets_requirements() checks - so the
        auto-tune ladder and the manual-mode gate can never silently disagree with each other.
        On CPU, memory is rarely the real constraint - compute speed is - so this defaults to
        a fast, safe model (CPU_AUTO_TUNE_MODEL) rather than the biggest one that technically
        fits in RAM."""
        if not profile.get("cuda_available"):
            ram = profile.get("ram_gb", 0)
            if ram < WHISPER_MODEL_REQUIREMENTS["base"]["ram_gb"]:
                return "tiny"
            return CPU_AUTO_TUNE_MODEL if ram >= WHISPER_MODEL_REQUIREMENTS[CPU_AUTO_TUNE_MODEL]["ram_gb"] else "base"

        available = max(0.0, profile.get("vram_free_gb", profile["vram_gb"]) - HardwareProfile.VRAM_SAFETY_MARGIN_GB)
        for model_size in reversed(WHISPER_MODEL_ORDER):
            if available >= WHISPER_MODEL_REQUIREMENTS[model_size]["vram_gb"]:
                return model_size
        return WHISPER_MODEL_ORDER[0]

    @staticmethod
    def meets_requirements(profile, model_size):
        """Whether the current hardware clears the minimum bar for a manually-picked model
        size. On a GPU this checks FREE VRAM (minus safety margin) - free rather than total so
        a card already busy with a game or another app is correctly reported as unable to fit
        a big model. On CPU this checks total system RAM instead (there is no VRAM to check),
        purely as a memory-feasibility floor - it does not promise the model will run fast."""
        req = WHISPER_MODEL_REQUIREMENTS.get(model_size)
        if not req:
            return True
        if not profile.get("cuda_available"):
            return profile.get("ram_gb", 0) >= req["ram_gb"]
        available = max(0.0, profile.get("vram_free_gb", profile["vram_gb"]) - HardwareProfile.VRAM_SAFETY_MARGIN_GB)
        return available >= req["vram_gb"]

    @staticmethod
    def ffmpeg_extra_args(profile):
        """Cap FFmpeg's thread count so a long background batch never saturates every CPU
        core - always leaving at least 2 cores free for the foreground app (e.g. a game),
        not just on machines that already qualify as "low spec". This only throttles
        FFmpeg's own CPU-side encoding work, never the GPU Whisper engine."""
        cpu_count = profile["cpu_count"]
        capped = max(1, cpu_count - 2) if cpu_count > 2 else 1
        return ["-threads", str(capped)]

    @staticmethod
    def is_low_spec(profile):
        return profile["cpu_count"] <= 4 or profile["ram_gb"] < 8

    @staticmethod
    def release_gpu_memory():
        # gc.collect() (a full generational sweep) is what lets torch's CUDA allocator actually
        # reclaim device memory afterward - it needs every Python reference to a tensor/model
        # dropped first, which is the whole reason this is called after Whisper/EasyOCR/etc. On
        # a CPU-only machine there is no CUDA cache to reclaim, so paying for that full sweep at
        # every one of this function's several call sites per file accomplishes nothing - skip
        # it there (this app must run acceptably on hardware with no NVIDIA GPU at all, not just
        # the RTX 4070 it's mainly been tested on) and let Python's own generational GC run on
        # its normal schedule instead. Zero behavior change on a CUDA machine - same gc.collect()
        # + empty_cache() as before.
        try:
            import torch
            cuda_available = torch.cuda.is_available()
        except Exception:
            cuda_available = False
        if not cuda_available:
            return
        gc.collect()
        try:
            torch.cuda.empty_cache()
        except Exception:
            pass


class SleepGuard:
    """Keeps Windows from sleeping (or turning off the display) while a batch is running."""
    ES_CONTINUOUS = 0x80000000
    ES_SYSTEM_REQUIRED = 0x00000001
    ES_DISPLAY_REQUIRED = 0x00000002

    @classmethod
    def prevent_sleep(cls):
        if sys.platform != "win32":
            return
        try:
            import ctypes
            ctypes.windll.kernel32.SetThreadExecutionState(
                cls.ES_CONTINUOUS | cls.ES_SYSTEM_REQUIRED | cls.ES_DISPLAY_REQUIRED
            )
        except Exception as e:
            logging.error(f"Failed to prevent system sleep: {e}")

    @classmethod
    def allow_sleep(cls):
        if sys.platform != "win32":
            return
        try:
            import ctypes
            ctypes.windll.kernel32.SetThreadExecutionState(cls.ES_CONTINUOUS)
        except Exception as e:
            logging.error(f"Failed to restore normal sleep behavior: {e}")


class ConsoleGuard:
    """Best-effort mitigation for python.exe dying when the terminal/remote-desktop session
    hosting it hiccups (e.g. a RustDesk disconnect taking the VS Code integrated terminal down
    with it). Registers a Windows console control handler that reports every control event
    (CTRL_C, CTRL_BREAK, and the console closing/logoff/shutdown) as "handled" instead of
    letting Python's default handling tear the process down immediately.

    Honest limitation, by Windows design, not a gap in this code: for an ACTUAL console
    close/logoff/shutdown, the OS grants the process only a few seconds after the handler
    returns before force-killing it regardless of what the handler does - so a runaway process
    can never block a real shutdown/logoff forever, and no amount of user-mode code can change
    that. What this DOES fix is a transient/spurious control signal forwarded through a flaky
    remote session (e.g. a stray Ctrl+C reaching this process even though the console itself
    never really closed) that would otherwise kill the whole app outright. For a python.exe
    process whose lifetime must be fully independent of the launching terminal, the only
    complete fix is to not attach a console to begin with - launch via pythonw.exe (or a
    detached Start-Process) instead of python.exe from an interactive terminal."""

    _handler_ref = None  # must keep the ctypes callback object alive - if it's GC'd, Windows
                          # calling it on the next control event crashes the process outright

    @classmethod
    def install(cls):
        if sys.platform != "win32":
            return
        try:
            import ctypes
            handler_type = ctypes.WINFUNCTYPE(ctypes.c_int, ctypes.c_uint)

            def _handler(ctrl_type):
                logging.warning(f"Console control event received (type={ctrl_type}) - reporting as handled")
                return 1  # TRUE - "handled"; does not override the OS's own force-kill grace period

            cls._handler_ref = handler_type(_handler)
            if not ctypes.windll.kernel32.SetConsoleCtrlHandler(cls._handler_ref, 1):
                logging.error("Failed to register console control handler")
        except Exception as e:
            logging.error(f"Failed to install ConsoleGuard: {e}")





# --------------------------
# Genre Detection & Translation Tone
# --------------------------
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


# Matches HTML-style (<i>, <b>, <font face=... size=... color=...>) or ASS override
# ({\i1}, {\an7}, {\c&H...&}) tags ANYWHERE in a subtitle line, not just at its edges - FFmpeg's
# own ASS-to-SRT conversion (used by the embedded-subtitle fast path) re-encodes the source
# ASS's inline font/size/color styling as exactly this kind of pseudo-HTML. Earlier this app
# peeled off only LEADING/TRAILING tag runs and reattached them verbatim after translation, on
# the assumption every player/libass would render them - in practice neither does: libass has no
# idea what a bare <font face="..."> tag means (ASS wants {\...} override codes), and most SRT
# players don't support the face=/size= attributes FFmpeg emits, so the tags surfaced as literal
# garbage text over the video instead of real styling. The app already applies one deliberate,
# uniform "Netflix style" (see create_netflix_style_ass/SUBTITLE_COLOR_HEX) to every line, so
# per-line source styling was never going to be honored anyway - stripping it outright, wherever
# it appears, is simpler and actually fixes what the user sees.
_ANY_TAG_RE = re.compile(r'<[^>]+>|\{\\[^}]*\}')


def strip_all_tags(text):
    """Remove every HTML-style/ASS-override tag from text and collapse the whitespace left
    behind, so the app's own uniform subtitle style is never fought by decorative markup from
    the source track."""
    return re.sub(r'\s+', ' ', _ANY_TAG_RE.sub('', text)).strip()


# Closed set of Japanese-honorific-derived family address terms that English fansub tracks
# commonly carry through untranslated or loosely rendered (Onii-chan/Aniki -> "Big Brother",
# Onee-chan -> "Big Sister", etc.), plus the exact dialectal/toddler-speech spelling ("Big
# Bwudder") confirmed in a real episode's source track. Pre-substituted with the already-correct
# Hebrew term wrapped in square brackets - the SAME "preserve exactly, don't touch" convention
# _HARDENING_RULES_HE already teaches the model for ASS/HTML tags - rather than trusting the
# translation model's own judgment call on every occurrence. Added 2026-07-17 after live-testing
# showed the grammar-rule prompt instruction alone (see _GRAMMAR_RULES_HE rule 5) was still
# unreliable on a genuinely weak local model: on the same 4 real test lines, "Onee-chan" still
# came back as a garbled invented word instead of "אחותי", and "Big Brother" as "אב גדול" (a
# wrong relation - father instead of brother) even with the explicit rule in place. A closed,
# deterministic substitution for this specific known-term class is far more reliable than
# hoping an 8B-parameter model gets a nuanced address-term mapping right every single time.
_ADDRESS_TERM_RE_MAP = [
    (re.compile(r'\bBig\s+Bwudder\b', re.IGNORECASE), "אח גדול"),
    (re.compile(r'\bBig\s+Brother\b', re.IGNORECASE), "אח גדול"),
    (re.compile(r'\bBig\s+Bro\b', re.IGNORECASE), "אח גדול"),
    (re.compile(r'\bOnii-?chan\b', re.IGNORECASE), "אח גדול"),
    (re.compile(r'\bOnii-?san\b', re.IGNORECASE), "אח גדול"),
    (re.compile(r'\bAniki\b', re.IGNORECASE), "אח גדול"),
    (re.compile(r'\bBig\s+Sister\b', re.IGNORECASE), "אחותי"),
    (re.compile(r'\bBig\s+Sis\b', re.IGNORECASE), "אחותי"),
    (re.compile(r'\bOnee-?chan\b', re.IGNORECASE), "אחותי"),
    (re.compile(r'\bOnee-?san\b', re.IGNORECASE), "אחותי"),
]


def mark_known_address_terms(text):
    """Pre-substitutes known family address terms (see _ADDRESS_TERM_RE_MAP) with their
    already-correct Hebrew form, wrapped in square brackets so _build_system_prompt can tell
    the model to keep the content and drop only the brackets - see the instruction added
    alongside the existing tag-preservation rule in _HARDENING_RULES_HE."""
    for pattern, hebrew in _ADDRESS_TERM_RE_MAP:
        text = pattern.sub(f"[{hebrew}]", text)
    return text


def format_rate_eta_suffix(lines_per_min, done, total):
    """Pure formatting/math for the translation-phase status line's rate+ETA suffix - split out
    from _on_translate_progress's closure (see _process_single_file) specifically so this part
    (the actual calculation, the part most likely to have an off-by-one/rounding bug) is
    unit-testable on its own, separate from the closure's stateful timing/throttle bookkeeping
    which needs a live run to exercise. Returns "" (no suffix) if there's no rate yet - callers
    should append the result directly to their existing status string."""
    if not lines_per_min or lines_per_min <= 0:
        return ""
    suffix = f" | {lines_per_min:.0f} שורות/דקה"
    remaining = max(0, total - done)
    if remaining > 0:
        eta_minutes = remaining / lines_per_min
        eta_text = "פחות מדקה" if eta_minutes < 1 else f"כ-{round(eta_minutes)} דק'"
        suffix += f" | נותרו {eta_text}"
    return suffix


MAX_SUBTITLE_LINE_LENGTH = 40  # readability cap for on-screen subtitle width - see split_long_line

_LINE_SPLIT_PUNCTUATION_CHARS = ",.;:!?-–—"  # break points preferred over a hard mid-word cut


def _split_long_word(word, max_length):
    """A single WORD (no internal whitespace) longer than max_length has no whitespace to
    break on at all. Prefer splitting right after the LAST punctuation mark still within the
    length budget - a natural break a reader already expects (e.g. a hyphenated or comma-
    joined compound) - over an arbitrary mid-word cut. Only falls back to a hard cut, with a
    trailing hyphen marking the word continues, when the word has no usable punctuation."""
    pieces = []
    remaining = word
    while len(remaining) > max_length:
        window = remaining[:max_length]
        break_at = max((window.rfind(ch) for ch in _LINE_SPLIT_PUNCTUATION_CHARS), default=-1)
        if break_at > 0:
            pieces.append(remaining[:break_at + 1])
            remaining = remaining[break_at + 1:]
        else:
            # Reserve one character of the budget for the trailing hyphen so the piece +
            # hyphen together still respect max_length, not max_length + 1.
            pieces.append(remaining[:max_length - 1] + "-")
            remaining = remaining[max_length - 1:]
    if remaining:
        pieces.append(remaining)
    return pieces


def split_long_line(text, max_length=MAX_SUBTITLE_LINE_LENGTH):
    """Greedy word-wrap of `text` into lines of at most max_length characters, for on-screen
    subtitle readability. Breaks ONLY at whitespace - a word is never cut mid-way - except the
    one unavoidable case of a single word alone longer than max_length, delegated to
    _split_long_word above. Never emits an empty line for blank/whitespace-only input; never
    inserts an empty line as a side effect of splitting (only the collected, non-empty pieces
    are appended). Pure text logic - Python string ops are always safe on Hebrew regardless of
    its RTL on-screen rendering, since storage order is logical, not visual (the codebase's
    other RTL fixes, e.g. fix_rtl_word_order, address a Tk WIDGET rendering quirk, not string
    processing - unrelated concern, doesn't apply here)."""
    if not text:
        return [""]
    text = text.strip()
    if not text:
        return [""]

    words = text.split()
    lines = []
    current = ""

    for word in words:
        if len(word) > max_length:
            if current:
                lines.append(current)
                current = ""
            lines.extend(_split_long_word(word, max_length))
            continue

        candidate = f"{current} {word}" if current else word
        if len(candidate) <= max_length:
            current = candidate
        else:
            lines.append(current)
            current = word

    if current:
        lines.append(current)

    return lines


def force_rtl_base_direction(text):
    """Wrap the whole line in an explicit Unicode RIGHT-TO-LEFT EMBEDDING (U+202B) ... POP
    DIRECTIONAL FORMATTING (U+202C) pair, instead of only a leading RIGHT-TO-LEFT MARK (U+200F).
    A bare mark is a "weak" character that merely influences how NEUTRAL characters near it get
    resolved by the Unicode Bidi Algorithm - real-world reports showed punctuation (periods,
    question marks) mid-line still escaping to the wrong side under some renderers, because a
    single weak mark isn't a strong enough directive for every one of them. An RLE/PDF pair is
    an explicit EMBEDDING: everything between the two controls is unconditionally treated as one
    right-to-left run, which is the stronger, standard fix professional Hebrew/Arabic subtitle
    pipelines use specifically because it can't be reinterpreted by a renderer's own paragraph-
    direction guess the way a bare mark can."""
    return chr(0x202B) + text + chr(0x202C)  # RLE ... PDF


def shape_for_treeview_column(text):
    """Both fixes ttk.Treeview needs for a Hebrew-containing cell, composed in the right order:
    fix_rtl_word_order() first (corrects WORD order for Tk's own reversal bug), then
    force_rtl_base_direction() wrapping the already-correctly-ordered result (an explicit RLE/
    PDF embedding, not just fix_rtl_word_order's token anchoring, so trailing sentence
    punctuation - a "?"/"!" ending a line - can't get resolved to the wrong visual side by
    Treeview's own text layout the way a bare/no directional hint can, confirmed in real use,
    2026-07-25: fix_rtl_word_order alone verified correct at the string level, i.e. this was a
    Treeview rendering-of-an-already-correct-string issue, not a word-order bug). Order matters:
    running fix_rtl_word_order on text that already has RLE/PDF control characters in it was not
    tested and is not assumed safe, so the embedding always goes on LAST, around the finished
    result, never before it.

    force_rtl_base_direction wraps UNCONDITIONALLY (it has no Hebrew check of its own - every
    line in the video-export path it was built for is Hebrew by definition, so that never
    mattered there), but the "source" column this also runs on is usually pure English - forcing
    an RTL embedding onto an English-only line has no proven need and no precedent in this
    codebase, so it's skipped whenever there's no Hebrew in the text at all, same condition
    fix_rtl_word_order already uses internally."""
    if not text or not _HEBREW_CHAR_RE.search(text):
        return text
    return force_rtl_base_direction(fix_rtl_word_order(text))


# Common CJK ranges (Chinese Han ideographs 一-鿿, Hiragana/Katakana ぀-ヿ, Hangul 가-힯), plus
# Cyrillic (Ѐ-ӿ) and Arabic (؀-ۿ), plus a bare underscore - if translated Hebrew subtitle text
# still contains any of these, the "translation" is not actually translated (the model echoed
# the source language back, or hallucinated a stray word/token in full or mixed in with real
# Hebrew) and must never reach the final subtitle file. Cyrillic/Arabic were originally missing
# here (only wired into the separate soft flag_suspicious_translation heuristic below, which
# merely flags a line for human review instead of blocking it) - confirmed in real use as the
# exact reason a garbled Cyrillic word (rendered with Latin-lookalike glyphs, e.g. "cerogHя")
# slipped past every retry/cache guard in _translate_core/_translate_batch and shipped straight
# into a translated line. The underscore was added the same way for the same reason (2026-07-17):
# a leaked internal-looking fragment ("SR_", "_SR") shipped into a real subtitle ("אייל ו-SR_התר")
# because it was short enough (2 letters before the underscore) to slip past
# flag_suspicious_translation's separate 3+-letter Latin-word heuristic, which only flags for
# Manual Review anyway rather than blocking. A bare underscore never appears in legitimate
# Hebrew or English dialogue, so this is safe to treat as a hard signal, not just a soft flag -
# and every existing call site already gating on contains_foreign_script inherits the fix for
# free, with nothing else to change (the same precedent as the Cyrillic/Arabic addition above).
_FOREIGN_SCRIPT_RE = re.compile('[一-鿿぀-ヿ가-힯Ѐ-ӿ؀-ۿ]|_')

# This deny-list alone (specific bad Unicode blocks) has a real blind spot: a result written
# ENTIRELY in Latin letters - either a leftover English echo, or (confirmed live 2026-07-17
# via a validation run against a real anime clip) a phonetic transliteration spelled out in
# Latin letters instead of actual Hebrew script, e.g. "chein she-' Hokama yotzei, Kurena irá
# alaḥar..." - contains none of the blocked ranges above and sailed straight through as a
# "clean" translation. _HEBREW_RE/_LEFTOVER_LATIN_WORD_RE below add a POSITIVE check: a result
# is also rejected if it has real Latin-alphabet content (2+ words of 3+ letters, or one 6+
# letter word - the same threshold flag_suspicious_translation already used as a soft signal)
# AND contains no Hebrew letters at all. Deliberately conservative: a line that's mostly Hebrew
# with one embedded English name/acronym still passes here (that partial case is what the softer
# flag_suspicious_translation, below, is for) - only a translation with ZERO Hebrew content is
# hard-rejected, to avoid false-positive retry loops on otherwise-good lines.
_HEBREW_RE = re.compile('[א-ת]')
_LEFTOVER_LATIN_WORD_RE = re.compile(r'[A-Za-z]{3,}')


def contains_foreign_script(text):
    if _FOREIGN_SCRIPT_RE.search(text):
        return True
    if not _HEBREW_RE.search(text):
        latin_words = _LEFTOVER_LATIN_WORD_RE.findall(text)
        if len(latin_words) >= 2 or any(len(w) >= 6 for w in latin_words):
            return True
    return False


# Manual Review Mode (see AnimeTranslatorApp._run_manual_review): a SOFT quality flag that marks
# a translated line for human review instead of discarding it outright the way
# contains_foreign_script does. Cyrillic/Arabic are now also covered by _FOREIGN_SCRIPT_RE itself
# (so contains_foreign_script alone rejects/retries them too) - kept as an explicit first check
# here as well since it's cheap and self-documenting; the real added value of this function is
# flagging a leftover untranslated English word/phrase MIXED INTO an otherwise-real-Hebrew line -
# the partial-contamination case contains_foreign_script deliberately leaves alone (see its
# comment above) since hard-rejecting it would risk retry loops on lines that are mostly fine.
_CYRILLIC_RE = re.compile('[Ѐ-ӿ]')
_ARABIC_RE = re.compile('[؀-ۿ]')


def flag_suspicious_translation(hebrew_text):
    """True if a translated line looks like it needs a human's eyes before it ships - either a
    non-Hebrew script leaked into it, or it contains stray Latin words that read as "the model
    didn't actually translate this" rather than an intentional short loanword/acronym/name kept
    in its original script (a single short token like "OK" or a character's Latin-script name is
    common and NOT itself suspicious)."""
    if not hebrew_text:
        return False
    if _CYRILLIC_RE.search(hebrew_text) or _ARABIC_RE.search(hebrew_text):
        return True
    if contains_foreign_script(hebrew_text):
        return True
    latin_words = _LEFTOVER_LATIN_WORD_RE.findall(hebrew_text)
    return len(latin_words) >= 2 or any(len(w) >= 6 for w in latin_words)


# dictaBERT (dicta-il/dictabert, MIT) rather than the older heBERT - a plain Hebrew BERT-base
# masked-language-model, bundled locally under models/dictabert/ (see app.spec) so this never
# needs internet access at runtime. IMPORTANT what this actually is: a fluency/plausibility
# JUDGE, not a grammar corrector - a real Hebrew sentence gets high average per-token probability
# under the MLM when each token is masked and predicted from its context (pseudo-log-likelihood,
# Salazar et al. 2020); garbled/word-salad output does not. This is one more independent signal
# alongside contains_foreign_script/looks_like_gender_mismatch, used to trigger a single bounded
# re-translation attempt (see AnimeTranslatorApp._fluency_retry) - never the sole gate on a line,
# and it never blocks or fails the batch if the model can't load for any reason.
class HebrewFluencyScorer:
    MODEL_DIR = "models/dictabert"
    MAX_TOKENS_SCORED = 40  # caps worst-case per-line latency on unusually long lines
    # Calibrated against a small hand-built sample (2026-07-17): natural Hebrew sentences scored
    # -0.8 to -1.2, a natural sentence built around an unusual transliterated character name
    # scored -5.6 (rare proper nouns cost the model real probability mass even in otherwise fine
    # Hebrew), and deliberately broken word-salad sentences scored -8.8 to -9.0. -7.0 sits below
    # the name-heavy natural example (so character names alone won't trigger a spurious retry)
    # while still comfortably catching genuine word-salad. This is a small sample, not a proper
    # validation set - watch SESSION_LOG_FILE for "בדיקת שטף" entries to see real-world scores and
    # tighten this further once more data comes in.
    UNNATURAL_LOGPROB_THRESHOLD = -7.0

    def __init__(self):
        self._tokenizer = None
        self._model = None
        self._device = None
        self._load_failed = False

    def _ensure_loaded(self):
        if self._model is not None or self._load_failed:
            return
        try:
            import torch
            from transformers import AutoTokenizer, AutoModelForMaskedLM
            model_path = resource_path(self.MODEL_DIR)
            self._device = "cuda" if torch.cuda.is_available() else "cpu"
            self._tokenizer = AutoTokenizer.from_pretrained(model_path)
            self._model = AutoModelForMaskedLM.from_pretrained(model_path).to(self._device).eval()
            if self._device == "cpu":
                # Dynamic INT8 quantization of the Linear layers - a standard, well-established
                # technique for BERT-sized models specifically (unlike CUDA, where PyTorch's
                # native dynamic-quantized kernels run on the CPU backend only and would gain
                # nothing). This matters most exactly for the non-NVIDIA machines this CPU branch
                # already targets: meaningfully faster per-line scoring with the accuracy cost a
                # non-issue here, since this is a coarse plausibility check, not the translation
                # itself.
                self._model = torch.quantization.quantize_dynamic(
                    self._model, {torch.nn.Linear}, dtype=torch.qint8
                )
                logging.info("Hebrew fluency scorer (dictaBERT) loaded on cpu, INT8-quantized")
            else:
                logging.info(f"Hebrew fluency scorer (dictaBERT) loaded on {self._device}")
        except Exception:
            logging.exception("Failed to load Hebrew fluency scorer - fluency checks disabled for this session")
            self._load_failed = True

    def looks_unnatural(self, hebrew_text):
        """Best-effort only: any failure (model not loaded, tokenizer error, OOM, ...) just
        returns False (i.e. "assume it's fine") rather than ever raising into the caller."""
        if not hebrew_text or not hebrew_text.strip():
            return False
        self._ensure_loaded()
        if self._model is None:
            return False
        try:
            import torch
            encoded = self._tokenizer(hebrew_text, return_tensors="pt", truncation=True, max_length=64)
            input_ids = encoded["input_ids"][0]
            attention_mask = encoded["attention_mask"].to(self._device)
            special_ids = set(self._tokenizer.all_special_ids)
            real_positions = [p for p in range(len(input_ids)) if input_ids[p].item() not in special_ids]
            if len(real_positions) < 3:
                return False  # too short a line to judge meaningfully either way
            if len(real_positions) > self.MAX_TOKENS_SCORED:
                real_positions = real_positions[:self.MAX_TOKENS_SCORED]

            log_probs = []
            with torch.no_grad():
                for pos in real_positions:
                    masked = input_ids.clone()
                    true_token = masked[pos].item()
                    masked[pos] = self._tokenizer.mask_token_id
                    logits = self._model(
                        input_ids=masked.unsqueeze(0).to(self._device),
                        attention_mask=attention_mask
                    ).logits[0, pos]
                    log_probs.append(torch.log_softmax(logits, dim=-1)[true_token].item())

            avg_logp = sum(log_probs) / len(log_probs)
            logging.debug(f"בדיקת שטף עברית: avg_logp={avg_logp:.2f} עבור: {hebrew_text!r}")
            return avg_logp < self.UNNATURAL_LOGPROB_THRESHOLD
        except Exception:
            logging.exception("Fluency scoring failed for one line - skipping the check for this line")
            return False


_hebrew_fluency_scorer = None


def get_hebrew_fluency_scorer():
    """Process-wide lazy singleton - the underlying BERT model is loaded once (on first actual
    use, not at import time) and reused for every line, instead of reloading it per call."""
    global _hebrew_fluency_scorer
    if _hebrew_fluency_scorer is None:
        _hebrew_fluency_scorer = HebrewFluencyScorer()
    return _hebrew_fluency_scorer


def detect_genre_from_filename(path):
    name = os.path.basename(path).lower()
    best_genre, best_score = "default", 0
    for genre, keywords in GENRE_KEYWORDS.items():
        score = sum(1 for kw in keywords if kw in name)
        if score > best_score:
            best_genre, best_score = genre, score
    return best_genre


def play_completion_chime():
    try:
        import winsound
        winsound.MessageBeep(winsound.MB_ICONASTERISK)
    except Exception as e:
        logging.error(f"Failed to play completion chime: {e}")


def show_toast(title, message):
    # win10toast was removed as the primary path (2026-07-24): its ToastNotifier.show_toast()
    # runs its OWN blocking native Win32 message pump on the CALLING thread (threaded=False is
    # its default) - called from _on_batch_finished, that's the Tk main thread, so this nested
    # pump ran interleaved with Tcl's own message loop. win10toast's WNDPROC dispatcher is a
    # hand-rolled dict of message-ID handlers that doesn't cover every message Windows can send a
    # hidden notification window; hitting an unmapped one crashed inside the ctypes WNDPROC
    # trampoline itself with "TypeError: WPARAM is simple, so must be an int object (got
    # NoneType)" - confirmed via a real, non-mocked full-pipeline run whose log showed this
    # exact error firing seconds after a completed encode, right as _on_batch_finished's toast
    # call executed, immediately followed by the app becoming unresponsive. try/except around
    # the call site can't catch this - the exception originates inside a native callback pywin32
    # invokes via ctypes, not in this function's own call stack. The PowerShell/NotifyIcon path
    # below runs in a completely separate OS process, so it can't corrupt Tk's message loop the
    # same way; used unconditionally now instead of only as an exception fallback.
    try:
        script = f"""
$ErrorActionPreference = 'Stop';
Add-Type -AssemblyName System.Windows.Forms;
$Notify = New-Object System.Windows.Forms.NotifyIcon;
$Notify.Icon = [System.Drawing.SystemIcons]::Information;
$Notify.BalloonTipTitle = '{title}';
$Notify.BalloonTipText = '{message}';
$Notify.Visible = $True;
$Notify.ShowBalloonTip(5000);
Start-Sleep -Seconds 5;
$Notify.Visible = $False;
"""
        subprocess.Popen(["powershell", "-Command", script], creationflags=subprocess.CREATE_NO_WINDOW)
    except Exception as e:
        logging.error(f"Failed to show toast: {e}")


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


def hex_to_ass_color(hex_color):
    """Convert a '#RRGGBB' web color into the ASS subtitle format '&H00BBGGRR'."""
    hex_color = hex_color.lstrip("#")
    r, g, b = hex_color[0:2], hex_color[2:4], hex_color[4:6]
    return f"&H00{b}{g}{r}".upper()


# Preferred modern Hebrew sans-serif families, checked in this order inside FONTS_DIR - Rubik
# first (the primary brand font for burned-in subtitles and the live preview), Heebo as the
# fallback if Rubik's files are ever missing. Static Regular/Bold instances (400/700 weight)
# were generated at build time from Google Fonts' variable-font sources via fontTools'
# varLib.instancer, then bundled directly into fonts/ and app.spec's datas - no internet access
# or system font install is needed at runtime. If both are ever missing (e.g. a hand-edited
# fonts/ folder), ensure_hebrew_font_dir() gracefully falls back to bundling Windows' own Arial.
# Each entry maps the ASS/PIL-facing family name to the (regular, bold) filenames we look for.
PREFERRED_HEBREW_FONTS = [
    ("Rubik", "Rubik-Regular.ttf", "Rubik-Bold.ttf"),
    ("Heebo", "Heebo-Regular.ttf", "Heebo-Bold.ttf"),
]


def ensure_hebrew_font_dir():
    """Prepare the app's own fonts/ folder and pick the Hebrew-capable family FFmpeg's subtitles
    filter (and the PIL live-preview canvas) should use, so both are always pointed at a real,
    guaranteed-present font instead of relying on Windows/fontconfig's own family-name lookup -
    that lookup has no fonts.conf/cache on a typical Windows machine and can silently fall back
    to a font with no Hebrew glyphs, the classic cause of tofu boxes / "broken letters" /
    misaligned RTL text in hardsubbed output.

    Preference order: a bundled modern Hebrew sans-serif (Rubik, then Heebo - see
    PREFERRED_HEBREW_FONTS) if its .ttf files are present in fonts/, otherwise Windows' own
    Arial Regular + Bold copied in on first run. Returns (fonts_dir, family_name), or
    (None, "Arial") if no usable font could be located at all (caller should then omit
    fontsdir and rely on the system default).
    """
    try:
        os.makedirs(FONTS_DIR, exist_ok=True)

        for family_name, regular_name, bold_name in PREFERRED_HEBREW_FONTS:
            if os.path.exists(os.path.join(FONTS_DIR, regular_name)):
                return FONTS_DIR, family_name

        windir = os.environ.get("WINDIR", r"C:\Windows")
        for filename, candidates in (
            ("arial.ttf", ("arial.ttf", "ARIAL.TTF")),
            ("arialbd.ttf", ("arialbd.ttf", "ARIALBD.TTF")),
        ):
            dest = os.path.join(FONTS_DIR, filename)
            if os.path.exists(dest):
                continue
            for candidate_name in candidates:
                candidate = os.path.join(windir, "Fonts", candidate_name)
                if os.path.exists(candidate):
                    shutil.copy(candidate, dest)
                    break
        if os.path.exists(os.path.join(FONTS_DIR, "arial.ttf")):
            return FONTS_DIR, "Arial"
        return None, "Arial"
    except Exception as e:
        logging.error(f"Failed to prepare bundled Hebrew-capable font directory: {e}")
        return None, "Arial"


def _srt_timestamp_to_timedelta(ts):
    """Parse an SRT/ASS-style 'HH:MM:SS.mmm' timestamp into a real timedelta. Dialogue.start/end
    must be actual timedelta objects, not raw strings - the ass library's own dump() only
    special-cases timedelta (formatting it as the correct 2-digit-centisecond ASS format via
    timedelta_to_ass); handing it a plain string used to fall through to str(v) unchanged,
    writing 3-digit milliseconds where ASS requires 2-digit centiseconds - a desync that grows
    with every timestamp in the file, not just a cosmetic formatting mismatch."""
    ts = ts.strip()
    hms, fraction = ts.split(".", 1) if "." in ts else (ts, "0")
    hours, minutes, seconds = (int(p) for p in hms.split(":"))
    millis = int(fraction.ljust(3, "0")[:3]) if fraction else 0
    return timedelta(hours=hours, minutes=minutes, seconds=seconds, milliseconds=millis)


def _format_ms_clock(ms):
    """Format a millisecond position (VlcVideoPlayer's playback clock) as 'MM:SS'."""
    total_seconds = max(0, int(ms / 1000))
    return f"{total_seconds // 60:02d}:{total_seconds % 60:02d}"


def create_netflix_style_ass(srt_path, output_ass_path, video_path, pos_y, font_scale=1.0, primary_color_hex="#FFFFFF", sign_events=None):
    try:
        from ass import Document, Style, Dialogue

        # Get video info for sizing
        logging.debug(f"Probing video resolution for ASS styling: {video_path}")
        result = subprocess.run(
            [FFMPEG_PATH, "-i", video_path, "-hide_banner"],
            capture_output=True,
            text=True,
            timeout=30,
            creationflags=subprocess.CREATE_NO_WINDOW if sys.platform == "win32" else 0
        )
        width, height = 1920, 1080
        for line in result.stderr.splitlines():
            if "Video:" in line:
                match = re.search(r"(\d{3,4})x(\d{3,4})", line)
                if match:
                    width, height = int(match.group(1)), int(match.group(2))
                break
        logging.debug(f"ASS canvas resolution resolved to {width}x{height}")

        doc = Document()
        # PlayResX/PlayResY tell libass what resolution the style's pixel values (Fontsize,
        # Outline, Shadow, MarginV below) were authored for - it then SCALES all of them by
        # (actual video height / PlayResY) at render time. The ass library defaults these to
        # 640x480 and nothing here was setting them to the real video size, so on any
        # non-480p anime file (nearly all of them - 720p/1080p is standard) every style value
        # computed below from the real `height` got re-scaled by libass on top of that, landing
        # the subtitles at the wrong size/position. Setting PlayRes to match the real frame
        # means "no rescaling" - the pixel values below are used exactly as computed.
        doc.play_res_x = width
        doc.play_res_y = height

        _, hebrew_font_family = ensure_hebrew_font_dir()

        style = Style()
        style.name = "Default"
        style.fontname = hebrew_font_family
        # height/18 lands at ~60px on a 1080p frame - larger and more legible than the previous
        # height/22 (~49px) baseline, still scaling proportionally for any other source
        # resolution. PlayResY above is set to the REAL frame height, so this pixel value is
        # used by libass exactly as computed, never re-scaled a second time.
        style.fontsize = max(32, int(height / 18 * font_scale))
        style.primarycolour = hex_to_ass_color(primary_color_hex)
        style.backcolour = "&H00000000"  # Transparent
        style.outlinecolour = "&H00000000"  # Black outline/stroke - the classic anime-sub look
        style.border_style = 1  # Outline + shadow, no opaque background box
        style.outline = 3  # thick, crisp black outline so white text never gets lost against a bright background
        style.shadow = 1
        style.bold = True  # bold, readable anime-subtitle convention (ensure_hebrew_font_dir
                            # bundles a matching Bold face into fontsdir so libass has a real bold face to use)
        style.alignment = 2  # Centered, bottom-aligned
        # ASS MarginV for a bottom-aligned style (Alignment 1-3) is measured from the BOTTOM
        # edge, not the top - a naive `height * pos_y/100` was verified (real rendered frame,
        # not just spec-reading) to push text UP as pos_y increased, the opposite of what the
        # UI/callers intend by "pos_y = % of the way down from the top". Inverting it here is
        # what actually makes pos_y=85 land near the bottom of frame.
        style.marginv = int(height * (1 - pos_y / 100))
        doc.styles.append(style)

        # Second style for OCR-detected on-screen signs (see _run_sign_ocr_pass) - deliberately
        # distinct from the dialogue style: an opaque-ish box behind the text (border_style=3)
        # reads far better positioned over a busy sign/background than the dialogue style's
        # outline-only look would, and the amber color visually marks it as "a translated sign,
        # not a spoken line" - the same distinction professional fansub typesetting makes.
        # Every sign event below carries its own {\pos(...)\fs...} override tag (real screen
        # position and a size scaled to that sign's own detected bounding box), so this style's
        # own fontsize/alignment are only fallback defaults, rarely the effective ones.
        sign_style = Style()
        sign_style.name = "Sign"
        sign_style.fontname = hebrew_font_family
        sign_style.fontsize = max(24, int(height / 24 * font_scale))
        sign_style.primarycolour = hex_to_ass_color("#FFD400")
        sign_style.backcolour = "&H60000000"  # semi-transparent black box
        sign_style.outlinecolour = "&H00000000"
        sign_style.border_style = 3  # opaque box behind text, not just an outline
        sign_style.outline = 2
        sign_style.shadow = 0
        sign_style.bold = True
        sign_style.alignment = 5  # middle-center - matches the \an5 anchor used per-event below
        doc.styles.append(sign_style)

        # Read SRT and convert to ASS. Reuses the same regex-based parser as the rest of the
        # pipeline (parse_srt_file/_SRT_BLOCK_RE) instead of a hand-rolled sequence-number/
        # blank-line state machine: the old version treated "this line is pure digits" as the
        # signal for a new block boundary, which desyncs (and corrupts every entry after it)
        # the moment a real LLM-translated cue happens to BE pure digits, or contains a stray
        # blank line - both of which real Ollama output can produce. The regex only matches
        # well-formed "HH:MM:SS,mmm --> HH:MM:SS,mmm" blocks, so one malformed cue is silently
        # skipped instead of corrupting the whole file.
        # cue["text"] already carries the RLE...PDF embedding force_rtl_base_direction wrapped
        # it in before it was written to the SRT (see the Translate step) - a single pair
        # spanning the WHOLE line. split_long_line needs to measure/break on the plain visual
        # character count, so the embedding is stripped off first and re-applied once around
        # the (possibly now multi-line) wrapped result, rather than re-wrapping each physical
        # line separately - that keeps every line inside the exact same single RTL run libass
        # already renders correctly, instead of guessing whether a mid-line \N forced break
        # would split the bidi paragraph a per-line embedding pair spans. \N (literal
        # backslash-N, not a newline character) is the standard ASS forced-line-break tag - the
        # `ass` library writes dia.text raw with no escaping (see the sign {\pos(...)} tags
        # below, which rely on the same thing), so it works exactly like those.
        _RTL_EMBED_START, _RTL_EMBED_END = chr(0x202B), chr(0x202C)
        event_count = 0
        for cue in parse_srt_file(srt_path):
            dia = Dialogue()
            dia.start = _srt_timestamp_to_timedelta(cue["start"].replace(",", "."))
            dia.end = _srt_timestamp_to_timedelta(cue["end"].replace(",", "."))
            plain_text = cue["text"]
            if plain_text.startswith(_RTL_EMBED_START) and plain_text.endswith(_RTL_EMBED_END):
                plain_text = plain_text[len(_RTL_EMBED_START):-len(_RTL_EMBED_END)]
            wrapped_lines = split_long_line(plain_text)
            dia.text = force_rtl_base_direction("\\N".join(wrapped_lines))
            dia.style = style.name  # the ASS Dialogue field takes the style NAME, not the object
            doc.events.append(dia)
            event_count += 1
        logging.debug(f"ASS file will contain {event_count} dialogue events")

        # OCR-detected sign overlays (see _run_sign_ocr_pass / _translate_sign_texts) - each one
        # is positioned at its own detected screen location via an inline {\pos(x,y)} override,
        # centered on the sign's bounding box (alignment 5 = middle-center, so pos IS the
        # center point), with a font size scaled to that box's own height rather than the fixed
        # dialogue size. Signs with no successful translation are skipped rather than showing
        # untranslated OCR text.
        sign_count = 0
        for sign in (sign_events or []):
            translated = sign.get("translated")
            if not translated:
                continue
            x1, y1, x2, y2 = sign["box"]
            cx, cy = (x1 + x2) / 2, (y1 + y2) / 2
            box_h = max(1, y2 - y1)
            # Scaled to the sign's own size, but capped so a spuriously huge/misdetected box
            # can never produce a screen-filling font.
            font_size = max(20, min(int(box_h * 0.9), int(height / 10)))
            dia = Dialogue()
            dia.start = timedelta(seconds=max(0.0, sign["start"]))
            dia.end = timedelta(seconds=max(0.0, sign["end"]))
            dia.style = sign_style.name
            dia.text = f"{{\\pos({int(cx)},{int(cy)})\\fs{font_size}}}{translated}"
            doc.events.append(dia)
            sign_count += 1
        if sign_count:
            logging.debug(f"ASS file will also contain {sign_count} sign overlay events")

        # ass.Document has no .save(path) - it dumps to an already-open file object,
        # and recommends utf-8-sig (UTF-8 with BOM) for correct player compatibility.
        with open(output_ass_path, "w", encoding="utf-8-sig") as out_f:
            doc.dump_file(out_f)
        return True
    except Exception:
        logging.exception(f"Failed to create ASS file at {output_ass_path}")
        return False


# --------------------------
# Embedded Subtitle Extraction (fast path - skips Whisper entirely when possible)
# --------------------------
# Text-based subtitle codecs FFmpeg can convert straight to plain SRT text. Bitmap/image
# subtitle codecs (PGS, VobSub, DVB) are deliberately excluded - there is no text to pull out
# of them without OCR, so those containers always fall back to Whisper transcription instead.
SUBTITLE_CODEC_EXTRACTABLE = {"ass", "ssa", "subrip", "mov_text", "webvtt"}

_SUBTITLE_STREAM_RE = re.compile(r'Stream #0:(\d+)(?:\((\w+)\))?[^\n]*?Subtitle:\s*(\w+)')
_SRT_BLOCK_RE = re.compile(
    r'\d+\s*\r?\n(\d{2}:\d{2}:\d{2},\d{3})\s*-->\s*(\d{2}:\d{2}:\d{2},\d{3})\r?\n(.*?)(?=\r?\n\r?\n|\Z)',
    re.DOTALL
)


def probe_subtitle_streams(video_path):
    """Ask FFmpeg which subtitle streams a container has, by parsing its own '-i' stderr
    banner (this app bundles only ffmpeg.exe, not ffprobe.exe, so it can't rely on ffprobe
    being present). Returns a list of {"index", "lang", "codec"} dicts in stream order."""
    try:
        result = subprocess.run(
            [FFMPEG_PATH, "-i", video_path, "-hide_banner"],
            capture_output=True, text=True, timeout=30,
            creationflags=subprocess.CREATE_NO_WINDOW if sys.platform == "win32" else 0
        )
        return [
            {"index": int(m.group(1)), "lang": m.group(2), "codec": m.group(3)}
            for m in _SUBTITLE_STREAM_RE.finditer(result.stderr)
        ]
    except Exception as e:
        logging.error(f"Failed to probe subtitle streams for {video_path}: {e}")
        return []


_DURATION_RE = re.compile(r"Duration:\s*(\d{2}):(\d{2}):(\d{2})\.(\d{2})")


def probe_video_duration_seconds(video_path):
    """Total duration of video_path in seconds, via FFmpeg's own '-i' stderr banner (same
    no-ffprobe-bundled constraint as probe_subtitle_streams above). Used by _run_sign_ocr_pass
    to know how many timestamps to sample across the whole file - unlike every other probe in
    this codebase, sign detection isn't tied to subtitle line timing at all. Returns 0.0 on any
    failure, which callers treat as "skip the pass" rather than crash."""
    try:
        result = subprocess.run(
            [FFMPEG_PATH, "-i", video_path, "-hide_banner"],
            capture_output=True, text=True, timeout=30,
            creationflags=subprocess.CREATE_NO_WINDOW if sys.platform == "win32" else 0
        )
        m = _DURATION_RE.search(result.stderr)
        if not m:
            return 0.0
        h, mnt, s, cs = (int(g) for g in m.groups())
        return h * 3600 + mnt * 60 + s + cs / 100
    except Exception as e:
        logging.error(f"Failed to probe video duration for {video_path}: {e}")
        return 0.0


def pick_extractable_subtitle_stream(streams, preferred_lang="eng"):
    """Prefer a text-based track in preferred_lang; fall back to any other text-based
    track. Returns None if the container has no extractable (non-bitmap) subtitle track."""
    text_streams = [s for s in streams if s["codec"] in SUBTITLE_CODEC_EXTRACTABLE]
    for s in text_streams:
        if s["lang"] == preferred_lang:
            return s
    return text_streams[0] if text_streams else None



def parse_srt_file(path):
    """Parse an SRT file into a list of {"start", "end", "text"} dicts. Multi-line cues are
    joined with a space, matching the one-line-per-segment shape the Whisper path already
    produces, so both sources can feed the same translate-and-write loop downstream."""
    with open(path, "r", encoding="utf-8-sig") as f:
        content = f.read()
    lines = []
    for match in _SRT_BLOCK_RE.finditer(content):
        start, end, text = match.groups()
        text = " ".join(line.strip() for line in text.strip().splitlines() if line.strip())
        if text:
            lines.append({"start": start, "end": end, "text": text})
    return lines


# --------------------------
# Standalone Text Utility Panel - /ghost, /devil, /tldr, etc.
#
# Deliberately NOT wired into the SRT batch-translation pipeline above: this panel calls
# Ollama through its own function (run_text_utility_command), with its own system prompt and
# no TranslationCache, no circuit breaker, no shared retry state with _translate_batch/
# _translate_core. A model here is free to summarize/critique/JSON-ify instead of translating -
# that's fine for a one-off text box, but would silently corrupt the SRT pipeline's 1:1
# line-to-timestamp mapping if it were ever allowed to run there.
# --------------------------
TEXT_UTILITY_HARDENING = (
    "=== SYSTEM RULES (CRITICAL) ===\n"
    "- NO YAPPING: Do not include introductory phrases (e.g., \"Sure, here is...\"), conversational "
    "filler, or explanations unless explicitly requested by the command. Output ONLY the final "
    "processed result.\n"
    "- CODE PRESERVATION: If the input text contains code snippets, HTML tags, markdown formatting, "
    "or JSON keys, preserve them exactly as they are. Do not translate code variables, functions, "
    "or syntax structure.\n"
    "- FORMAT SANITY: Ensure the output contains no broken characters, incomplete markdown, or "
    "hallucinated system tags. Output clean, raw text unless requested otherwise."
)

TEXT_UTILITY_COMMANDS = {
    "/ghost": "Translate or rewrite the text using natural, fluent, and highly idiomatic language. "
              "Completely remove any \"machine/AI translation\" feel. Make it sound like a native speaker.",
    "/brief": "Translate or rewrite the text as concisely and briefly as possible, keeping it accurate "
              "while saving maximum character space (perfect for UI or subtitles).",
    "/compare": "Provide two distinct translation alternatives (e.g., formal/professional vs. "
                "casual/colloquial) and briefly highlight the difference.",
    "/critique": "Translate or rewrite the text, run an immediate self-correction pass to improve the "
                 "flow, grammar, and style by 30%, and output only the final polished result.",
    "/slang": "Translate or rewrite the text using modern, natural, everyday street slang in the "
              "target language.",
    "/email": "Convert the text into a highly professional, polite, and well-structured business email.",
    "/proofread": "Correct typos, spelling, and grammar mistakes in the input text without changing "
                  "its tone, vocabulary, or overall structure.",
    "/json": "Convert or format the provided data/text into a perfectly valid JSON object. Output "
             "ONLY the raw JSON code block, nothing else.",
    "/devil": "Play devil's advocate. Stop being a \"yes-man\" and give a harsh, objective critique "
              "of the ideas, logic, or arguments in the text.",
    "/steelman": "Build the strongest, most logical counterargument possible against the opinion or "
                 "claim written in the text.",
    "/scout": "Analyze the text (plans, ideas, or code) and identify all hidden risks, potential "
              "failure points, and flaws.",
    "/explain": "Explain the concept in the text in simple, easy-to-understand terms "
                "(ELI5 - Explain Like I'm 5).",
    "/10x": "Significantly upgrade the writing quality, vocabulary, and depth of the text, making it "
            "sound 10x more professional and impactful.",
    "/tldr": "Summarize the input text into 3 bullet points max.",
    "/code": "If the input is code, optimize it for performance and readability, and add clean "
             "comments explaining the changes.",
}

TEXT_UTILITY_AUTODETECT = (
    "The user did NOT provide a slash command. Analyze the input text yourself, determine the "
    "single most appropriate skill to apply, and execute it automatically, using this priority:\n"
    "- If the text looks like raw/draft code -> apply the /code behavior (optimize for performance "
    "and readability, add clean comments).\n"
    "- If the text is a long article or document -> apply the /tldr behavior (summarize into 3 "
    "bullet points max).\n"
    "- If the text is a professional email or formal letter -> apply the /email behavior.\n"
    "- If the text is casual/messy conversational Hebrew or English -> apply the /ghost or /slang "
    "behavior (make it natural).\n"
    "- If it is a direct statement or argument -> apply the /critique behavior (polish it).\n"
    "- Otherwise, default to a high-quality, natural translation."
)

# Hebrew labels for the dropdown in TextUtilityPanel - "auto" must stay first (default selection).
TEXT_UTILITY_COMMAND_LABELS_HE = {
    "auto": "🤖 זיהוי אוטומטי (ברירת מחדל)",
    "/ghost": "👻 Ghost - ניסוח טבעי ושוטף",
    "/brief": "✂️ Brief - תמציתי וקצר",
    "/compare": "⚖️ Compare - שתי גרסאות תרגום",
    "/critique": "🔍 Critique - ליטוש עצמי",
    "/slang": "🗣️ Slang - סלנג יומיומי",
    "/email": "✉️ Email - מייל עסקי מנומס",
    "/proofread": "✅ Proofread - תיקון שגיאות",
    "/json": "🧩 JSON - פירמוט ל-JSON",
    "/devil": "😈 Devil's Advocate - ביקורת קשוחה",
    "/steelman": "🛡️ Steelman - הטיעון הנגדי החזק ביותר",
    "/scout": "🔎 Scout - איתור סיכונים וכשלים",
    "/explain": "🧒 ELI5 - הסבר פשוט",
    "/10x": "🚀 10x - שדרוג הכתיבה",
    "/tldr": "📝 TL;DR - תקציר בשלוש נקודות",
    "/code": "💻 Code - אופטימיזציה לקוד",
}


def extract_inline_command(raw_text):
    """If raw_text itself starts with a known /command token (typed directly by the user),
    split it off. Returns (command_key or None, remaining_text). Only used when the panel's
    dropdown is left on "auto" - an explicit dropdown selection always wins."""
    stripped = raw_text.lstrip()
    for key in TEXT_UTILITY_COMMANDS:
        if stripped.startswith(key):
            return key, stripped[len(key):].lstrip(" :\n")
    return None, raw_text


def run_text_utility_command(model_name, command_key, raw_text):
    """Runs one standalone text command against Ollama. Independent HTTP call, independent
    system prompt, no interaction with the SRT translation pipeline's cache/circuit-breaker."""
    instruction = TEXT_UTILITY_COMMANDS.get(command_key, TEXT_UTILITY_AUTODETECT) \
        if command_key != "auto" else TEXT_UTILITY_AUTODETECT

    system_prompt = (
        "You are an advanced, multi-functional AI text-processing assistant.\n\n"
        f"{TEXT_UTILITY_HARDENING}\n\n"
        f"TASK: {instruction}"
    )
    payload = {
        "model": model_name,
        "messages": [
            {"role": "system", "content": system_prompt},
            {"role": "user", "content": raw_text},
        ],
        "stream": False,
        "options": {"temperature": 0.4, "top_p": 0.9},
    }
    resp = requests.post(OLLAMA_CHAT_URL, json=payload, timeout=OLLAMA_TIMEOUT_SECONDS)
    resp.raise_for_status()
    text = resp.json().get("message", {}).get("content", "").strip()
    for close_tag in ("</think>", "</thought>"):
        if close_tag in text:
            text = text.split(close_tag)[-1].strip()
    return text


# --------------------------
# UI Components
# --------------------------
class DisclaimerModal(ctk.CTkToplevel):
    """Blocking legal disclaimer, shown until the user affirmatively accepts it. Hebrew-only
    (2026-07-27) - matches the rest of this app's Hebrew-first UI, and is the canonical language
    of TERMS.md in the project repo, which this text is a condensed, in-app version of.

    Same plain-language bullet-point style as before (a reader should actually understand what
    they're agreeing to, not skim past dense legal paragraphs), extended to also cover data/
    privacy (this app sends nothing anywhere - worth stating explicitly, not just implying) and
    hardware load (heavy GPU/CPU usage is inherent to what this app does, not a defect) alongside
    the original AS-IS/no-warranty/personal-use/no-liability terms. This is a UX clarity rewrite
    matched to TERMS.md's substance, not a substitute for real legal review."""

    HEBREW_TEXT = (
        "האפליקציה הזו ניתנת בחינם, בדיוק כמו שהיא. אין הבטחה שהיא תעבוד מושלם, שהתרגומים "
        "תמיד יהיו מדויקים ב-100%, או כל הבטחה אחרת - זה כלי, לא קסם.\n\n"
        "בקיצור, זה מה שאתה מסכים לו כשלוחצים על הכפתור למטה:\n\n"
        "• האפליקציה היא בשבילך, לשימוש אישי בלבד - לא כלי מסחרי ולא שירות מקצועי-משפטי.\n\n"
        "• כל קובץ שאתה מזין הוא באחריותך הבלעדית. תוודא שמותר לך להשתמש בו ולעבד אותו (למשל, "
        "לא להזין תוכן מוגן בזכויות יוצרים בלי רשות) - וכל שימוש שתעשה בפלט, כולל הפצה או "
        "שיתוף שלו, הוא על דעתך בלבד.\n\n"
        "• פרטיות: הכל נשאר אצלך. שום קובץ, טקסט או תרגום לא נשלח לענן, לאינטרנט, או לכל גורם "
        "חיצוני - גם לא אלינו. אין כאן איסוף מידע, טלמטריה, או חשבון משתמש מכל סוג.\n\n"
        "• עומס על החומרה שלך: האפליקציה מנצלת את המעבד וכרטיס המסך בעומס גבוה (זה טבעה של "
        "עבודת בינה מלאכותית מקומית). קיים מנגנון הגנה תרמית שמשהה עיבוד אם המכשיר מתחמם יתר "
        "על המידה, אך זו אמצעי זהירות ולא ערובה - תחזוקת המחשב והתאמתו לעומס כזה היא באחריותך.\n\n"
        "• אם משהו ישתבש - המפתח לא אחראי לזה. לא לנזק לקובץ, לא לנזק לחומרה, לא לבעיית זכויות "
        "יוצרים, ולא לשום דבר אחר שקשור לאיך שבחרת להשתמש בתוכנה.\n\n"
        "• במילים פשוטות: אתה משתמש באפליקציה על דעת עצמך בלבד, ומוותר מראש על כל טענה או "
        "תביעה כלפי המפתח בקשר לשימוש הזה - עכשיו או בעתיד.\n\n"
        "הנוסח המלא, כולל כל הסעיפים, נמצא בקובץ TERMS.md בפרויקט.\n\n"
        "לוחצים על \"אני מבין ומסכים לתנאים\" - זה אומר שקראת את זה, הבנת, ואתה בסדר עם זה."
    )

    def __init__(self, master, on_accept=None):
        super().__init__(master)
        self.on_accept = on_accept
        self.title("כתב ויתור משפטי")
        self.geometry("820x680")
        self.minsize(700, 520)
        # Capped so the window can't be dragged/maximized into an unreadably wide shape - a
        # very wide window was exactly what broke this modal's readability before (Hebrew text
        # rendered as one unwrapped line stretching across the screen).
        self.maxsize(1000, 900)
        self.configure(fg_color=Theme.BG)
        self._create_widgets()
        self._center_window()
        # transient() ties this dialog to master at the OS/window-manager level (kept above it,
        # excluded from its own taskbar entry) - grab_set() alone only controls Tk's OWN event
        # dispatch, not Windows' actual window stacking, so without this the main window could
        # still be brought back in front of a "modal" dialog (alt-tab, a stray click) while
        # grab_set() kept routing input to the now-hidden-behind dialog. See the fix note on
        # SubtitleEditorDialog's transient() call for why this matters even more there.
        self.transient(master)
        self.grab_set()
        # Force an explicit decision - no closing via the window's X button
        self.protocol("WM_DELETE_WINDOW", lambda: None)

    def _center_window(self):
        # A full update() (not just update_idletasks()) is required here, not optional - for a
        # dialog with enough content that Tk's initial geometry pass is still in progress
        # (verified with SubtitleEditorDialog's video player + subtitle table), update_idletasks()
        # alone can return a premature, too-small winfo_width/height BEFORE layout finishes,
        # and the geometry() call below would then forcibly shrink the whole window to that
        # wrong size - which also broke the embedded VLC video surface's rendering.
        self.update()
        w, h = self.winfo_width(), self.winfo_height()
        x, y = (self.winfo_screenwidth() - w)//2, (self.winfo_screenheight() - h)//2
        self.geometry(f"{w}x{h}+{x}+{y}")

    def _add_text_block(self, parent, heading, body, anchor, justify):
        ctk.CTkLabel(
            parent, text=heading, font=ctk.CTkFont(size=15, weight="bold"),
            text_color=Theme.TEXT_PRIMARY, anchor=anchor, justify=justify
        ).pack(fill="x", padx=25, pady=(5, 5))
        # CTkTextbox (backed by a real Tk Text widget) reliably word-wraps at ITS OWN current
        # width no matter how the window is resized - unlike CTkLabel's fixed-pixel wraplength,
        # which was verified to render this same Hebrew paragraph as a single unwrapped line
        # once the window got wider than expected (a real Tk RTL+wraplength interaction bug).
        box = ctk.CTkTextbox(
            parent, font=ctk.CTkFont(size=13), text_color=Theme.TEXT_MUTED,
            fg_color="transparent", wrap="word", activate_scrollbars=False,
            height=1  # grown to fit content just below
        )
        box.insert("1.0", body)
        box.tag_config("body", justify=justify)
        box.tag_add("body", "1.0", "end")
        box.configure(state="disabled")
        box.pack(fill="x", padx=25, pady=(0, 20))
        # Textbox has no auto-height; size it to its actual line count once laid out.
        self.after(10, lambda: self._fit_textbox_height(box))

    @staticmethod
    def _fit_textbox_height(box):
        box.update_idletasks()
        line_count = int(box.index("end-1c").split(".")[0])
        box.configure(height=line_count * 20 + 10)

    def _create_widgets(self):
        scroll = ctk.CTkScrollableFrame(self, fg_color=Theme.CARD, corner_radius=12)
        scroll.pack(pady=20, padx=20, fill="both", expand=True)

        title_row = ctk.CTkFrame(scroll, fg_color="transparent")
        title_row.pack(pady=(10, 20))
        logo_img = get_app_logo_image(30)
        if logo_img:
            ctk.CTkLabel(title_row, image=logo_img, text="").pack(side="left", padx=(0, 10))
        ctk.CTkLabel(
            title_row,
            text="כתב ויתור משפטי",
            font=ctk.CTkFont(size=22, weight="bold"),
            text_color=Theme.ACCENT_BLUE
        ).pack(side="left")

        self._add_text_block(scroll, "תנאי שימוש", self.HEBREW_TEXT, "e", "right")

        ctk.CTkButton(
            scroll,
            text="✅ אני מבין ומסכים לתנאים",
            font=ctk.CTkFont(size=15, weight="bold"),
            height=52,
            corner_radius=12,
            fg_color=Theme.ACCENT_PURPLE,
            hover_color=Theme.ACCENT_PURPLE_HOVER,
            command=self._accept
        ).pack(pady=(10, 20), padx=25, fill="x")

    def _accept(self):
        if self.on_accept:
            self.on_accept()
        self.grab_release()
        self.destroy()


class FFmpegMissingModal(ctk.CTkToplevel):
    """Friendly warning shown when ffmpeg.exe can't be found, instead of letting every
    subprocess call fail unexpectedly later in the batch."""

    def __init__(self, master):
        super().__init__(master)
        self.title("FFmpeg לא נמצא / FFmpeg Not Found")
        self.geometry("620x420")
        self.resizable(False, False)
        self.configure(fg_color=Theme.BG)
        self._create_widgets()
        self._center_window()
        self.transient(master)
        self.grab_set()

    def _center_window(self):
        # A full update() (not just update_idletasks()) is required here, not optional - for a
        # dialog with enough content that Tk's initial geometry pass is still in progress
        # (verified with SubtitleEditorDialog's video player + subtitle table), update_idletasks()
        # alone can return a premature, too-small winfo_width/height BEFORE layout finishes,
        # and the geometry() call below would then forcibly shrink the whole window to that
        # wrong size - which also broke the embedded VLC video surface's rendering.
        self.update()
        w, h = self.winfo_width(), self.winfo_height()
        x, y = (self.winfo_screenwidth() - w)//2, (self.winfo_screenheight() - h)//2
        self.geometry(f"{w}x{h}+{x}+{y}")

    def _create_widgets(self):
        card = ctk.CTkFrame(self, fg_color=Theme.CARD, corner_radius=12)
        card.pack(pady=20, padx=20, fill="both", expand=True)

        ctk.CTkLabel(
            card, text="⚠️ FFmpeg לא נמצא", font=ctk.CTkFont(size=20, weight="bold"),
            text_color=Theme.WARNING
        ).pack(pady=(20, 10))

        message = (
            "לא נמצא ffmpeg.exe בתיקיית התוכנה. עיבוד וידאו לא יעבוד ללא הקובץ הזה.\n\n"
            f"פתרון: הורד גרסת Windows build מ-ffmpeg.org והנח את הקובץ ffmpeg.exe בתיקייה:\n{BASE_DIR}\n\n"
            "---\n\n"
            "ffmpeg.exe was not found next to the application. Video processing will not work "
            "without it.\n\n"
            f"Fix: download a Windows build from ffmpeg.org and place ffmpeg.exe in:\n{BASE_DIR}"
        )
        ctk.CTkLabel(
            card, text=message, font=ctk.CTkFont(size=13), text_color=Theme.TEXT_MUTED,
            justify="right", wraplength=540
        ).pack(pady=(0, 20), padx=20, fill="x")

        ctk.CTkButton(
            card, text="הבנתי", font=ctk.CTkFont(size=14, weight="bold"), height=44,
            corner_radius=10, fg_color=Theme.ACCENT_BLUE, hover_color=Theme.ACCENT_BLUE_HOVER,
            command=self.destroy
        ).pack(pady=(0, 20), padx=25, fill="x")


class CompletionDialog(ctk.CTkToplevel):
    """Batch-finished summary with a quick way to jump straight to the output files."""

    def __init__(self, master, title, message, output_dir=None, output_path=None, accent=None):
        super().__init__(master)
        self.output_dir = output_dir
        # Only offer to play it if it's actually a playable video file - "srt_only" mode's
        # out_path is a bare .srt.
        self.output_path = (
            output_path if output_path and os.path.splitext(output_path)[1].lower() in VIDEO_EXTENSIONS
            and os.path.isfile(output_path) else None
        )
        self.title(title)
        self.geometry("480x280" if not self.output_path else "480x340")
        self.resizable(False, False)
        self.configure(fg_color=Theme.BG)
        self._create_widgets(title, message, accent or Theme.SUCCESS)
        self._center_window()
        self.transient(master)
        self.grab_set()

    def _center_window(self):
        # A full update() (not just update_idletasks()) is required here, not optional - for a
        # dialog with enough content that Tk's initial geometry pass is still in progress
        # (verified with SubtitleEditorDialog's video player + subtitle table), update_idletasks()
        # alone can return a premature, too-small winfo_width/height BEFORE layout finishes,
        # and the geometry() call below would then forcibly shrink the whole window to that
        # wrong size - which also broke the embedded VLC video surface's rendering.
        self.update()
        w, h = self.winfo_width(), self.winfo_height()
        x, y = (self.winfo_screenwidth() - w)//2, (self.winfo_screenheight() - h)//2
        self.geometry(f"{w}x{h}+{x}+{y}")

    def _create_widgets(self, title, message, accent):
        card = ctk.CTkFrame(self, fg_color=Theme.CARD, corner_radius=12)
        card.pack(pady=20, padx=20, fill="both", expand=True)

        ctk.CTkLabel(
            card, text=title, font=ctk.CTkFont(size=22, weight="bold"), text_color=accent
        ).pack(pady=(25, 10))
        ctk.CTkLabel(
            card, text=message, font=ctk.CTkFont(size=14), text_color=Theme.TEXT_MUTED,
            wraplength=400, justify="center"
        ).pack(pady=(0, 25), padx=20)

        # A dedicated top row for playback, separate from (and above) the open-folder/dismiss
        # row below - added (2026-07-25, user report) so checking whether an export actually
        # came out right doesn't require first digging the file out of a folder and guessing
        # which external player to open it with. Reuses the SAME bundled-libvlc player widget as
        # the Subtitle Editor (VlcVideoPlayer) rather than shelling out to a system VLC install,
        # which this app never assumes is present.
        if self.output_path:
            ctk.CTkButton(
                card, text="🎬 נגן ובדוק את התוצאה", height=46, corner_radius=10,
                fg_color=Theme.ACCENT_PURPLE, hover_color=Theme.ACCENT_PURPLE_HOVER,
                command=self._play_output
            ).pack(pady=(0, 12), padx=20, fill="x")

        btn_row = ctk.CTkFrame(card, fg_color="transparent")
        btn_row.pack(pady=(0, 20), padx=20, fill="x")

        ctk.CTkButton(
            btn_row, text="אישור", height=46, corner_radius=10,
            fg_color=Theme.NEUTRAL, hover_color=Theme.NEUTRAL_HOVER,
            command=self.destroy
        ).pack(side="right", fill="x", expand=True, padx=(8, 0))

        if self.output_dir and os.path.isdir(self.output_dir):
            ctk.CTkButton(
                btn_row, text="📂 פתח תיקייה", height=46, corner_radius=10,
                fg_color=Theme.ACCENT_BLUE, hover_color=Theme.ACCENT_BLUE_HOVER,
                command=self._open_folder
            ).pack(side="right", fill="x", expand=True)

    def _open_folder(self):
        try:
            os.startfile(self.output_dir)
        except Exception as e:
            logging.error(f"Failed to open output folder: {e}")
        self.destroy()

    def _play_output(self):
        # Close THIS dialog first and open the preview as a direct child of the main app window
        # (self.master), not of this already-modal CompletionDialog - confirmed via user report
        # (2026-07-26) that opening it nested two modals deep (main window -> CompletionDialog ->
        # OutputPreviewDialog) produced a persistent black video area, unlike the Subtitle
        # Editor's identical VlcVideoPlayer embedding, which only ever sits one level deep (main
        # window -> SubtitleEditorDialog) and has no such problem. Matching that same, simpler,
        # already-working nesting depth instead of guessing further at VLC-internal timing.
        master = self.master
        output_path = self.output_path
        self.destroy()
        OutputPreviewDialog(master, output_path)


class VlcVideoPlayer(ctk.CTkFrame):
    """Full video+audio playback for the Subtitle Editor (SubtitleEditorDialog), backed by
    python-vlc. VLC's own core (libvlc/libvlccore) and codec plugins are bundled directly under
    vlc/ (see VLC_DIR near BASE_DIR) so this works on any machine with zero separate VLC install.
    Plays the entire source video directly with real seeking and real audio - editing now covers
    the whole episode, not just isolated flagged cues, so a silent cut-clip loop (the previous
    approach) is no longer enough."""

    def __init__(self, master, video_path):
        super().__init__(master, height=300, corner_radius=12, fg_color=Theme.CARD, border_width=2, border_color=Theme.BORDER)
        # Reserve a fixed height for the whole player regardless of how it's packed in the
        # parent dialog (SubtitleEditorDialog packs it with fill="x" only, not expand=True, so
        # it competes for vertical space with the subtitle table below it) - without this, the
        # video area was verified to collapse to a 1px-tall sliver, which is exactly what made
        # VLC fail to embed into it and pop out its own separate window instead.
        self.pack_propagate(False)
        self.video_path = video_path
        self._vlc_instance = None
        self._player = None
        self._duration_ms = 0
        self._seeking = False
        self._poll_id = None
        self._reparented_vlc_hwnd = None  # set once the embedding-fallback below finds/fixes a stray window
        self._video_mode = "pending"  # "pending" -> "embedded" (reparented, verified or not-yet-verified) -> "floating" (verification found nothing actually painting, so VLC was let back out as its own window)
        self._verify_attempts = 0
        self._create_widgets()
        if VLC_AVAILABLE:
            # Deferred, not called synchronously during __init__: VLC needs the video_surface
            # frame to already be mapped to a real on-screen window before handing off its HWND
            # (set_hwnd on a not-yet-realized widget was verified to make VLC silently open its
            # own separate top-level window instead of embedding - visible as a stray taskbar
            # entry, with the intended video area staying blank). Deferring via after() lets the
            # whole (often large) dialog finish its initial layout pass first.
            self.after(250, self._setup_vlc)
        else:
            self.lbl_status.configure(text="⚠️ נגן הווידאו אינו זמין (VLC לא נטען)")

    def _create_widgets(self):
        # Plain tk.Frame throughout (not customtkinter) for the whole video shell, not just the
        # inner surface: nesting the video surface inside a CTkFrame was verified to be part of
        # the same embedding failure above - CTkFrame composites its rounded corners via its own
        # Canvas, which interferes with VLC's direct HWND rendering into a child window.
        video_shell = tk.Frame(self, bg="#000000", highlightthickness=0)
        video_shell.pack(padx=15, pady=(15, 10), fill="both", expand=True)
        self.video_surface = tk.Frame(video_shell, bg="black")
        self.video_surface.pack(fill="both", expand=True, padx=2, pady=2)

        seek_row = ctk.CTkFrame(self, fg_color="transparent")
        seek_row.pack(padx=15, pady=(0, 6), fill="x")
        self.lbl_time = ctk.CTkLabel(
            seek_row, text="00:00 / 00:00", font=ctk.CTkFont(size=11), text_color=Theme.TEXT_MUTED, width=90
        )
        self.lbl_time.pack(side="right")
        self.seek_slider = ctk.CTkSlider(seek_row, from_=0, to=1000, command=lambda _v: None)
        self.seek_slider.set(0)
        self.seek_slider.pack(side="right", padx=(10, 10), fill="x", expand=True)
        self.seek_slider.bind("<ButtonPress-1>", self._on_seek_press)
        self.seek_slider.bind("<ButtonRelease-1>", self._on_seek_release)

        controls = ctk.CTkFrame(self, fg_color="transparent")
        controls.pack(padx=15, pady=(0, 15), fill="x")
        # Transport buttons keep universal left-to-right media-player order (rewind, play,
        # forward - matching the seek bar's own left=earlier/right=later time convention) even
        # though the cluster as a whole is anchored to the right, matching this app's RTL layout.
        transport = ctk.CTkFrame(controls, fg_color="transparent")
        transport.pack(side="right")
        ctk.CTkButton(
            transport, text="⏪ 10 שנ'", width=92, height=36, corner_radius=8,
            fg_color=Theme.CARD_ALT, hover_color=Theme.NEUTRAL_HOVER, command=lambda: self.skip(-10000)
        ).pack(side="left", padx=(0, 6))
        self.btn_play_pause = ctk.CTkButton(
            transport, text="▶", width=56, height=36, corner_radius=8,
            fg_color=Theme.ACCENT_PURPLE, hover_color=Theme.ACCENT_PURPLE_HOVER, command=self.toggle_play_pause
        )
        self.btn_play_pause.pack(side="left", padx=(0, 6))
        ctk.CTkButton(
            transport, text="10 שנ' ⏩", width=92, height=36, corner_radius=8,
            fg_color=Theme.CARD_ALT, hover_color=Theme.NEUTRAL_HOVER, command=lambda: self.skip(10000)
        ).pack(side="left")
        self.lbl_status = ctk.CTkLabel(controls, text="", font=ctk.CTkFont(size=11), text_color=Theme.TEXT_MUTED)
        self.lbl_status.pack(side="left")

    def _setup_vlc(self):
        try:
            # --vout=wingdi is forced explicitly. Both hardware-accelerated options were tried
            # and rejected in real use (not just an isolated test clip): "auto" picked
            # Direct3D11, which ignored set_hwnd() embedding entirely and popped out its own
            # separate top-level window; forcing --vout=direct3d9 stopped the pop-out (via the
            # _ensure_video_embedded reparenting fallback below actually catching it) but then
            # rendered a solid BLACK video surface instead - a Direct3D9 swap chain is bound to
            # the top-level window it was originally created for, and forcibly SetParent-ing
            # that window into a Tk child frame does not retarget the swap chain, so the device
            # keeps presenting frames nowhere anyone can see them. wingdi is libvlc's plain
            # GDI/BitBlt-based software renderer - no swap chain, no device-reset concerns, so it
            # draws correctly into whatever HWND it's given, embedded or reparented alike. It
            # costs GPU acceleration, which this dialog's short preview/scrub playback doesn't
            # need anyway.
            self._vlc_instance = vlc.Instance("--no-xlib", "--quiet", "--vout=wingdi")
            self._player = self._vlc_instance.media_player_new()
            self._player.set_media(self._vlc_instance.media_new(self.video_path))
            self.video_surface.update()
            self._player.set_hwnd(self.video_surface.winfo_id())
            self._player.play()
            self._poll_id = self.after(300, self._poll_position)
            # Belt-and-suspenders, kept even after switching to wingdi: if set_hwnd's normal
            # embedding still doesn't take for some reason on some machine/driver, find whatever
            # window VLC actually created and forcibly reparent it - safe to keep since wingdi
            # has no swap-chain-retargeting failure mode the way direct3d9 did, so this fallback
            # engaging (or not) no longer risks a black picture either way.
            self.after(600, self._ensure_video_embedded)
        except Exception:
            logging.exception("Failed to initialize VLC player")
            self.lbl_status.configure(text="⚠️ טעינת נגן הווידאו נכשלה")

    def _ensure_video_embedded(self, attempt=0):
        """Fallback safety net for when set_hwnd() embedding is silently ignored by libvlc's
        video output module, which then pops out its own separate top-level window titled
        something like "VLC (WinGDI output)" instead. Finds any such window OWNED BY THIS
        PROCESS and forcibly reparents it into video_surface via the raw Win32 API, strips its
        title bar/borders (it's an embedded child now, not a real top-level window), and hands
        off to _resize_reparented_vlc (also called every _poll_position tick) to keep it sized
        to match video_surface. Retries a few times a half-second apart in case the stray window
        hasn't appeared yet, then gives up quietly - if normal embedding actually succeeded,
        there's nothing to find here, ever, and that's the expected/common case."""
        if not WIN32_AVAILABLE or self._reparented_vlc_hwnd is not None:
            return
        try:
            my_pid = os.getpid()
            found = []

            def _enum(h, _):
                if win32gui.IsWindowVisible(h):
                    _, pid = win32process.GetWindowThreadProcessId(h)
                    if pid == my_pid and "VLC" in win32gui.GetWindowText(h):
                        found.append(h)

            win32gui.EnumWindows(_enum, None)
            if found:
                vlc_hwnd = found[0]
                win32gui.SetParent(vlc_hwnd, self.video_surface.winfo_id())
                win32gui.SetWindowLong(vlc_hwnd, win32con.GWL_STYLE, win32con.WS_CHILD | win32con.WS_VISIBLE)
                # SetWindowLong alone leaves Windows still using the OLD (top-level) style/frame
                # internally until something forces it to recompute - SWP_FRAMECHANGED is that
                # trigger. Then explicitly ShowWindow + InvalidateRect/UpdateWindow: a forcibly
                # reparented window was verified to sometimes sit there correctly sized but never
                # actually get an initial WM_PAINT, which for wingdi's plain GDI/BitBlt renderer
                # means a solid black child and nothing else, ever, until something else causes a
                # repaint. This block was added specifically because that "reparented but still
                # black" case was reproduced in practice, not as a defensive guess.
                win32gui.SetWindowPos(
                    vlc_hwnd, None, 0, 0, 0, 0,
                    win32con.SWP_NOMOVE | win32con.SWP_NOSIZE | win32con.SWP_NOZORDER | win32con.SWP_FRAMECHANGED
                )
                win32gui.ShowWindow(vlc_hwnd, win32con.SW_SHOW)
                win32gui.InvalidateRect(vlc_hwnd, None, True)
                win32gui.UpdateWindow(vlc_hwnd)
                self._reparented_vlc_hwnd = vlc_hwnd
                self._video_mode = "embedded"
                self._resize_reparented_vlc()
                logging.info("VLC opened a separate window instead of embedding directly - reparented it into the Subtitle Editor")
                # Belt-and-suspenders didn't end with the calls above: even after them, GDI
                # rendering into a forcibly-reparented window was found to sometimes still not
                # actually paint (the frame recompute/repaint fixed most cases but not
                # every driver). Rather than trust that blindly, sample the video area's actual
                # on-screen pixels a moment later and confirm they change while playback runs -
                # if they don't, _fallback_to_floating_window lets VLC show as its own window
                # instead of leaving the user staring at a dead black rectangle.
                self.after(900, self._verify_video_rendering)
                return
        except Exception:
            logging.exception("Failed to reparent a stray VLC window")
        if attempt < 8:
            self.after(500, lambda: self._ensure_video_embedded(attempt + 1))

    def _resize_reparented_vlc(self):
        if self._reparented_vlc_hwnd is None or not WIN32_AVAILABLE or self._video_mode == "floating":
            return
        try:
            w, h = self.video_surface.winfo_width(), self.video_surface.winfo_height()
            if w > 1 and h > 1:
                win32gui.MoveWindow(self._reparented_vlc_hwnd, 0, 0, w, h, True)
        except Exception:
            pass

    def _grab_surface_pixels(self):
        """Small screenshot of the on-screen video area, downsized to a handful of pixels - used
        only to compare two moments in time against each other (see _verify_video_rendering), not
        to judge brightness/content on its own. A dark anime scene is legitimate video; a child
        window that never actually receives a paint is not, and the difference between the two is
        that real video changes from frame to frame while a dead window does not."""
        x, y = self.video_surface.winfo_rootx(), self.video_surface.winfo_rooty()
        w, h = self.video_surface.winfo_width(), self.video_surface.winfo_height()
        if w <= 1 or h <= 1:
            return None
        shot = ImageGrab.grab(bbox=(x, y, x + w, y + h))
        return shot.resize((8, 8)).tobytes()

    def _verify_video_rendering(self):
        """Confirms the reparented VLC window is actually painting frames, not just sitting there
        correctly sized and black. Takes two pixel samples of the video area half a second apart
        while playback is confirmed to be progressing; if they're pixel-identical, nothing is
        actually being drawn and _fallback_to_floating_window takes over so the user at least sees
        a working video somewhere."""
        if self._video_mode != "embedded" or not self._player:
            return
        try:
            t0 = self._player.get_time()
            shot0 = self._grab_surface_pixels()
        except Exception:
            logging.exception("Video render verification failed to sample the video area")
            return
        if shot0 is None:
            return

        def _second_sample():
            if self._video_mode != "embedded" or not self._player:
                return
            try:
                t1 = self._player.get_time()
                shot1 = self._grab_surface_pixels()
            except Exception:
                logging.exception("Video render verification failed to sample the video area")
                return
            if shot1 is None:
                return
            playback_progressed = self._player.is_playing() and t1 > t0
            if playback_progressed and shot1 == shot0:
                self._verify_attempts += 1
                if self._verify_attempts <= 1:
                    # One retry in case playback just hadn't produced a new visible frame yet
                    # (e.g. paused a beat on load) - avoids bailing to a floating window on a
                    # transient false alarm.
                    self.after(700, self._verify_video_rendering)
                else:
                    logging.warning("Embedded video area never changed while playback progressed - falling back to a floating VLC window")
                    self._fallback_to_floating_window()

        self.after(500, _second_sample)

    def _fallback_to_floating_window(self):
        """Last resort when embedding is confirmed not to actually render anything: un-reparents
        the VLC window back to a normal top-level window instead of leaving the user with a dead
        black rectangle. Positioned next to this dialog so it's at least easy to find."""
        if self._reparented_vlc_hwnd is None or not WIN32_AVAILABLE:
            return
        try:
            hwnd = self._reparented_vlc_hwnd
            win32gui.SetParent(hwnd, None)
            win32gui.SetWindowLong(hwnd, win32con.GWL_STYLE, win32con.WS_OVERLAPPEDWINDOW | win32con.WS_VISIBLE)
            x = self.winfo_rootx() + self.winfo_width() + 20
            y = self.winfo_rooty()
            win32gui.SetWindowPos(
                hwnd, win32con.HWND_TOP, x, y, 640, 400,
                win32con.SWP_FRAMECHANGED | win32con.SWP_SHOWWINDOW
            )
            win32gui.ShowWindow(hwnd, win32con.SW_SHOW)
            self._video_mode = "floating"
            self.lbl_status.configure(text="🎬 הווידאו נפתח בחלון נפרד (embedding לא נתמך במחשב זה)")
            logging.info("Switched VLC to a floating window after embedded rendering verification failed")
        except Exception:
            logging.exception("Failed to switch VLC window to floating mode")

    def toggle_play_pause(self):
        if not self._player:
            return
        if self._player.is_playing():
            self._player.pause()
        else:
            self._player.play()

    def skip(self, delta_ms):
        if not self._player:
            return
        self._player.set_time(max(0, self._player.get_time() + delta_ms))

    def seek_to_seconds(self, seconds):
        if not self._player:
            return
        self._player.set_time(max(0, int(seconds * 1000)))
        self._player.play()

    def _on_seek_press(self, _event):
        self._seeking = True

    def _on_seek_release(self, _event):
        if self._player and self._duration_ms > 0:
            frac = self.seek_slider.get() / 1000.0
            self._player.set_time(int(frac * self._duration_ms))
        self._seeking = False

    def _poll_position(self):
        if self._player:
            length = self._player.get_length()
            if length and length > 0:
                self._duration_ms = length
            pos_ms = max(0, self._player.get_time())
            if self._duration_ms > 0 and not self._seeking:
                self.seek_slider.set(min(1000, (pos_ms / self._duration_ms) * 1000))
            self.lbl_time.configure(text=f"{_format_ms_clock(pos_ms)} / {_format_ms_clock(self._duration_ms)}")
            self.btn_play_pause.configure(text="⏸" if self._player.is_playing() else "▶")
        self._resize_reparented_vlc()
        self._poll_id = self.after(300, self._poll_position)

    def shutdown(self):
        """Called explicitly by SubtitleEditorDialog right before destroy."""
        if self._poll_id is not None:
            try:
                self.after_cancel(self._poll_id)
            except Exception:
                pass
        if self._player:
            try:
                self._player.stop()
                self._player.release()
            except Exception:
                pass
        if self._vlc_instance:
            try:
                self._vlc_instance.release()
            except Exception:
                pass


class OutputPreviewDialog(ctk.CTkToplevel):
    """Lightweight "play the finished file" window opened from CompletionDialog's "🎬 נגן ובדוק
    את התוצאה" button - lets the user confirm picture AND sound came out right without leaving
    the app or guessing which external player to use. Just a title bar + the same VlcVideoPlayer
    widget SubtitleEditorDialog already uses, wrapping the bundled libvlc rather than shelling
    out to a system VLC install."""

    def __init__(self, master, video_path):
        super().__init__(master)
        self.title(os.path.basename(video_path))
        self.geometry("900x560")
        self.minsize(640, 420)
        self.configure(fg_color=Theme.BG)
        self.player = VlcVideoPlayer(self, video_path)
        self.player.pack(fill="both", expand=True, padx=16, pady=(16, 8))
        ctk.CTkButton(
            self, text="✖ סגור", height=40, corner_radius=8,
            fg_color=Theme.NEUTRAL, hover_color=Theme.NEUTRAL_HOVER,
            command=self._close
        ).pack(pady=(0, 16), padx=16, fill="x")
        self.protocol("WM_DELETE_WINDOW", self._close)
        self._center_window()
        # transient() + grab_set() together, not grab_set() alone - see the note on
        # DisclaimerModal's transient() call. Matters MORE here than on any text-only dialog:
        # the video area is a REAL reparented native window (VlcVideoPlayer's raw SetParent/
        # set_hwnd embedding, not a normal Tk widget), and a stray click reaching the main
        # window behind this "modal" one - which grab_set() alone does not reliably prevent on
        # Windows - left that embedded native window in an inconsistent z-order/focus state,
        # visible as a several-second white/blank freeze before it recovered (2026-07-25, user
        # report). transient() gives the window manager the actual parent/child relationship it
        # needs to keep this window properly on top instead.
        self.transient(master)
        self.grab_set()

    def _center_window(self):
        self.update()
        w, h = self.winfo_width(), self.winfo_height()
        x, y = (self.winfo_screenwidth() - w) // 2, (self.winfo_screenheight() - h) // 2
        self.geometry(f"{w}x{h}+{x}+{y}")

    def _close(self):
        self.player.shutdown()
        self.grab_release()
        self.destroy()


class CooldownDialog(ctk.CTkToplevel):
    """Shown while the batch pauses for a real thermal cooldown (see ThermalMonitor and
    _wait_for_thermal_safety in AnimeTranslatorApp) - makes an otherwise invisible
    background-thread sleep visible, with a live countdown, instead of the app just going quiet
    for up to several minutes with only a session-log line to explain why (2026-07-26, user
    report). Non-modal (no grab_set) - purely informational, nothing else needs blocking while
    it shows, and the batch worker thread is genuinely just waiting regardless of whether the
    user keeps interacting with the rest of the app in the meantime. The countdown text is
    driven entirely by the caller (set_remaining), not a self-ticking timer, so it can span
    multiple retry iterations (see _wait_for_thermal_safety) without drifting out of sync with
    the actual background-thread wait."""

    def __init__(self, master, reason_text):
        super().__init__(master)
        self.title("השהיה זמנית")
        self.geometry("380x180")
        self.resizable(False, False)
        self.configure(fg_color=Theme.BG)
        # Deliberately not "no-op" like DisclaimerModal's forced-choice X - this one has nothing
        # to force a choice ABOUT, so closing it just dismisses the popup while the real
        # background wait keeps running regardless, exactly like clicking a toast away.
        self.protocol("WM_DELETE_WINDOW", self.destroy)
        card = ctk.CTkFrame(self, fg_color=Theme.CARD, corner_radius=12)
        card.pack(pady=16, padx=16, fill="both", expand=True)
        ctk.CTkLabel(
            card, text="🌡️ השהיה זמנית להגנת המחשב", font=ctk.CTkFont(size=17, weight="bold"),
            text_color=Theme.WARNING
        ).pack(pady=(18, 6))
        ctk.CTkLabel(
            card, text=reason_text, font=ctk.CTkFont(size=12), text_color=Theme.TEXT_MUTED,
            wraplength=320, justify="center"
        ).pack(pady=(0, 10), padx=10)
        self.lbl_countdown = ctk.CTkLabel(
            card, text="", font=ctk.CTkFont(size=20, weight="bold"), text_color=Theme.TEXT_PRIMARY
        )
        self.lbl_countdown.pack(pady=(0, 14))
        self.transient(master)
        self._center_window()

    def _center_window(self):
        self.update()
        w, h = self.winfo_width(), self.winfo_height()
        x, y = (self.winfo_screenwidth() - w) // 2, (self.winfo_screenheight() - h) // 2
        self.geometry(f"{w}x{h}+{x}+{y}")

    def set_remaining(self, seconds):
        if not self.winfo_exists():
            return
        self.lbl_countdown.configure(text=f"ממשיך אוטומטית בעוד כ-{max(0, int(seconds))} שניות")


class SubtitleEditorDialog(ctk.CTkToplevel):
    """Full interactive subtitle editor - Manual Review Mode's checkpoint (see
    AnimeTranslatorApp._run_manual_review). Shows EVERY line in the file in one scrollable table
    (time / source / Hebrew translation), backed by a real VlcVideoPlayer with full audio and
    seeking - selecting any row (by clicking it, or clicking a card in the AI flagging panel)
    jumps the player straight to that cue's timestamp. A dedicated "AI Smart Flagging" side panel
    lists only the lines flag_suspicious_translation caught, for quick triage in a long episode
    without having to scroll past hundreds of already-good lines.

    Runs on the Tk main thread (created via AnimeTranslatorApp._ui from the batch worker
    thread), but the worker thread that requested it is blocked the whole time it's open (see
    _run_manual_review) - the pipeline must never silently continue past a review the user
    explicitly asked to see."""

    def __init__(self, master, file_label, rows, video_path, on_done):
        super().__init__(master)
        self.rows = rows  # list of dicts: index, start, end, source, hebrew, flagged, alt1, alt2
        self.video_path = video_path
        self.on_done = on_done
        self._row_by_index = {r["index"]: r for r in rows}
        self._tree_item_by_index = {}
        self._flag_cards = {}
        self._edits = {}  # row["index"] -> corrected Hebrew text (only rows actually changed)
        self._selected_index = None
        self._saved = False
        self.title(f"עריכת כתוביות - {file_label}")
        # Capped to the actual screen size (minus room for the taskbar) - a fixed 1500x860
        # request can otherwise land partly off-screen on a smaller display, pushing the
        # "אישור ושמירה" save button below the visible area with no way to reach it except
        # closing via the X button (which happens to still save - see WM_DELETE_WINDOW below -
        # but shouldn't be the only way to finish).
        self.update_idletasks()
        target_w = min(1500, self.winfo_screenwidth() - 60)
        target_h = min(860, self.winfo_screenheight() - 80)
        self.geometry(f"{target_w}x{target_h}")
        self.minsize(min(1200, target_w), min(620, target_h))
        self.configure(fg_color=Theme.BG)
        self._create_widgets(file_label)
        self._center_window()
        # See OutputPreviewDialog's transient() call for why this matters especially for a
        # dialog embedding VlcVideoPlayer's real reparented native video window, not just any
        # modal - grab_set() alone doesn't stop the main window coming back in front on Windows.
        self.transient(master)
        self.grab_set()
        # transient()+grab_set() only govern stacking relative to THIS app's own main window -
        # they say nothing about every OTHER top-level window on the user's desktop (Task
        # Manager, a browser, anything unrelated). Without an explicit lift()+focus_force() here,
        # this dialog can end up opening silently behind one of those with no visible sign a
        # review is even waiting - confirmed in practice (2026-07-26): the whole batch reads as
        # "stuck at some %" with nothing on screen explaining why.
        self.lift()
        self.focus_force()
        # Closing via the window's X button still counts as "done reviewing" - it must never
        # leave the worker thread's done_event unset (that would hang the batch forever).
        self.protocol("WM_DELETE_WINDOW", self._save_and_close)
        if self.rows:
            self._select_row(self.rows[0]["index"])

    def _center_window(self):
        # A full update() (not just update_idletasks()) is required here, not optional - for a
        # dialog with enough content that Tk's initial geometry pass is still in progress
        # (verified with SubtitleEditorDialog's video player + subtitle table), update_idletasks()
        # alone can return a premature, too-small winfo_width/height BEFORE layout finishes,
        # and the geometry() call below would then forcibly shrink the whole window to that
        # wrong size - which also broke the embedded VLC video surface's rendering.
        self.update()
        w, h = self.winfo_width(), self.winfo_height()
        x, y = (self.winfo_screenwidth() - w) // 2, (self.winfo_screenheight() - h) // 2
        self.geometry(f"{w}x{h}+{x}+{y}")

    def _create_widgets(self, file_label):
        flagged_count = sum(1 for r in self.rows if r.get("flagged"))
        header = ctk.CTkFrame(self, fg_color="transparent")
        header.pack(pady=(16, 8), padx=20, fill="x")
        # Always-visible close button, right in the header - not just the footer's "✅ סיום
        # ושמירה" button. The header is the one part of this dialog guaranteed to be on-screen
        # regardless of window height (see the geometry-clamping comment in __init__): on a
        # smaller display the footer button can still end up pushed below the visible area,
        # leaving the native OS titlebar X as the only reachable way to close - which works (same
        # _save_and_close handler, see WM_DELETE_WINDOW below) but users kept missing/distrusting
        # it (2026-07-25 report). Same action, just somewhere they can always see it.
        ctk.CTkButton(
            header, text="✖ סגור ושמור", width=110, height=32, corner_radius=8,
            fg_color=Theme.NEUTRAL, hover_color=Theme.NEUTRAL_HOVER,
            text_color=Theme.TEXT_PRIMARY, font=ctk.CTkFont(size=13, weight="bold"),
            command=self._save_and_close
        ).pack(side="right", padx=(0, 12))
        ctk.CTkLabel(
            header, text="✏️ עריכת כתוביות", font=ctk.CTkFont(size=20, weight="bold"),
            text_color=Theme.ACCENT_PURPLE, anchor="e"
        ).pack(side="right")
        ctk.CTkLabel(
            header,
            text=f"{len(self.rows)} שורות ב-{file_label}  •  {flagged_count} שורות סומנו ע\"י ה-AI לבדיקה",
            font=ctk.CTkFont(size=13), text_color=Theme.TEXT_MUTED, anchor="w"
        ).pack(side="left")

        main_pane = ctk.CTkFrame(self, fg_color="transparent")
        main_pane.pack(pady=(0, 8), padx=20, fill="both", expand=True)

        # Right: video player + main subtitle table + edit panel (primary content, RTL-first,
        # matching every other layout in this app). Left: AI flagging side panel (secondary).
        right_pane = ctk.CTkFrame(main_pane, fg_color="transparent")
        right_pane.pack(side="right", fill="both", expand=True, padx=(0, 15))

        self.player = VlcVideoPlayer(right_pane, self.video_path)
        self.player.pack(fill="x", pady=(0, 10))

        table_card = ctk.CTkFrame(right_pane, corner_radius=12, fg_color=Theme.CARD, border_width=2, border_color=Theme.BORDER)
        table_card.pack(fill="both", expand=True, pady=(0, 10))
        self._create_table(table_card)

        self.edit_panel = self._create_edit_panel(right_pane)
        self.edit_panel.pack(fill="x")

        flag_panel = ctk.CTkFrame(
            main_pane, corner_radius=12, fg_color=Theme.CARD, border_width=2,
            border_color=Theme.WARNING, width=300
        )
        flag_panel.pack(side="left", fill="y")
        flag_panel.pack_propagate(False)
        self._create_flag_panel(flag_panel)

        # Deliberately in English (per user request) - this is the one instructional string in
        # the whole editor that stays LTR/English regardless of the app's Hebrew-first UI, so
        # first-time users know exactly what "the Hebrew text" they're reviewing/correcting is.
        ctk.CTkLabel(
            self,
            text=(
                "\U0001F4A1 How to use this editor: click a row to preview that scene in the video above  •  "
                "edit the Hebrew translation in the box below and click \"Update Row\" to save it  •  "
                "press \"Finish & Save\" when you're done reviewing all lines"
            ),
            font=ctk.CTkFont(size=12), text_color=Theme.TEXT_MUTED, anchor="center", justify="center"
        ).pack(pady=(0, 8), padx=20, fill="x")

        footer = ctk.CTkFrame(self, fg_color="transparent")
        footer.pack(pady=(0, 16), padx=20, fill="x")
        ctk.CTkButton(
            footer, text="✅ סיום ושמירה", font=ctk.CTkFont(size=16, weight="bold"), height=52,
            corner_radius=10, fg_color=Theme.ACCENT_PURPLE, hover_color=Theme.ACCENT_PURPLE_HOVER,
            command=self._save_and_close
        ).pack(fill="x")

    def _create_table(self, parent):
        # ttk (not customtkinter) is the only Tk widget kit with a proper multi-row table
        # (Treeview) - hundreds of CTkFrame "cards" (the old flagged-only ReviewDialog's
        # approach) doesn't scale to a full episode's worth of lines. Styled to match the app's
        # dark theme since ttk doesn't inherit customtkinter's palette on its own.
        style = ttk.Style()
        style.theme_use("clam")
        style.configure(
            "Editor.Treeview", background=Theme.BG, fieldbackground=Theme.BG,
            foreground=Theme.TEXT_PRIMARY, rowheight=30, borderwidth=0, font=("Segoe UI", 11)
        )
        style.configure(
            "Editor.Treeview.Heading", background=Theme.CARD_ALT, foreground=Theme.TEXT_PRIMARY,
            font=("Segoe UI", 11, "bold"), relief="flat"
        )
        style.map("Editor.Treeview", background=[("selected", Theme.ACCENT_PURPLE)])

        self.tree = ttk.Treeview(
            parent, columns=("time", "source", "hebrew"), show="headings",
            style="Editor.Treeview", selectmode="browse"
        )
        self.tree.heading("time", text="זמן", anchor="center")
        self.tree.heading("source", text="טקסט מקור (English)", anchor="w")
        self.tree.heading("hebrew", text="תרגום לעברית", anchor="e")
        self.tree.column("time", width=150, anchor="center", stretch=False)
        self.tree.column("source", width=380, anchor="w")
        self.tree.column("hebrew", width=380, anchor="e")
        self.tree.tag_configure("flagged", foreground=Theme.WARNING)

        vsb = ttk.Scrollbar(parent, orient="vertical", command=self.tree.yview)
        self.tree.configure(yscrollcommand=vsb.set)
        vsb.pack(side="right", fill="y", pady=10, padx=(0, 10))
        self.tree.pack(side="left", fill="both", expand=True, padx=(10, 0), pady=10)

        for row in self.rows:
            self._insert_row(row)
        self.tree.bind("<<TreeviewSelect>>", self._on_tree_select)

    def _insert_row(self, row):
        text = self._edits.get(row["index"], row["hebrew"])
        tags = ("flagged",) if row.get("flagged") else ()
        item = self.tree.insert(
            "", "end", iid=str(row["index"]),
            # fix_rtl_word_order, not raw text: ttk.Treeview is a completely separate widget kit
            # from customtkinter (see the comment on _create_table), so it was never covered by
            # _patch_ctk_widgets_for_rtl's app-wide monkeypatch - a Hebrew line with any embedded
            # Latin content (a kept English name, a leftover word) rendered with the wrong word
            # order here, confirmed in real use (2026-07-17). Purely a display value, never read
            # back as data (unlike edit_box below, which is exempt from this fix for exactly that
            # reason) - safe to shape unconditionally, no un-shaping needed anywhere.
            #
            # Applied to row["source"] too now (2026-07-25, user report), not just the Hebrew
            # translation: the "English" source column isn't always pure English - some source
            # subtitles carry a bracketed annotation that itself got translated to Hebrew (e.g.
            # "Where's the letter from [אח גדול]?"), and that embedded Hebrew span was hitting the
            # exact same unfixed Tk word-order bug as the hebrew column, just in a column this
            # function never used to touch. shape_for_treeview_column() (fix_rtl_word_order +
            # force_rtl_base_direction, see its docstring) is a no-op on lines with no Hebrew in
            # them at all, so pure-English source lines are unaffected.
            values=(
                f"{row['start']} → {row['end']}",
                shape_for_treeview_column(row["source"]),
                shape_for_treeview_column(text)
            ), tags=tags
        )
        self._tree_item_by_index[row["index"]] = item

    def _create_edit_panel(self, parent):
        panel = ctk.CTkFrame(parent, corner_radius=12, fg_color=Theme.CARD, border_width=2, border_color=Theme.BORDER)
        ctk.CTkLabel(
            panel, text="תיקון השורה הנבחרת:", font=ctk.CTkFont(size=12, weight="bold"),
            text_color=Theme.TEXT_MUTED, anchor="e"
        ).pack(fill="x", padx=15, pady=(10, 2))
        self.edit_box = ctk.CTkTextbox(panel, height=54, font=ctk.CTkFont(size=13), wrap="word")
        self.edit_box._rtl_raw = True  # editable + read back as data - must stay logical-order, never reordered
        self.edit_box.pack(fill="x", padx=15, pady=(0, 8))
        # The "right" tag added in _set_edit_box_text only covers the range that existed at
        # tag_add() time - it does NOT auto-extend over characters typed afterward (confirmed in
        # practice, 2026-07-19: typing past that point fell back to Tk's default left-justified
        # layout, i.e. new Hebrew text visually grew to the right like English instead of hugging
        # the right edge). Re-applying the tag over the full current range on every keystroke
        # keeps newly-typed text right-justified too - purely a justify-tag refresh, never touches
        # content or cursor position, so it can't corrupt what the user is typing.
        self.edit_box.bind("<KeyRelease>", lambda _e: self.edit_box.tag_add("right", "1.0", "end"))

        self.suggestions_row = ctk.CTkFrame(panel, fg_color="transparent")
        self.suggestions_row.pack(fill="x", padx=15, pady=(0, 8))

        ctk.CTkButton(
            panel, text="💾 עדכן שורה", height=36, corner_radius=8,
            fg_color=Theme.ACCENT_BLUE, hover_color=Theme.ACCENT_BLUE_HOVER,
            command=self._commit_edit
        ).pack(fill="x", padx=15, pady=(0, 12))
        return panel

    def _create_flag_panel(self, parent):
        ctk.CTkLabel(
            parent, text="🔍 סימונים חשודים מה-AI", font=ctk.CTkFont(size=15, weight="bold"),
            text_color=Theme.WARNING, anchor="e"
        ).pack(fill="x", padx=15, pady=(15, 10))

        flagged_rows = [r for r in self.rows if r.get("flagged")]
        if not flagged_rows:
            ctk.CTkLabel(
                parent, text="לא נמצאו שורות חשודות בקובץ זה.", font=ctk.CTkFont(size=12),
                text_color=Theme.TEXT_MUTED, anchor="e", wraplength=260
            ).pack(fill="x", padx=15)
            return

        scroll = ctk.CTkScrollableFrame(parent, fg_color="transparent")
        scroll.pack(fill="both", expand=True, padx=8, pady=(0, 10))
        for row in flagged_rows:
            preview = row["hebrew"][:40] + ("..." if len(row["hebrew"]) > 40 else "")
            card = ctk.CTkFrame(scroll, fg_color=Theme.CARD_ALT, corner_radius=8, border_width=1, border_color=Theme.WARNING)
            card.pack(fill="x", pady=4, padx=4)
            lbl = ctk.CTkLabel(
                card, text=f"⏱ {row['start']}\n{preview}",
                font=ctk.CTkFont(size=11), text_color=Theme.TEXT_PRIMARY, anchor="e", justify="right", wraplength=250
            )
            lbl.pack(fill="x", padx=10, pady=8)
            for clickable in (card, lbl):
                clickable.bind("<Button-1>", lambda _e, idx=row["index"]: self._select_row(idx))
            self._flag_cards[row["index"]] = card

    def _on_tree_select(self, _event):
        selection = self.tree.selection()
        if selection:
            self._select_row(int(selection[0]), from_tree=True)

    def _select_row(self, index, from_tree=False):
        if self._selected_index is not None and self._selected_index != index:
            self._commit_edit(auto=True)
        if self._selected_index is not None:
            prev_card = self._flag_cards.get(self._selected_index)
            if prev_card:
                prev_card.configure(border_color=Theme.WARNING)

        self._selected_index = index
        row = self._row_by_index[index]

        current_card = self._flag_cards.get(index)
        if current_card:
            current_card.configure(border_color=Theme.ACCENT_PURPLE)
        if not from_tree:
            item = self._tree_item_by_index.get(index)
            if item:
                self.tree.selection_set(item)
                self.tree.see(item)

        self._set_edit_box_text(self._edits.get(index, row["hebrew"]))

        for widget in self.suggestions_row.winfo_children():
            widget.destroy()
        for alt_text in (a for a in (row.get("alt1"), row.get("alt2")) if a):
            ctk.CTkButton(
                self.suggestions_row, text=f"💡 {alt_text}", font=ctk.CTkFont(size=12), height=32,
                corner_radius=8, fg_color=Theme.CARD_ALT, hover_color=Theme.NEUTRAL_HOVER,
                text_color=Theme.TEXT_PRIMARY, anchor="e",
                command=lambda text=alt_text: self._apply_suggestion(text)
            ).pack(side="right", padx=(8, 0), fill="x", expand=True)

        try:
            start_td = _srt_timestamp_to_timedelta(row["start"].replace(",", "."))
            self.player.seek_to_seconds(start_td.total_seconds())
        except Exception:
            logging.exception("Failed to seek video player to selected row's timestamp")

    def _apply_suggestion(self, text):
        self._set_edit_box_text(text)

    def _set_edit_box_text(self, text):
        """Replace the correction textbox's content, right-aligned (Hebrew reads/edits far more
        naturally right-justified than the CTkTextbox default of flush-left). The "right" tag
        has to be re-applied after every delete+insert cycle - deleting the old content also
        deletes any tag ranges over it, so this isn't a one-time setup.

        Deliberately raw text, NOT fix_rtl_word_order(text) - this used to shape it for display
        (undone again in _commit_edit, relying on fix_rtl_word_order being a true involution),
        which directly contradicts `_rtl_raw = True` on this widget ("must stay logical-order,
        never reordered") and was the real bug: fix_rtl_word_order reorders WHOLE WORDS, so any
        line with 2+ Hebrew words - i.e. nearly every real subtitle line - sat in the box with
        its words in swapped positions while the user was actively editing it. Tk's cursor/
        arrow-key/backspace/selection logic all operate on that buffer's actual (scrambled)
        word order, not the sentence's real order, which is what made clicking a specific word,
        arrowing through the line, or backspacing feel like it was moving/deleting the wrong
        thing (confirmed via user report, 2026-07-25). Keeping the box in true logical order
        trades away perfect multi-word visual ordering WHILE the box is open (Tk's own known
        word-order quirk - the same one every other widget in this app compensates for - can
        make a sitting, unedited multi-word line look reordered here) for correct, predictable
        editing, which matters far more for a box whose entire purpose is precise correction."""
        self.edit_box.delete("1.0", "end")
        self.edit_box.insert("1.0", text)
        self.edit_box.tag_config("right", justify="right")
        self.edit_box.tag_add("right", "1.0", "end")

    def _commit_edit(self, auto=False):
        """Persist whatever is currently in the edit box for the selected row into the table
        and self._edits. Called both explicitly (the 'עדכן שורה' button) and automatically
        (switching rows, or saving) so an edit is never silently lost. No un-shaping needed -
        see _set_edit_box_text: the box's content was never shaped to begin with."""
        if self._selected_index is None:
            return
        index = self._selected_index
        row = self._row_by_index[index]
        text = self.edit_box.get("1.0", "end").strip()
        if text and text != row["hebrew"]:
            self._edits[index] = text
        elif index in self._edits:
            del self._edits[index]
        item = self._tree_item_by_index.get(index)
        if item:
            # Same display-only shaping as _insert_row - `text` here is plain logical-order text
            # (the edit box no longer shapes its content at all, see _set_edit_box_text), so this
            # shapes it for the tree's display exactly like the initial insert did.
            self.tree.item(item, values=(f"{row['start']} → {row['end']}", row["source"], shape_for_treeview_column(text)))

    def _save_and_close(self):
        if self._saved:
            return
        self._saved = True
        self._commit_edit()
        self.player.shutdown()
        self.grab_release()
        self.destroy()
        if self.on_done:
            self.on_done(dict(self._edits))


class WelcomeModal(ctk.CTkToplevel):
    """User guide, presented as a short step-by-step tour (one focused screen per step, with
    a Back/Next flow and a progress bar) instead of one long scrolling wall of text - covers
    what actually needs to be installed before first use (Ollama + a pulled model; FFmpeg is
    already bundled), not just usage steps, since "it just hangs" is often really "Ollama was
    never installed/running" wearing a different symptom."""

    STEPS = [
        ("🎌 ברוכים הבאים ל-Anime Translator Pro!", [
            "האפליקציה הזו היא כלי מקצועי לתרגום ויצירת כתוביות לאנימה. היא מסוגלת לתמלל "
            "אוטומטית פרקי אנימה מדובבים או מתורגמים לאנגלית, לתרגם אותם לעברית, ולהפיק "
            "כתוביות מעוצבות המוטמעות ישירות בסרטון (או נשמרות כקובץ כתוביות נפרד).",
            "",
            "לחץ על \"הבא\" כדי להתקדם בשלבי ההגדרה המהירה. תוכל תמיד לדלג או לחזור למסך "
            "הקודם באמצעות הכפתורים למטה.",
        ]),
        ("1️⃣ פרטיות: הכל נשאר אצלך, 100% Offline", [
            "האפליקציה הזו פועלת באופן מקומי לחלוטין על המחשב שלך. שום קובץ וידאו, "
            "כתובית, או טקסט מתורגם - לעולם לא נשלח לאינטרנט, לענן, או לכל גורם חיצוני "
            "כלשהו.",
            "",
            "•  התמלול (Whisper) רץ במלואו על המחשב שלך.",
            "•  התרגום עצמו רץ מול Ollama - מודל שפה שגם הוא מותקן ופועל מקומית בלבד "
            "(ראה השלב הבא).",
            "•  בדיקת השטף העברית (dictaBERT) מוטמעת בתוך האפליקציה עצמה, ללא צורך "
            "בחיבור לאינטרנט בכלל.",
            "",
            "במילים אחרות: אפשר להריץ את כל תהליך התרגום גם במחשב שמנותק לגמרי מהרשת.",
        ]),
        ("2️⃣ קודם כל: התקנת Ollama", [
            "האפליקציה לא מבצעת את התרגום בעצמה - היא שולחת את הטקסט למודל שפה חכם שרץ "
            "מקומית ובאופן פרטי לחלוטין על המחשב שלך באמצעות תוכנה בשם Ollama.",
            "",
            "•  הורד והתקן את התוכנה (בחינם לחלוטין) מהאתר הרשמי: ollama.com",
            "•  לאחר ההתקנה, ודא ש-Ollama פועל ברקע (תוכל לראות את האייקון שלו בשורת "
            "המשימות ליד השעון).",
            "•  האפליקציה משתמשת במודל Gemma 2. תוכל להוריד אותו בקלות על ידי הרצת "
            "הפקודה הבאה בטרמינל/CMD:",
            "        ollama pull gemma2:9b",
            "",
            "חשוב: אם Ollama לא מותקן או לא פועל ברקע, תהליך התרגום ייתקע מיד בהתחלה.",
        ]),
        ("3️⃣ דרישות חומרה: מומלץ כרטיס מסך (GPU), לא חובה", [
            "שלב התמלול (Whisper) דורש כוח עיבוד משמעותי. האפליקציה תעבוד הכי טוב ותהיה "
            "מהירה במיוחד אם יש לך כרטיס מסך של NVIDIA התומך בטכנולוגיית CUDA.",
            "",
            "במידה ואין כרטיס מסך תואם, העיבוד יתבצע על המעבד הראשי (CPU) של המחשב. "
            "האפליקציה תעבוד כרגיל, אך קצב העבודה יהיה איטי משמעותית.",
            "",
            "הערה: אין צורך להתקין את כלי FFmpeg בנפרד - האפליקציה מגיעה עם גרסה מובנית "
            "משלה (רק ודא שאין תוכנות אחרות שחוסמות את הגישה אליה).",
        ]),
        ("4️⃣ מאיפה משיגים קובצי אנימה?", [
            "האפליקציה משיגה את התוצאות הטובות ביותר כאשר מזינים אליה קובצי וידאו נקיים "
            "(RAW) המכילים דיבוב באנגלית או קובצי כתוביות באנגלית מובנית (Softsubs).",
            "",
            "•  מומלץ להוריד קבצים מאתרים מוכרים כמו Nyaa.si.",
            "•  נסו להימנע ככל האפשר משימוש בקבצים המכילים כתוביות שרופות (Hardsubs) "
            "שמוטמעות על הוידאו עצמו, כדי למנוע מצב שבו הכתוביות בעברית יסתירו או "
            "יתערבבו עם הכתוביות המקוריות.",
        ]),
        ("5️⃣ איך מריצים את התרגום?", [
            "1.  גרור קובצי וידאו או תיקיות שלמות ישירות אל אזור העבודה באפליקציה.",
            "2.  בחר את מצב התרגום המועדף עליך: מצב נטפליקס (MP4 עם כתוביות מעוצבות "
            "ושרופות), מצב מהיר (MKV עם כתוביות רכות הניתנות לכיבוי), או קובץ SRT בלבד "
            "(תרגום טקסט ללא עיבוד וידאו - הכי מהיר).",
            "3.  מומלץ לסמן את תיבת הסימון \"הרץ בדיקה מהירה\" לפני תרגום מלא של פרק. "
            "תכונה זו תתרגם רק את 2 הדקות הראשונות של הסרטון כדי שתוכל לוודא שהתרגום "
            "והסגנון נראים מעולה בלי לחכות שעות.",
            "4.  לחץ על כפתור \"התחל תרגום\" ועקוב אחר מד התקדמות הריצה במסך התחתון.",
        ]),
        ("6️⃣ בקרת איכות חכמה - ואיך שולטים בה", [
            "כל שורת תרגום עוברת כמה שכבות בקרת איכות אוטומטיות לפני שהיא נכנסת לקובץ "
            "הסופי: בדיקת שטף עברית מקומית, זיהוי ותיקון אי-התאמות מגדר, וזיהוי שורות "
            "שחזרו בשפה הלא-נכונה. זה קורה אוטומטית ברקע, ולפעמים מוסיף כמה שניות "
            "לתרגום שורה בודדת - זה סימן שהאפליקציה עובדת נכון, לא שהיא תקועה.",
            "",
            "•  קובץ ארוך במיוחד (פרק מלא, מאות שורות כתוביות) יכול לקחת זמן משמעותי - "
            "זה טבעי, לא תקלה. עוקבים אחר ההתקדמות בזמן אמת דרך הפרוגרס-בר והיומן.",
            "",
            "•  מצב \"בקרת איכות ידנית\" (בהגדרות, כבוי כברירת מחדל) פותח בסוף התהליך "
            "עורך כתוביות מלא עם נגן וידאו, ומאפשר לך לבדוק ולתקן שורות שסומנו כחשודות "
            "לפני שהקובץ הסופי נוצר. מומלץ למי שרוצה שליטה מלאה - פחות מומלץ אם חשוב "
            "לך תהליך אוטומטי מקצה לקצה בלי עצירות.",
        ]),
        ("7️⃣ סגנון הכתוביות ובטיחות המחשב", [
            "•  סגנון כתוביות מקצועי: כברירת מחדל, הכתוביות מיושרות למרכז המסך התחתון "
            "(בגובה 85%), צבועות בלבן עם מסגרת שחורה (Outline) עבה וברורה למניעת בליעה "
            "ברקע בהיר. זהו הסטנדרט המקצועי ביותר לצפייה באנימה, ואין צורך בהגדרות "
            "ידניות מסובכות.",
            "",
            "•  מנגנון בטיחות חומרה אמיתי: האפליקציה עוצרת זמנית רק אם טמפרטורת ה-GPU "
            "או המעבד בפועל עוברת את רף ה-85°C - לא לפי עומס עבודה גבוה (שהוא תקין "
            "ואפילו צפוי במהלך עיבוד כבד). בזמן השהיה כזו תופיע הודעה ברורה עם ספירה "
            "לאחור, כך שתמיד תדע בדיוק מה קורה ולמה.",
            "",
            "•  שליטה מלאה בכל רגע: כפתור \"עצירת חירום\" עוצר את התהליך תוך שבריר "
            "שנייה, גם באמצע תרגום פעיל. אם משהו נראה תקוע בכל זאת, כפתור \"איפוס\" "
            "מחזיר את האפליקציה למצב נקי מיידית, בלי צורך לסגור ולפתוח אותה מחדש.",
        ]),
    ]

    def __init__(self, master):
        super().__init__(master)
        self.title("ברוכים הבאים ל-Anime Translator Pro!")
        self.geometry("800x600")
        self.minsize(700, 500)
        # Capped for the same reason as DisclaimerModal: CTkLabel's wraplength was verified to
        # stop wrapping Hebrew text correctly once a window is resized much wider than the
        # wraplength value - capping window width keeps that failure mode from recurring here.
        self.maxsize(950, 850)
        self.configure(fg_color="#0F1015")
        self.step_index = 0
        self._center_window()
        self._create_widgets()
        self._render_step()

    def _center_window(self):
        # A full update() (not just update_idletasks()) is required here, not optional - for a
        # dialog with enough content that Tk's initial geometry pass is still in progress
        # (verified with SubtitleEditorDialog's video player + subtitle table), update_idletasks()
        # alone can return a premature, too-small winfo_width/height BEFORE layout finishes,
        # and the geometry() call below would then forcibly shrink the whole window to that
        # wrong size - which also broke the embedded VLC video surface's rendering.
        self.update()
        w, h = self.winfo_width(), self.winfo_height()
        x, y = (self.winfo_screenwidth() - w)//2, (self.winfo_screenheight() - h)//2
        self.geometry(f"{w}x{h}+{x}+{y}")

    def _create_widgets(self):
        header_row = ctk.CTkFrame(self, fg_color="transparent")
        header_row.pack(pady=(20, 5), padx=25, fill="x")
        logo_img = get_app_logo_image(28)
        if logo_img:
            ctk.CTkLabel(header_row, image=logo_img, text="").pack(side="right", padx=(10, 0))
        ctk.CTkLabel(
            header_row, text="מדריך למשתמש", font=ctk.CTkFont(size=20, weight="bold"),
            text_color="#00A8FF", anchor="e"
        ).pack(side="right")
        self.lbl_step_counter = ctk.CTkLabel(
            header_row, text="", font=ctk.CTkFont(size=13), text_color="#8B8D9B", anchor="w"
        )
        self.lbl_step_counter.pack(side="left")

        self.progress_bar = ctk.CTkProgressBar(self, progress_color="#7000FF", height=6)
        self.progress_bar.pack(pady=(5, 15), padx=25, fill="x")

        self.content_frame = ctk.CTkScrollableFrame(self, fg_color="#13141C", corner_radius=12)
        self.content_frame.pack(pady=(0, 15), padx=20, fill="both", expand=True)

        nav_row = ctk.CTkFrame(self, fg_color="transparent")
        nav_row.pack(pady=(0, 20), padx=20, fill="x")
        self.btn_skip = ctk.CTkButton(
            nav_row, text="דלג", height=44, corner_radius=10, width=90,
            fg_color="#2A2C38", hover_color="#3A3C4C", command=self.destroy
        )
        self.btn_skip.pack(side="left")
        self.btn_next = ctk.CTkButton(
            nav_row, text="הבא  ›", font=ctk.CTkFont(size=15, weight="bold"), height=44,
            corner_radius=10, fg_color="#7000FF", hover_color="#5900CC", command=self._go_next
        )
        self.btn_next.pack(side="right", fill="x", expand=True, padx=(10, 0))
        self.btn_back = ctk.CTkButton(
            nav_row, text="‹  הקודם", height=44, corner_radius=10, width=110,
            fg_color="#2A2C38", hover_color="#3A3C4C", command=self._go_back
        )
        self.btn_back.pack(side="right", padx=(10, 0))

    def _go_next(self):
        if self.step_index < len(self.STEPS) - 1:
            self.step_index += 1
            self._render_step()
        else:
            self.destroy()

    def _go_back(self):
        if self.step_index > 0:
            self.step_index -= 1
            self._render_step()

    def _render_step(self):
        for widget in self.content_frame.winfo_children():
            widget.destroy()

        title, body_lines = self.STEPS[self.step_index]
        total = len(self.STEPS)
        self.lbl_step_counter.configure(text=f"שלב {self.step_index + 1} מתוך {total}")
        self.progress_bar.set((self.step_index + 1) / total)

        ctk.CTkLabel(
            self.content_frame, text=title, font=ctk.CTkFont(size=22, weight="bold"),
            text_color="#7000FF", anchor="e", justify="right", wraplength=680
        ).pack(pady=(20, 20), padx=20, fill="x")

        for line in body_lines:
            if line == "":
                ctk.CTkLabel(self.content_frame, text="", height=6).pack()
                continue
            ctk.CTkLabel(
                self.content_frame, text=line, font=ctk.CTkFont(size=14),
                text_color="#F4F5F9", anchor="e", justify="right", wraplength=680
            ).pack(pady=2, padx=25, fill="x")

        self.btn_back.configure(state="normal" if self.step_index > 0 else "disabled")
        is_last = self.step_index == total - 1
        self.btn_next.configure(text="בואו נתחיל! ✅" if is_last else "הבא  ›")


def shape_rtl_for_raster(text):
    """Reorder Hebrew/Arabic text into visual order for rendering engines that draw glyphs in
    strict left-to-right string order with no BiDi support of their own - specifically PIL's
    ImageDraw.text, used below for the in-app live subtitle preview canvas. PIL does not run
    the Unicode BiDi algorithm, so logical-order Hebrew text (the correct way to store/type it)
    gets drawn character-by-character left to right, i.e. mirrored/reversed - this is the exact
    "letters come out backwards" bug reported for the preview.

    Deliberately NOT used anywhere in the actual video-export path: the burned-in subtitles go
    through FFmpeg's `subtitles` filter (libass), which already runs its own fribidi/harfbuzz
    BiDi+shaping pass on logical-order text (verified: this bundled ffmpeg build has
    --enable-libfribidi and --enable-libharfbuzz). Pre-reversing text before handing it to
    libass would double-flip it back to reversed in the exported video. arabic_reshaper's
    reshaping (glyph joining forms) is a no-op for Hebrew but keeps this helper correct if
    Arabic text is ever routed through it too."""
    if not RTL_SHAPING_AVAILABLE or not text:
        return text
    try:
        reshaped = arabic_reshaper.reshape(text)
        return get_display(reshaped)
    except Exception:
        logging.debug("RTL shaping failed for preview text, showing raw string", exc_info=True)
        return text


class LivePreviewFrame(ctk.CTkFrame):
    # "בינוני" (Medium) is the default and is ~28% larger than the old 28px baseline - the old
    # size rendered too small to read comfortably against a busy anime frame at normal viewing
    # distance; קטן/גדול are scaled proportionally around the new medium.
    FONT_SIZES = {"קטן": 26, "בינוני": 36, "גדול": 48}

    def __init__(self, master):
        super().__init__(master, corner_radius=12, fg_color=Theme.CARD, border_width=2, border_color=Theme.BORDER)
        # Position and color are fixed/automatic (SUBTITLE_POS_Y_PERCENT, SUBTITLE_COLOR_HEX) -
        # not user-configurable, so this preview always matches exactly what gets burned in.
        # Only font size remains a real, user-facing choice.
        self.pos_y = SUBTITLE_POS_Y_PERCENT
        self.font_size_label = "בינוני"
        self._create_widgets()

    def _create_widgets(self):
        lbl_title = ctk.CTkLabel(
            self,
            text="3. תצוגה מקדימה וגופן",
            font=ctk.CTkFont(size=18, weight="bold"),
            text_color=Theme.ACCENT_BLUE,
            anchor="e",
            justify="right"
        )
        lbl_title.pack(pady=(15, 10), fill="x")

        # Canvas for preview
        self.canvas = ctk.CTkCanvas(self, width=400, height=250, bg="#07080B", highlightthickness=0)
        self.canvas.pack(pady=(5,10), padx=20)
        self._draw_preview()

        ctk.CTkLabel(
            self,
            text=f"🎨 סגנון קבוע ואוטומטי: טקסט לבן + קו מתאר שחור (Outline) + מיקום בגובה "
                 f"{SUBTITLE_POS_Y_PERCENT}% - הסטנדרט המקצועי לכתוביות אנימה. אין צורך בהתאמה ידנית.",
            font=ctk.CTkFont(size=12), text_color=Theme.TEXT_MUTED,
            wraplength=380, justify="right"
        ).pack(pady=(0, 10), padx=20)

        # Font size is the one style choice left to the user - color/position are fixed above.
        size_col = ctk.CTkFrame(self, fg_color="transparent")
        size_col.pack(pady=(0, 15), padx=30, fill="x")
        ctk.CTkLabel(size_col, text="גודל גופן", font=ctk.CTkFont(size=13, weight="bold"), text_color=Theme.TEXT_MUTED).pack(anchor="e")
        self.size_seg = ctk.CTkSegmentedButton(
            size_col,
            values=list(self.FONT_SIZES.keys()),
            selected_color=Theme.ACCENT_PURPLE,
            selected_hover_color=Theme.ACCENT_PURPLE_HOVER,
            command=self._on_size_change
        )
        self.size_seg.set(self.font_size_label)
        self.size_seg.pack(fill="x", pady=(4, 0))

    def _on_size_change(self, value):
        self.font_size_label = value
        self._draw_preview()

    @property
    def font_px(self):
        return self.FONT_SIZES[self.font_size_label]

    @property
    def text_color_hex(self):
        return SUBTITLE_COLOR_HEX

    def _draw_preview(self):
        self.canvas.delete("all")
        width, height = 400, 250
        # Background (dark gray)
        self.canvas.create_rectangle(0,0,width,height, fill="#111111")
        # Subtitle Box
        y_pos = int(height * self.pos_y / 100)
        # Create mock text with PIL for better font rendering
        img = Image.new("RGBA", (width, height), (17,17,17,255))
        draw = ImageDraw.Draw(img)
        preview_font_px = max(14, min(36, int(self.font_px * 0.75)))
        # Bold, to match the actual burned-in subtitle style (see create_netflix_style_ass).
        # Try a bundled Hebrew sans-serif's bold face first so the preview matches what actually
        # gets burned; fall back to system Arial, then PIL's built-in default as a last resort.
        font = None
        for _, _, bold_name in PREFERRED_HEBREW_FONTS:
            try:
                font = ImageFont.truetype(os.path.join(FONTS_DIR, bold_name), preview_font_px)
                break
            except Exception:
                continue
        if font is None:
            try:
                font = ImageFont.truetype("arialbd.ttf", preview_font_px)
            except Exception:
                try:
                    font = ImageFont.truetype("arial.ttf", preview_font_px)
                except Exception:
                    font = ImageFont.load_default()
        text = shape_rtl_for_raster("דוגמה לכתוביות בעברית")
        bbox = draw.textbbox((0,0), text, font=font)
        text_w = bbox[2] - bbox[0]
        text_h = bbox[3] - bbox[1]
        x = (width - text_w)//2
        y = y_pos - text_h
        # Shadow
        draw.text((x+2, y+2), text, fill="#000000", font=font)
        # Outline
        draw.text((x-1, y), text, fill="#000000", font=font)
        draw.text((x+1, y), text, fill="#000000", font=font)
        draw.text((x, y-1), text, fill="#000000", font=font)
        draw.text((x, y+1), text, fill="#000000", font=font)
        # Text
        draw.text((x, y), text, fill=self.text_color_hex, font=font)

        self.preview_image = ImageTk.PhotoImage(img)
        self.canvas.create_image(0, 0, image=self.preview_image, anchor="nw")
        self.canvas.image = self.preview_image


# --------------------------
# Main Application
# --------------------------
if DND_AVAILABLE:
    class _DnDCTk(TkinterDnD.DnDWrapper, ctk.CTk):
        """CTk root wired up for native OS drag-and-drop via tkinterdnd2."""
        def __init__(self, *args, **kwargs):
            super().__init__(*args, **kwargs)
            self.TkdndVersion = TkinterDnD._require(self)
else:
    _DnDCTk = ctk.CTk


class TextUtilityPanel(ctk.CTkToplevel):
    """Standalone free-text command panel (/ghost, /devil, /tldr, etc.) - a separate window,
    entirely independent of the SRT batch-translation pipeline. Runs its own Ollama call via
    run_text_utility_command; never touches TranslationCache, the circuit breaker, or
    _translate_batch/_translate_core."""

    def __init__(self, master, model_name):
        super().__init__(master)
        self.model_name = model_name
        self.is_running = False
        self.title("🧠 כלי טקסט חכם")
        self.geometry("760x700")
        self.minsize(620, 520)
        self.configure(fg_color=Theme.BG)
        self._label_to_key = {v: k for k, v in TEXT_UTILITY_COMMAND_LABELS_HE.items()}
        self._create_widgets()
        self._center_window()

    def _center_window(self):
        # A full update() (not just update_idletasks()) is required here, not optional - for a
        # dialog with enough content that Tk's initial geometry pass is still in progress
        # (verified with SubtitleEditorDialog's video player + subtitle table), update_idletasks()
        # alone can return a premature, too-small winfo_width/height BEFORE layout finishes,
        # and the geometry() call below would then forcibly shrink the whole window to that
        # wrong size - which also broke the embedded VLC video surface's rendering.
        self.update()
        w, h = self.winfo_width(), self.winfo_height()
        x, y = (self.winfo_screenwidth() - w) // 2, (self.winfo_screenheight() - h) // 2
        self.geometry(f"{w}x{h}+{x}+{y}")

    def _create_widgets(self):
        card = ctk.CTkFrame(self, fg_color=Theme.CARD, corner_radius=12, border_width=2, border_color=Theme.BORDER)
        card.pack(pady=20, padx=20, fill="both", expand=True)

        ctk.CTkLabel(
            card, text="🧠 כלי טקסט חכם - פקודות ותרגום חופשי",
            font=ctk.CTkFont(size=20, weight="bold"), text_color=Theme.ACCENT_PURPLE
        ).pack(pady=(20, 5), padx=20, anchor="e")
        ctk.CTkLabel(
            card,
            text="עצמאי לגמרי מתרגום הכתוביות - לא משפיע ולא מושפע מהתור. "
                 "אפשר לבחור פקודה מהרשימה, או לכתוב פקודה כמו /ghost ישירות בתחילת הטקסט.",
            font=ctk.CTkFont(size=12), text_color=Theme.TEXT_MUTED,
            wraplength=680, justify="right"
        ).pack(pady=(0, 15), padx=20, anchor="e")

        command_row = ctk.CTkFrame(card, fg_color="transparent")
        command_row.pack(pady=(0, 10), padx=20, fill="x")
        ctk.CTkLabel(
            command_row, text="פקודה:", font=ctk.CTkFont(size=13, weight="bold"), text_color=Theme.TEXT_PRIMARY
        ).pack(side="right", padx=(10, 0))
        self.command_var = ctk.StringVar(value=TEXT_UTILITY_COMMAND_LABELS_HE["auto"])
        self.command_menu = ctk.CTkOptionMenu(
            command_row,
            values=list(TEXT_UTILITY_COMMAND_LABELS_HE.values()),
            variable=self.command_var,
            fg_color=Theme.NEUTRAL,
            button_color=Theme.ACCENT_PURPLE,
            button_hover_color=Theme.ACCENT_PURPLE_HOVER,
            dropdown_fg_color=Theme.CARD_ALT,
        )
        self.command_menu.pack(side="right", fill="x", expand=True)

        ctk.CTkLabel(
            card, text="טקסט קלט:", font=ctk.CTkFont(size=13, weight="bold"), text_color=Theme.TEXT_PRIMARY
        ).pack(pady=(5, 2), padx=20, anchor="e")
        self.input_box = ctk.CTkTextbox(
            card, height=160, corner_radius=10, fg_color=Theme.BG, border_width=1, border_color=Theme.BORDER
        )
        self.input_box._rtl_raw = True  # editable free-text input, read back via .get() - must stay logical-order
        self.input_box.pack(pady=(0, 12), padx=20, fill="x")

        button_row = ctk.CTkFrame(card, fg_color="transparent")
        button_row.pack(pady=(0, 15), padx=20, fill="x")
        self.btn_clear = ctk.CTkButton(
            button_row, text="🗑️ נקה", height=44, corner_radius=10,
            fg_color=Theme.NEUTRAL, hover_color=Theme.NEUTRAL_HOVER, command=self._clear
        )
        self.btn_clear.pack(side="right", padx=(10, 0))
        self.btn_run = ctk.CTkButton(
            button_row, text="▶️ הרץ", height=44, corner_radius=10, font=ctk.CTkFont(size=15, weight="bold"),
            fg_color=Theme.ACCENT_PURPLE, hover_color=Theme.ACCENT_PURPLE_HOVER, command=self._run_command
        )
        self.btn_run.pack(side="right", fill="x", expand=True)

        ctk.CTkLabel(
            card, text="תוצאה:", font=ctk.CTkFont(size=13, weight="bold"), text_color=Theme.TEXT_PRIMARY
        ).pack(pady=(0, 2), padx=20, anchor="e")
        self.output_box = ctk.CTkTextbox(
            card, height=220, corner_radius=10, fg_color=Theme.BG, border_width=1, border_color=Theme.BORDER
        )
        self.output_box.pack(pady=(0, 10), padx=20, fill="both", expand=True)
        self.output_box.configure(state="disabled")

        self.lbl_status = ctk.CTkLabel(card, text="", font=ctk.CTkFont(size=12), text_color=Theme.TEXT_MUTED)
        self.lbl_status.pack(pady=(0, 15), padx=20, anchor="e")

    def _clear(self):
        self.input_box.delete("1.0", "end")
        self.output_box.configure(state="normal")
        self.output_box.delete("1.0", "end")
        self.output_box.configure(state="disabled")
        self.lbl_status.configure(text="")

    def _run_command(self):
        if self.is_running:
            return
        raw = self.input_box.get("1.0", "end").strip()
        if not raw:
            return

        selected_key = self._label_to_key.get(self.command_var.get(), "auto")
        if selected_key == "auto":
            # An explicit dropdown pick always wins; "auto" also honors a /command typed
            # directly at the start of the input, falling back to model auto-detection.
            inline_key, remaining = extract_inline_command(raw)
            command_key = inline_key or "auto"
            text_to_send = remaining if inline_key else raw
        else:
            command_key = selected_key
            text_to_send = raw

        self.is_running = True
        self.btn_run.configure(state="disabled", text="⏳ מעבד...")
        self.lbl_status.configure(text=f"מריץ {command_key}...")
        self.output_box.configure(state="normal")
        self.output_box.delete("1.0", "end")
        self.output_box.insert("1.0", "מעבד...")
        self.output_box.configure(state="disabled")

        threading.Thread(target=self._run_in_background, args=(command_key, text_to_send), daemon=True).start()

    def _run_in_background(self, command_key, text_to_send):
        try:
            result = run_text_utility_command(self.model_name, command_key, text_to_send)
        except Exception as e:
            logging.exception("Text utility command failed")
            result = f"❌ שגיאה: {e}"
        self.after(0, self._show_result, result)

    def _show_result(self, result):
        self.output_box.configure(state="normal")
        self.output_box.delete("1.0", "end")
        self.output_box.insert("1.0", result)
        self.output_box.configure(state="disabled")
        self.btn_run.configure(state="normal", text="▶️ הרץ")
        self.lbl_status.configure(text="הושלם!")
        self.is_running = False


class AnimeTranslatorApp(_DnDCTk):
    def _apply_app_icon(self):
        """Set the real app icon (window titlebar + taskbar) instead of Tk's default feather
        icon. Toplevel windows (modals, the text-utility panel) inherit this from the root
        automatically on Windows, so this one call covers the whole app."""
        try:
            self.iconbitmap(resource_path("icon.ico"))
        except Exception as e:
            logging.error(f"Failed to set app icon: {e}")

    def report_callback_exception(self, exc, val, tb):
        """Override Tkinter's default handler for exceptions raised inside any callback it
        drives directly - button commands, and critically every self.after(0, ...) call,
        which is how _ui (see its docstring) marshals ALL of the batch worker thread's GUI
        updates onto the main thread. The default implementation only calls
        traceback.print_exception(exc, val, tb) - straight to stderr, never through logging
        - so a failure here previously vanished with no trace in error_log.txt while leaving
        the run looking stuck (buttons disabled, spinner frozen) with no explanation why."""
        logging.error("Uncaught exception in Tkinter callback", exc_info=(exc, val, tb))
        _show_crash_dialog("Tkinter callback", val)

    def __init__(self, hw_profile=None):
        super().__init__()
        global _APP_INSTANCE
        _APP_INSTANCE = self



        self.title("אנימה טרנסלטור פרו")
        self.geometry("1050x840")
        self.minsize(950, 720)
        self.configure(fg_color=Theme.BG)
        self._apply_app_icon()

        cleanup_stale_temp_files()
        stale = detect_stale_processes()
        if stale:
            logging.warning(f"Detected {len(stale)} possibly-stale process(es) at startup (not auto-terminated): {stale}")

        self.settings = Settings.load()
        self.hw_profile = hw_profile or HardwareProfile.detect()
        self.video_queue = []  # list of {"path", "status", "row", "lbl_status", "btn_remove"}
        self.is_processing = False
        self.cancel_requested = False
        self.current_process = None
        self.process_start_time = None
        self.batch_total_files = 0
        self.batch_completed_files = 0
        self.completed_paths = []
        self.last_output_dir = None
        self.last_output_path = None  # most recently finished file's own path, not just its dir - see CompletionDialog's "play in VLC" button
        self._cooldown_dialog = None  # live CooldownDialog instance while a thermal/CPU-load pause is showing, see _show_cooldown_popup
        self.tray_icon = None # Initialize tray_icon attribute
        self._ollama_fail_streak = 0
        self._eta_ema_seconds_per_file = None  # EMA of actual per-file duration, for a steady ETA
        self._current_file_start_time = None
        # Line-level rate/ETA for the translation phase specifically (see _on_translate_progress)
        # - complements _eta_ema_seconds_per_file above rather than replacing it: that one
        # estimates the whole multi-file batch from completed FILES, which has zero samples
        # until file #1 finishes and says nothing about progress speed DURING a file's own
        # translation step. Reset per-file in _process_single_file, not carried across files -
        # a genre/GPU-load change between files would make a carried-over rate misleading.
        self._line_rate_phase_start_time = None
        self._line_rate_last_calc_time = None
        self._line_rate_lines_per_min = None

        # Hardsub encoder tiers that have already failed once this session (see
        # _burn_netflix_hardsub) - session-lifetime, since a GPU encoder that's
        # unsupported/crashes on this machine's driver+hardware combo will fail identically on
        # every subsequent file in the queue; skipping it straight away avoids re-eating a
        # multi-second crash (or worse, an actual driver-level hang) once per file.
        self._broken_hardsub_encoders = set()

        # Setup Tray Icon after successful activation
        self.setup_tray_icon()

        self._create_widgets()
        self._center_window()
        self._setup_drag_and_drop()

        if VLC_AVAILABLE:
            # First-ever vlc.Instance() in a process pays a real, synchronous cost (loading
            # libvlc.dll + scanning/caching its plugin directory) - VlcVideoPlayer creates a
            # fresh Instance() per open (Subtitle Editor, the "play & check result" preview),
            # and since _setup_vlc runs via self.after(...) that cost lands on the MAIN thread,
            # which is what made the FIRST video preview a user ever opens freeze the whole
            # window for a few seconds (Windows shows this as "Not Responding") even though
            # every later preview in the same session was fine (confirmed via user report,
            # 2026-07-25 - "only the first time"). Paying that one-time cost here instead, on a
            # background thread, quietly during normal startup (file selection, reading the
            # queue) rather than the moment the user actually wants to watch something, avoids
            # that freeze without changing VlcVideoPlayer's own instance-per-open design at all.
            threading.Thread(target=self._prewarm_vlc, daemon=True).start()

        # Best-effort, background, once per app start - see TranslationCache.prune_stale_versions
        # for why this is always safe to delete. On its own thread since it may VACUUM (a full
        # rewrite of the cache DB file) on a long-lived install with a lot of pruned history,
        # which must never delay window creation.
        threading.Thread(target=TranslationCache.prune_stale_versions, daemon=True).start()

        vram_note = f", {self.hw_profile['vram_gb']:.1f}GB VRAM" if self.hw_profile["cuda_available"] else ""
        self._log(
            f"💻 בדיקת חומרה (Hardware Benchmark): "
            f"{'CUDA GPU' if self.hw_profile['cuda_available'] else 'CPU בלבד'}, "
            f"{self.hw_profile['cpu_count']} ליבות, "
            f"{self.hw_profile['ram_gb']:.1f}GB RAM{vram_note}"
        )
        self._log(f"🤖 כוונון אוטומטי חכם ימליץ על מודל: {HardwareProfile.select_whisper_model(self.hw_profile)}")
        if not os.path.exists(FFMPEG_PATH):
            self.after(100, self._show_ffmpeg_missing_warning)
        self.after(150, self._show_launch_dialogs)
        self.after(300, self._check_crash_recovery)

        # Handle close event
        self.protocol("WM_DELETE_WINDOW", self._on_close)

    def _center_window(self):
        # A full update() (not just update_idletasks()) is required here, not optional - for a
        # dialog with enough content that Tk's initial geometry pass is still in progress
        # (verified with SubtitleEditorDialog's video player + subtitle table), update_idletasks()
        # alone can return a premature, too-small winfo_width/height BEFORE layout finishes,
        # and the geometry() call below would then forcibly shrink the whole window to that
        # wrong size - which also broke the embedded VLC video surface's rendering.
        self.update()
        w, h = self.winfo_width(), self.winfo_height()
        x, y = (self.winfo_screenwidth() - w)//2, (self.winfo_screenheight() - h)//2
        self.geometry(f"{w}x{h}+{x}+{y}")

    def _prewarm_vlc(self):
        """Pays libvlc's one-time DLL-load/plugin-scan cost early, off the main thread - see the
        call site in __init__. Throwaway instance, immediately released; VlcVideoPlayer still
        creates its own fresh vlc.Instance() per open exactly as before, this just makes THAT
        call cheap by the time it happens."""
        try:
            warm = vlc.Instance("--no-xlib", "--quiet", "--vout=wingdi")
            warm.release()
        except Exception as e:
            logging.warning(f"VLC pre-warm failed (non-fatal, first video preview may be slower): {e}")

    def _show_ffmpeg_missing_warning(self):
        FFmpegMissingModal(self)

    def _show_launch_dialogs(self):
        # The legal disclaimer must be explicitly accepted before anything else - it isn't
        # tied to first_launch alone, so it stays required even if history.json is edited by hand.
        if not self.settings.get("disclaimer_accepted", False):
            def on_accept():
                self.settings["disclaimer_accepted"] = True
                Settings.save(self.settings)
                self._show_welcome_if_first_launch()
            DisclaimerModal(self, on_accept=on_accept)
        else:
            self._show_welcome_if_first_launch()

    def _show_welcome_if_first_launch(self):
        if self.settings.get("first_launch", True):
            self.settings["first_launch"] = False
            Settings.save(self.settings)
            self.after(100, lambda: WelcomeModal(self))

    def _write_batch_state(self):
        try:
            state = {
                "queue": [item["path"] for item in self.video_queue],
                "completed": list(self.completed_paths),
                "mode": self.mode_var.get(),
            }
            with open(STATE_FILE, "w", encoding="utf-8") as f:
                json.dump(state, f, ensure_ascii=False)
        except Exception as e:
            logging.error(f"Failed to write batch state: {e}")

    def _clear_batch_state(self):
        try:
            if os.path.exists(STATE_FILE):
                os.remove(STATE_FILE)
        except Exception as e:
            logging.error(f"Failed to clear batch state: {e}")

    def _check_crash_recovery(self):
        if not os.path.exists(STATE_FILE):
            return
        try:
            with open(STATE_FILE, "r", encoding="utf-8") as f:
                state = json.load(f)
            completed = set(state.get("completed", []))
            pending = [p for p in state.get("queue", []) if p not in completed and os.path.exists(p)]
        except Exception as e:
            logging.error(f"Failed to read batch state: {e}")
            self._clear_batch_state()
            return

        if not pending:
            self._clear_batch_state()
            return

        resume = messagebox.askyesno(
            "שחזור תור קודם",
            f"נמצא תור לא גמור מהפעלה קודמת שהופסקה (כנראה עקב קריסה או סגירה) - "
            f"{len(pending)} קבצים נותרו לעיבוד. האם לשחזר את התור ולהמשיך?"
        )
        if resume:
            existing = {item["path"] for item in self.video_queue}
            added = 0
            for p in pending:
                if p not in existing:
                    self._add_to_queue(p)
                    existing.add(p)
                    added += 1
            saved_mode = state.get("mode")
            if saved_mode in ("netflix", "express", "srt_only"):
                self.mode_var.set(saved_mode)
            self._refresh_queue_summary()
            self._log(f"🔄 שוחזר תור מהפעלה קודמת - {added} קבצים נוספו לתור")
        self._clear_batch_state()

    def _ui(self, func, *args, **kwargs):
        """Marshal a GUI mutation onto the Tk main loop. Tk/Tcl is not thread-safe - calling
        widget methods (including creating a new Toplevel) directly from the background batch
        thread is undefined behavior and the main real-world cause of this app's GUI freezing
        or crashing mid-batch. Every widget touch reachable from _run_batch/_process_single_file
        must go through this instead of calling the widget directly."""
        self.after(0, lambda: func(*args, **kwargs))

    def _set_progress(self, fraction: float, status_text: str = None):
        self._ui(self._set_progress_ui, fraction, status_text)

    def _set_progress_ui(self, fraction: float, status_text: str = None):
        self.progress_bar.set(fraction)
        percent = int(fraction * 100)
        self.lbl_progress_percent.configure(text=f"{percent}%")
        if status_text:
            self.lbl_status.configure(text=status_text)
        self._update_estimated_time(fraction)
        if self.tray_icon:
            try:
                self.tray_icon.title = f"AnimeTranslatorPro: {percent}% Done"
            except Exception:
                pass

    def _set_file_progress(self, fraction: float):
        self._ui(self.file_progress_bar.set, max(0.0, min(fraction, 1.0)))

    def _set_stage(self, stage_key):
        """Highlight the active pipeline stage pill (see PIPELINE_STAGES) and mark every
        stage before it as completed, so the row reads left-to-right as real progress
        instead of a single spinner with no sense of how far along the batch is."""
        self._ui(self._set_stage_ui, stage_key)

    def _set_stage_ui(self, stage_key):
        keys = [k for k, _ in PIPELINE_STAGES]
        if stage_key == "done":
            active_idx = len(keys)  # past the last stage - everything shows completed
        elif stage_key in keys:
            active_idx = keys.index(stage_key)
        else:
            active_idx = -1  # None/unrecognized - reset to all-pending
        for idx, key in enumerate(keys):
            pill = self.stage_pills[key]
            if idx < active_idx:
                pill.configure(fg_color=Theme.SUCCESS, text_color=Theme.BG)
            elif idx == active_idx:
                pill.configure(fg_color=Theme.ACCENT_PURPLE, text_color=Theme.TEXT_PRIMARY)
            else:
                pill.configure(fg_color=Theme.NEUTRAL, text_color=Theme.TEXT_MUTED)

    def _update_estimated_time(self, fraction: float):
        if self.process_start_time is None or self.batch_total_files <= 0 or fraction >= 1:
            self.lbl_eta.configure(text="זמן נותר מוערך: 00:00:00")
            return

        total = self.batch_total_files
        completed = self.batch_completed_files
        files_remaining_after_current = max(0, total - completed - 1)

        if self._eta_ema_seconds_per_file and self._current_file_start_time is not None:
            # Steady state: the estimate is driven by an EMA of how long files ACTUALLY took
            # to finish so far in this batch (updated in _run_batch on each completion), not by
            # extrapolating from the current fractional progress tick. The old approach swung
            # wildly between a fast FFmpeg stream-copy step and a slow per-line Ollama
            # translation step; this only moves when a real file finishes, so it's steady.
            per_file = self._eta_ema_seconds_per_file
            elapsed_current = time.time() - self._current_file_start_time
            remaining = files_remaining_after_current * per_file + max(0.0, per_file - elapsed_current)
        elif fraction > 0:
            # Bootstrap only: no file has finished yet in this batch, so there's no EMA sample
            # to base an estimate on - fall back to a simple elapsed/progress projection just
            # until file #1 completes and seeds the EMA above.
            elapsed = time.time() - self.process_start_time
            remaining = elapsed * (1 - fraction) / max(fraction, 0.001)
        else:
            self.lbl_eta.configure(text="זמן נותר מוערך: מחשב...")
            return

        self.lbl_eta.configure(text=f"זמן נותר מוערך: {self._format_eta(remaining)}")

    def _format_eta(self, seconds: float):
        """HH:MM:SS - a single contiguous digit run with no Hebrew unit words interleaved
        between numbers (no 'X דקות Y שניות'). Mixing multiple Hebrew words between separate
        numbers inside an RTL label is exactly what triggers Tk's bidi algorithm to reorder
        the word-blocks unpredictably (the reported "שניות 35 דקות 3" reversal); a single
        LTR-safe numeric run after the Hebrew label prefix renders correctly everywhere."""
        seconds = max(0, int(seconds))
        hours, remainder = divmod(seconds, 3600)
        mins, secs = divmod(remainder, 60)
        return f"{hours:02d}:{mins:02d}:{secs:02d}"

    def _show_cooldown_popup(self, reason_text):
        """Create (or replace) the live CooldownDialog - called via self._ui from the background
        batch thread, see CooldownDialog's docstring for why this exists."""
        if self._cooldown_dialog is not None:
            try:
                self._cooldown_dialog.destroy()
            except Exception:
                pass
        self._cooldown_dialog = CooldownDialog(self, reason_text)

    def _update_cooldown_popup(self, seconds):
        if self._cooldown_dialog is not None:
            self._cooldown_dialog.set_remaining(seconds)

    def _close_cooldown_popup(self):
        if self._cooldown_dialog is not None:
            try:
                self._cooldown_dialog.destroy()
            except Exception:
                pass
            self._cooldown_dialog = None

    def _cooldown_sleep(self, total_seconds):
        """time.sleep(total_seconds), but in 1-second steps that push a live countdown to
        CooldownDialog via self._ui - see its call site (the thermal guard) for why an invisible
        blocking sleep here was itself the complaint (2026-07-26, user report: "the app just
        stops, with no indication when it'll come back"). Also re-checks cancel_requested every
        second rather than sleeping the full duration uninterrupted - a 30-45s thermal cooldown
        must never be the reason an emergency-stop click takes half a minute to actually stop
        the batch."""
        for remaining in range(int(total_seconds), 0, -1):
            if self.cancel_requested:
                raise BatchCancelled("התהליך בוטל על ידי המשתמש")
            self._ui(self._update_cooldown_popup, remaining)
            time.sleep(1)

    def _wait_for_thermal_safety(self, file_label):
        """Thermal Guard: pause before any CPU/GPU-heavy step (not just translation) if the
        system is running hot, so a long batch never cooks a laptop. See ThermalMonitor for what
        "hot" now actually means (real CPU/GPU temperature, not a permanently-safe no-op). This
        is the ONLY pause mechanism in the app - there is deliberately no CPU-load-based trigger
        anywhere: a fast many-core machine legitimately sitting at high CPU% while doing real
        work (FFmpeg encoding, Whisper inference) is not a danger sign and must never pause the
        batch on its own. A pause here is allowed only when a real temperature reading is over
        ThermalMonitor.UNSAFE_TEMP_C.

        Wrapped in try/finally so the CooldownDialog popup always gets closed on every exit path,
        including cancellation (_cooldown_sleep raises BatchCancelled if the user hits emergency-
        stop mid-cooldown) - otherwise a cancelled-while-cooling-down run would leave the popup
        orphaned on screen with nothing left running to ever close it."""
        consecutive_unsafe = 0
        try:
            while not ThermalMonitor.is_safe():
                consecutive_unsafe += 1
                temp = ThermalMonitor.get_temp()
                reason = f"{file_label}\n\nהטמפרטורה הנוכחית ({temp:.0f}°C) גבוהה מהבטוח - ממתין עד שהמערכת תתקרר."
                self._ui(self.lbl_status.configure, text=f"{file_label} - מתקרר...")
                if consecutive_unsafe == 1:
                    self._ui(self._show_cooldown_popup, reason)
                self._log(f"🌡️ המכשיר מתחמם! ({temp:.0f}°C) ממתין 30 שניות להתקררות...")
                logging.debug(f"{file_label}: thermal guard triggered (check #{consecutive_unsafe}, temp={temp}°C)")
                # Fail open rather than hang forever: a bogus/stuck sensor reading (real hardware
                # quirk, not hypothetical) must never be able to freeze a whole batch indefinitely.
                if consecutive_unsafe >= 10:
                    logging.debug(f"{file_label}: thermal guard exceeded {consecutive_unsafe} checks - proceeding anyway")
                    self._log("⚠️ חיישן החום ממשיך לדווח על חום גבוה זמן רב מדי - ממשיך בכל זאת")
                    return
                self._cooldown_sleep(30)
        finally:
            if consecutive_unsafe:
                self._ui(self._close_cooldown_popup)

    def _run_ffmpeg(self, args, cwd=None, timeout=FFMPEG_TIMEOUT_SECONDS):
        """Run an FFmpeg command with hardware-aware thread/priority tuning, tracked via
        self.current_process so the Cancel button can actually terminate it mid-run. Bounded by
        `timeout` so a genuinely stuck FFmpeg process (blocked on a lingering zombie still
        holding the GPU decoder/encoder, a corrupt input, etc.) fails loudly instead of
        freezing the batch forever at whatever progress % it was on."""
        on_battery = ThermalMonitor.is_battery_powered()
        perf_args = HardwareProfile.ffmpeg_extra_args(self.hw_profile)
        if on_battery and not perf_args:
            # Laptop protection: cap threads even on machines that aren't otherwise "low spec",
            # since running flat-out on battery is what causes overheating/battery drain.
            perf_args = ["-threads", str(max(1, self.hw_profile["cpu_count"] // 2))]
        full_args = [args[0]] + perf_args + args[1:] if perf_args else list(args)
        popen_kwargs = {
            "stdout": subprocess.PIPE,
            "stderr": subprocess.PIPE,
            "text": True,
            "cwd": cwd or BASE_DIR,
        }
        if sys.platform == "win32":
            # Always run FFmpeg below normal priority, not just on low-spec/battery machines.
            # This is a background batch job - it should never win a CPU-scheduling fight
            # against a foreground app (a game, a stream, anything the user is actively using).
            # CREATE_NO_WINDOW is combined in (not just BELOW_NORMAL_PRIORITY_CLASS alone) since
            # ffmpeg.exe is a console-subsystem binary - spawned from this windowed (console=False)
            # app without it, Windows still pops a visible console for the child, which stayed
            # open for the whole FFmpeg run until it exited (confirmed via user report, 2026-07-25).
            popen_kwargs["creationflags"] = subprocess.BELOW_NORMAL_PRIORITY_CLASS | subprocess.CREATE_NO_WINDOW

        logging.debug(f"FFmpeg start: {' '.join(full_args)}")
        start_time = time.time()
        self.current_process = subprocess.Popen(full_args, **popen_kwargs)
        try:
            try:
                output, error = self.current_process.communicate(timeout=timeout)
            except subprocess.TimeoutExpired:
                logging.error(f"FFmpeg timed out after {timeout}s, killing process: {' '.join(full_args)}")
                self.current_process.kill()
                self.current_process.communicate()
                raise RuntimeError(
                    f"פקודת FFmpeg נתקעה ולא הגיבה במשך {timeout} שניות - התהליך בוטל אוטומטית. "
                    "בדוק אם יש תהליכי ffmpeg.exe תקועים ב-Task Manager."
                )
            logging.debug(f"FFmpeg done in {time.time() - start_time:.1f}s, returncode={self.current_process.returncode}")
            if self.cancel_requested:
                raise BatchCancelled("התהליך בוטל על ידי המשתמש")
            if self.current_process.returncode != 0:
                logging.debug(f"FFmpeg stderr tail: {error[-2000:] if error else ''}")
                raise subprocess.CalledProcessError(self.current_process.returncode, full_args, output=output, stderr=error)
            return output
        finally:
            self.current_process = None

    def _burn_netflix_hardsub(self, video_path, temp_ass, out_path, file_label):
        """Burn (hardcode) the styled Hebrew ASS subtitles into the video. The subtitles
        filter never touches resolution/SAR/DAR, so the original aspect ratio is preserved,
        and mapping only the source video+audio drops any stray embedded subtitle/data
        streams that could otherwise break muxing.

        Tries four encoder tiers, each falling back to the next on failure:
          1. av1_nvenc - Ada Lovelace's (RTX 40-series) dedicated AV1 hardware encoder. AV1 is
             meaningfully more efficient than H.264 (Netflix-grade compression at the same
             visual quality, noticeably smaller files), and like all NVENC modes it runs on the
             GPU's dedicated video-encode block - separate silicon from the CUDA compute cores
             Whisper and games both use - so it barely touches CPU or compute-bound VRAM. Some
             driver/ffmpeg-build combinations crash outright (access violation) instead of
             cleanly rejecting an unsupported request on non-Ada hardware - see
             _broken_hardsub_encoders below for why that's only ever eaten once per session.
          2. hevc_nvenc - GPU-accelerated HEVC, supported since Pascal (GTX 10-series onward) -
             far more broadly available than av1_nvenc and still meaningfully more efficient
             than H.264.
          3. h264_nvenc - still GPU-accelerated, the most universally supported NVENC mode, for
             hardware/drivers where even hevc_nvenc isn't available.
          4. libx264 - pure CPU software encode, the universal last resort if NVENC itself is
             unavailable (no NVIDIA GPU, or a consumer card's concurrent-session cap already
             hit by OBS/another app).
        Each tier is simply attempted in order via _run_ffmpeg; a non-zero exit code (including
        a hard crash, not just a clean "unsupported" rejection) moves on to the next rather than
        failing the whole file. A tier that fails is remembered for the rest of this session
        (self._broken_hardsub_encoders) and skipped on every later file, instead of re-crashing
        on each one in a multi-file batch."""
        fonts_dir, _ = ensure_hebrew_font_dir()
        srt_arg = f"subtitles='{os.path.basename(temp_ass)}'" if sys.platform == "win32" else f"subtitles={temp_ass}"
        if fonts_dir:
            fontsdir_escaped = fonts_dir.replace("\\", "/").replace(":", "\\:")
            srt_arg += f":fontsdir='{fontsdir_escaped}'"

        def base_args(video_codec_args):
            return [
                FFMPEG_PATH, "-i", video_path,
                "-map", "0:v:0", "-map", "0:a?", "-sn",
                "-vf", srt_arg,
                *video_codec_args,
                "-pix_fmt", "yuv420p",
                "-c:a", "copy",
                "-y", out_path,
            ]

        encoder_tiers = [
            ("av1_nvenc (GPU, Ada Lovelace AV1)",
             ["-c:v", "av1_nvenc", "-preset", "p5", "-rc", "vbr", "-cq", "28", "-b:v", "0"]),
            ("hevc_nvenc (GPU)",
             ["-c:v", "hevc_nvenc", "-preset", "p5", "-rc", "vbr", "-cq", "21", "-b:v", "0"]),
            ("h264_nvenc (GPU)",
             ["-c:v", "h264_nvenc", "-preset", "p5", "-rc", "vbr", "-cq", "19", "-b:v", "0"]),
            ("libx264 (CPU)",
             ["-c:v", "libx264", "-crf", "18", "-preset", "medium"]),
        ]

        last_error = None
        for tier_name, codec_args in encoder_tiers:
            if tier_name in self._broken_hardsub_encoders:
                self._log(f"{file_label}: ⏭️ מדלג על קידוד {tier_name} - נכשל קודם לכן בהרצה הזו")
                continue
            try:
                self._run_ffmpeg(base_args(codec_args), cwd=os.path.dirname(temp_ass))
                return
            except BatchCancelled:
                raise
            except Exception as e:
                last_error = e
                self._broken_hardsub_encoders.add(tier_name)
                self._log(f"{file_label}: ⚠️ קידוד {tier_name} נכשל, מנסה שיטת קידוד הבאה: {e}")
                logging.error(f"Encoder tier '{tier_name}' failed for {video_path}: {e}")

        tried = ", ".join(name for name, _ in encoder_tiers)
        raise RuntimeError(f"כל שיטות הקידוד נכשלו ({tried}): {last_error}")

    def _cancel_translation(self):
        if not self.is_processing:
            return
        self.cancel_requested = True
        self.lbl_status.configure(text="🛑 עצירת חירום - עוצר את התור...")
        self._set_status_pill("עוצר...", Theme.WARNING)
        # Any active FFmpeg process is killed immediately; a Whisper/Ollama step already
        # in flight finishes that single step first, then the batch unwinds and stops.
        if self.current_process is not None and self.current_process.poll() is None:
            try:
                self.current_process.terminate()
                self._log("🛑 עצירת חירום: תהליך FFmpeg הופסק באופן מיידי")
            except Exception as e:
                logging.error(f"Failed to terminate FFmpeg during emergency stop: {e}")
        else:
            self._log("🛑 עצירת חירום התקבלה - התור יעצור מיד לאחר סיום השלב הנוכחי")
        self.btn_cancel.configure(state="disabled")

    def _reset_everything(self):
        """Hard recovery button, always enabled (unlike _cancel_translation, which only does
        anything while is_processing). _cancel_translation is cooperative - it sets a flag the
        batch worker thread notices at its own next check, which is normally near-instant now
        (see _ollama_call/_wait_for_thermal_safety) but still depends on that thread actually
        being able to reach a check at all. This button does not wait for the worker thread's
        cooperation at all: it force-closes any stray dialog (a Manual Review or cooldown popup
        left open/hidden behind another window is exactly the case that can leave the UI looking
        stuck with the emergency-stop button seemingly doing nothing), kills any tracked FFmpeg
        process, and unconditionally puts every widget back to a fresh, idle state. If the batch
        worker thread is still technically alive doing something in the background, it will
        harmlessly notice cancel_requested and exit on its own; either way this makes the UI
        itself usable again immediately, every time, with no dependency on that thread's state."""
        self.cancel_requested = True
        if self.current_process is not None:
            try:
                self.current_process.terminate()
            except Exception:
                pass
            self.current_process = None
        if self._cooldown_dialog is not None:
            try:
                self._cooldown_dialog.destroy()
            except Exception:
                pass
            self._cooldown_dialog = None
        # Force-close any other stray Toplevel (Manual Review's SubtitleEditorDialog, a
        # CompletionDialog, an OutputPreviewDialog, ...) still open from a previous run - exactly
        # the class of "hidden behind something else, batch looks stuck" window this button
        # exists to recover from.
        for child in list(self.winfo_children()):
            if isinstance(child, ctk.CTkToplevel):
                try:
                    child.grab_release()
                except Exception:
                    pass
                try:
                    child.destroy()
                except Exception:
                    pass
        self.is_processing = False
        self.btn_start.configure(state="normal", text="🚀   התחל תרגום")
        self.btn_add_files.configure(state="normal")
        self.btn_clear_queue.configure(state="normal")
        self.btn_cancel.configure(state="normal")
        for item in self.video_queue:
            item["btn_remove"].configure(state="normal")
            if item["status"] == "processing":
                self._set_queue_item_status_ui(item, "waiting")
        self.progress_bar.set(0.0)
        self.lbl_progress_percent.configure(text="0%")
        self.file_progress_bar.set(0.0)
        self._set_stage_ui(None)
        self._set_status_pill("מוכן לעבודה", Theme.SUCCESS)
        self._log("🔄 האפליקציה אופסה למצב התחלתי על ידי המשתמש")
        SleepGuard.allow_sleep()
        self._clear_batch_state()
        self.cancel_requested = False

    def _on_close(self):
        self.withdraw()
        show_toast("AnimeTranslatorPro", "The application is still running in the system tray.")

    def _create_widgets(self):
        # Header
        header = ctk.CTkFrame(self, fg_color="transparent")
        header.pack(pady=(18,5), padx=22, fill="x")
        title_block = ctk.CTkFrame(header, fg_color="transparent")
        title_block.pack(side="left")
        logo_img = get_app_logo_image(34)
        if logo_img:
            ctk.CTkLabel(title_block, image=logo_img, text="").pack(side="left", padx=(0, 10))
        lbl_title = ctk.CTkLabel(
            title_block,
            text="אנימה טרנסלטור פרו",
            font=ctk.CTkFont(size=27, weight="bold"),
            text_color=Theme.ACCENT_BLUE
        )
        lbl_title.pack(side="left")
        ctk.CTkLabel(
            title_block,
            text="  PRO",
            font=ctk.CTkFont(size=13, weight="bold"),
            text_color=Theme.ACCENT_PURPLE
        ).pack(side="left", padx=(2, 0))
        ctk.CTkLabel(
            title_block,
            text=APP_VERSION,
            font=ctk.CTkFont(size=11, weight="bold"),
            text_color=Theme.TEXT_MUTED,
            fg_color=Theme.CARD_ALT,
            corner_radius=8,
            width=36,
            height=20
        ).pack(side="left", padx=(8, 0))

        self.status_pill = ctk.CTkLabel(
            header,
            text="●  מוכן לעבודה",
            font=ctk.CTkFont(size=13, weight="bold"),
            text_color=Theme.SUCCESS,
            fg_color=Theme.CARD_ALT,
            corner_radius=14,
            width=135,
            height=30
        )
        self.status_pill.pack(side="left", padx=(16, 0))

        self.engine_pill = ctk.CTkLabel(
            header,
            text="⚙️ מנוע תרגום: --",
            font=ctk.CTkFont(size=13, weight="bold"),
            text_color=Theme.TEXT_MUTED,
            fg_color=Theme.CARD_ALT,
            corner_radius=14,
            width=155,
            height=30
        )
        self.engine_pill.pack(side="left", padx=(8, 0))

        btn_guide = ctk.CTkButton(
            header,
            text="📖 מדריך למשתמש",
            font=ctk.CTkFont(size=13, weight="bold"),
            height=38,
            corner_radius=10,
            fg_color=Theme.CARD_ALT,
            hover_color=Theme.NEUTRAL_HOVER,
            border_width=1,
            border_color=Theme.BORDER,
            command=lambda: WelcomeModal(self)
        )
        btn_guide.pack(side="right")

        btn_legal = ctk.CTkButton(
            header,
            text="⚖️ תנאי שימוש",
            font=ctk.CTkFont(size=13, weight="bold"),
            height=38,
            corner_radius=10,
            fg_color=Theme.CARD_ALT,
            hover_color=Theme.NEUTRAL_HOVER,
            border_width=1,
            border_color=Theme.BORDER,
            command=lambda: DisclaimerModal(self)
        )
        btn_legal.pack(side="right", padx=(0, 10))

        btn_text_utility = ctk.CTkButton(
            header,
            text="🧠 כלי טקסט חכם",
            font=ctk.CTkFont(size=13, weight="bold"),
            height=38,
            corner_radius=10,
            fg_color=Theme.CARD_ALT,
            hover_color=Theme.NEUTRAL_HOVER,
            border_width=1,
            border_color=Theme.ACCENT_PURPLE,
            command=lambda: TextUtilityPanel(self, self.model_var.get())
        )
        btn_text_utility.pack(side="right", padx=(0, 10))

        # Permanent system footer - always-visible proof the GPU was recognized correctly
        footer = ctk.CTkFrame(self, corner_radius=0, fg_color=Theme.CARD_ALT, height=32)
        footer.pack(side="bottom", fill="x")
        footer.pack_propagate(False)
        if self.hw_profile.get("cuda_available"):
            gpu_label = self.hw_profile.get("gpu_name") or "GPU (CUDA)"
            vram_label = f"{self.hw_profile['vram_gb']:.1f}GB" if self.hw_profile.get("vram_gb") else "--"
            footer_text = f"🎮 GPU: {gpu_label}   |   VRAM: {vram_label}   |   AnimeTranslator Pro {APP_VERSION}"
            footer_color = Theme.SUCCESS
        else:
            footer_text = f"🖥️ מצב CPU בלבד (לא זוהה GPU עם CUDA) - התרגום יהיה איטי יותר   |   AnimeTranslator Pro {APP_VERSION}"
            footer_color = Theme.WARNING
        ctk.CTkLabel(
            footer,
            text=footer_text,
            font=ctk.CTkFont(size=11, weight="bold"),
            text_color=footer_color
        ).pack(pady=5)

        # Main Tabs
        self.tabview = ctk.CTkTabview(
            self,
            corner_radius=15,
            fg_color=Theme.CARD,
            segmented_button_fg_color=Theme.CARD_ALT,
            segmented_button_selected_color=Theme.ACCENT_PURPLE,
            segmented_button_selected_hover_color=Theme.ACCENT_PURPLE_HOVER
        )
        self.tabview.pack(pady=10, padx=20, fill="both", expand=True)
        self.tabview.add("🎬 ראשי")
        self.tabview.add("⚙️ הגדרות")

        # --------------------------
        # MAIN TAB
        # --------------------------
        self.main_frame = self.tabview.tab("🎬 ראשי")
        # Everything lives inside a scrollable frame so the window can be resized freely
        # without ever clipping the Start button or any card below the fold.
        self.main_scroll = ctk.CTkScrollableFrame(self.main_frame, fg_color="transparent")
        self.main_scroll.pack(fill="both", expand=True)

        # File Selection / Batch Queue
        self.file_card = ctk.CTkFrame(self.main_scroll, corner_radius=12, fg_color=Theme.CARD, border_width=2, border_color=Theme.BORDER)
        self.file_card.pack(pady=10, padx=25, fill="x")
        ctk.CTkLabel(
            self.file_card,
            text="1. תור עיבוד קבוצתי (Batch)"
                 + (" - גרור ושחרר קבצים או תיקיות" if DND_AVAILABLE else " - הוסף פרקים לתרגום"),
            font=ctk.CTkFont(size=18, weight="bold"),
            text_color=Theme.TEXT_PRIMARY,
            anchor="e",
            justify="right"
        ).pack(pady=(15, 10), fill="x")

        queue_buttons = ctk.CTkFrame(self.file_card, fg_color="transparent")
        queue_buttons.pack(pady=(0, 8), padx=25, fill="x")

        self.btn_clear_queue = ctk.CTkButton(
            queue_buttons,
            text="🗑️ ניקוי תור",
            font=ctk.CTkFont(size=13, weight="bold"),
            height=42,
            corner_radius=10,
            fg_color=Theme.NEUTRAL,
            hover_color=Theme.NEUTRAL_HOVER,
            command=self._clear_queue
        )
        self.btn_clear_queue.pack(side="right", padx=(10, 0))

        self.btn_add_files = ctk.CTkButton(
            queue_buttons,
            text="➕ הוספת קבצים (ניתן לבחור מספר קבצים ביחד)",
            font=ctk.CTkFont(size=14, weight="bold"),
            height=42,
            corner_radius=10,
            fg_color=Theme.ACCENT_BLUE,
            hover_color=Theme.ACCENT_BLUE_HOVER,
            text_color="#031018",
            command=self._select_videos
        )
        self.btn_add_files.pack(side="right", fill="x", expand=True)

        self.lbl_file = ctk.CTkLabel(
            self.file_card,
            text="התור ריק - לא נבחרו קבצים",
            font=ctk.CTkFont(size=13),
            text_color=Theme.TEXT_MUTED
        )
        self.lbl_file.pack(pady=(0, 10))

        self.queue_frame = ctk.CTkScrollableFrame(
            self.file_card,
            fg_color=Theme.BG,
            corner_radius=10,
            height=170
        )
        self.queue_frame.pack(pady=(0, 15), padx=25, fill="x")

        # Mode Selection
        self.mode_card = ctk.CTkFrame(self.main_scroll, corner_radius=12, fg_color=Theme.CARD, border_width=2, border_color=Theme.BORDER)
        self.mode_card.pack(pady=10, padx=25, fill="x")
        ctk.CTkLabel(
            self.mode_card,
            text="2. בחירת מצב תרגום",
            font=ctk.CTkFont(size=18, weight="bold"),
            anchor="e",
            justify="right"
        ).pack(pady=(15,10), fill="x")
        self.mode_var = ctk.StringVar(value="netflix")
        rtl_mirror_indicator(ctk.CTkRadioButton(
            self.mode_card,
            text="מצב נטפליקס (MP4 עם כתוביות מעוצבות ושרופות - מומלץ לצפייה ישירה)",
            variable=self.mode_var,
            value="netflix",
            font=ctk.CTkFont(size=14),
            fg_color=Theme.ACCENT_BLUE,
            hover_color=Theme.ACCENT_BLUE_HOVER
        )).pack(pady=5, padx=30, anchor="e")
        rtl_mirror_indicator(ctk.CTkRadioButton(
            self.mode_card,
            text="מצב מהיר (MKV עם כתוביות רכות הניתנות להפעלה/כיבוי)",
            variable=self.mode_var,
            value="express",
            font=ctk.CTkFont(size=14),
            fg_color=Theme.ACCENT_BLUE,
            hover_color=Theme.ACCENT_BLUE_HOVER
        )).pack(pady=5, padx=30, anchor="e")
        rtl_mirror_indicator(ctk.CTkRadioButton(
            self.mode_card,
            text="כתוביות בלבד (קובץ SRT בלבד ללא עיבוד וידאו - הכי מהיר)",
            variable=self.mode_var,
            value="srt_only",
            font=ctk.CTkFont(size=14),
            fg_color=Theme.ACCENT_BLUE,
            hover_color=Theme.ACCENT_BLUE_HOVER
        )).pack(pady=(5,20), padx=30, anchor="e")

        quick_test_row = ctk.CTkFrame(self.mode_card, fg_color=Theme.CARD_ALT, corner_radius=10)
        quick_test_row.pack(pady=(0, 20), padx=30, fill="x")
        self.quick_test_var = ctk.BooleanVar(value=False)
        rtl_mirror_indicator(ctk.CTkCheckBox(
            quick_test_row,
            text=f"🧪 הרץ בדיקה מהירה (תרגום של {QUICK_TEST_CLIP_SECONDS // 60} הדקות הראשונות "
                 "בלבד לבדיקת איכות התוצאה)",
            variable=self.quick_test_var,
            font=ctk.CTkFont(size=13, weight="bold"),
            fg_color=Theme.ACCENT_PURPLE,
            hover_color=Theme.ACCENT_PURPLE_HOVER,
            text_color=Theme.TEXT_PRIMARY,
        )).pack(pady=10, padx=15, anchor="e")

        review_row = ctk.CTkFrame(self.mode_card, fg_color=Theme.CARD_ALT, corner_radius=10)
        review_row.pack(pady=(0, 20), padx=30, fill="x")
        self.manual_review_var = ctk.BooleanVar(value=self.settings.get("manual_review_enabled", False))
        rtl_mirror_indicator(ctk.CTkCheckBox(
            review_row,
            text="🔍 פתח מסך עריכה ובקרת איכות לפני סיום העיבוד",
            variable=self.manual_review_var,
            font=ctk.CTkFont(size=13, weight="bold"),
            fg_color=Theme.ACCENT_PURPLE,
            hover_color=Theme.ACCENT_PURPLE_HOVER,
            text_color=Theme.TEXT_PRIMARY,
            command=lambda: self._update_setting("manual_review_enabled", self.manual_review_var.get())
        )).pack(pady=10, padx=15, anchor="e")

        # Live Preview
        self.preview = LivePreviewFrame(self.main_scroll)
        self.preview.pack(pady=10, padx=25, fill="x")

        # Translation Controls
        controls_frame = ctk.CTkFrame(self.main_scroll, corner_radius=12, fg_color=Theme.CARD, border_width=2, border_color=Theme.BORDER)
        controls_frame.pack(pady=10, padx=25, fill="x")
        control_buttons = ctk.CTkFrame(controls_frame, fg_color="transparent")
        control_buttons.pack(pady=(18,18), padx=25, fill="x")

        self.btn_cancel = ctk.CTkButton(
            control_buttons,
            text="🛑 עצירת חירום",
            font=ctk.CTkFont(size=16, weight="bold"),
            height=60,
            width=190,
            corner_radius=14,
            fg_color=Theme.DANGER,
            hover_color=Theme.DANGER_HOVER,
            border_width=2,
            border_color="#FF8A8A",
            command=self._cancel_translation
        )
        self.btn_cancel.pack(side="right", padx=(0,12))

        self.btn_reset = ctk.CTkButton(
            control_buttons,
            text="🔄 איפוס",
            font=ctk.CTkFont(size=14, weight="bold"),
            height=60,
            width=110,
            corner_radius=14,
            fg_color=Theme.NEUTRAL,
            hover_color=Theme.NEUTRAL_HOVER,
            border_width=2,
            border_color=Theme.BORDER,
            command=self._reset_everything
        )
        self.btn_reset.pack(side="right", padx=(0,12))

        self.btn_start = ctk.CTkButton(
            control_buttons,
            text="🚀   התחל תרגום",
            font=ctk.CTkFont(size=20, weight="bold"),
            height=60,
            corner_radius=14,
            fg_color=Theme.ACCENT_PURPLE,
            hover_color=Theme.ACCENT_PURPLE_HOVER,
            border_width=2,
            border_color=Theme.ACCENT_BLUE,
            command=self._start_translation
        )
        self.btn_start.pack(side="right", fill="x", expand=True)

        # Progress & Log
        self.prog_card = ctk.CTkFrame(self.main_scroll, corner_radius=12, fg_color=Theme.CARD, border_width=2, border_color=Theme.BORDER)
        self.prog_card.pack(pady=10, padx=25, fill="x")

        # Stage indicator - "Step X of 3", so the user always knows which phase they're in
        # (subtitle extraction/Whisper vs. Ollama translation vs. final export) without having
        # to read the scrolling log line by line.
        stage_row = ctk.CTkFrame(self.prog_card, fg_color="transparent")
        stage_row.pack(pady=(15, 10), padx=25, fill="x")
        self.stage_pills = {}
        for key, label in PIPELINE_STAGES:
            pill = ctk.CTkLabel(
                stage_row,
                text=label,
                font=ctk.CTkFont(size=12, weight="bold"),
                text_color=Theme.TEXT_MUTED,
                fg_color=Theme.NEUTRAL,
                corner_radius=8,
                height=30,
            )
            pill.pack(side="right", padx=(6, 0), fill="x", expand=True)
            self.stage_pills[key] = pill

        status_row = ctk.CTkFrame(self.prog_card, fg_color="transparent")
        status_row.pack(pady=(5,5), padx=25, fill="x")
        self.lbl_status = ctk.CTkLabel(
            status_row,
            text="מוכן להתחלה",
            font=ctk.CTkFont(size=14, weight="bold"),
            text_color=Theme.TEXT_PRIMARY
        )
        self.lbl_status.pack(side="right")
        self.lbl_batch_counter = ctk.CTkLabel(
            status_row,
            text="",
            font=ctk.CTkFont(size=13, weight="bold"),
            text_color=Theme.ACCENT_BLUE
        )
        self.lbl_batch_counter.pack(side="left")
        self.lbl_eta = ctk.CTkLabel(
            self.prog_card,
            text="זמן נותר מוערך: 00:00:00",
            font=ctk.CTkFont(size=13),
            text_color=Theme.TEXT_MUTED
        )
        self.lbl_eta.pack(pady=(0,5), padx=25, anchor="e")

        # Live translation-engine indicator: reflects which backend is ACTUALLY translating
        # right now, not just which one is selected in Settings - flips to the local/fallback
        # text+color the moment _llm_call gives up on cloud for this run (see
        # _refresh_engine_status_label, called from _llm_call and _run_batch).
        self.lbl_engine_status = ctk.CTkLabel(
            self.prog_card, text="", font=ctk.CTkFont(size=13, weight="bold"), text_color=Theme.TEXT_MUTED
        )
        self.lbl_engine_status.pack(pady=(0, 10), padx=25, anchor="e")
        self._refresh_engine_status_label()

        # Current-file progress (blue) - resets and fills for every file in the queue.
        ctk.CTkLabel(
            self.prog_card, text="התקדמות הקובץ הנוכחי", font=ctk.CTkFont(size=12, weight="bold"),
            text_color=Theme.TEXT_MUTED
        ).pack(pady=(0, 2), padx=25, anchor="e")
        self.file_progress_bar = ctk.CTkProgressBar(
            self.prog_card, height=14, corner_radius=7,
            fg_color=Theme.NEUTRAL, progress_color=Theme.ACCENT_BLUE
        )
        self.file_progress_bar.set(0)
        self.file_progress_bar.pack(pady=(0, 12), padx=25, fill="x")

        # Overall batch progress (purple) - the big headline number across the whole queue.
        ctk.CTkLabel(
            self.prog_card, text="התקדמות כללית של האצווה", font=ctk.CTkFont(size=12, weight="bold"),
            text_color=Theme.TEXT_MUTED
        ).pack(pady=(0, 2), padx=25, anchor="e")
        self.progress_bar = ctk.CTkProgressBar(
            self.prog_card,
            height=20,
            corner_radius=8,
            fg_color=Theme.NEUTRAL,
            progress_color=Theme.ACCENT_PURPLE
        )
        self.progress_bar.pack(pady=(0,10), padx=25, fill="x")
        self.lbl_progress_percent = ctk.CTkLabel(
            self.prog_card,
            text="0%",
            font=ctk.CTkFont(size=13, weight="bold"),
            text_color=Theme.ACCENT_PURPLE
        )
        self.lbl_progress_percent.pack(pady=(0,15), padx=25, anchor="e")

        self.log_card = ctk.CTkFrame(self.main_scroll, corner_radius=12, fg_color=Theme.CARD, border_width=2, border_color=Theme.BORDER)
        self.log_card.pack(pady=(10, 20), padx=25, fill="x")
        log_header = ctk.CTkFrame(self.log_card, fg_color="transparent")
        log_header.pack(pady=(10, 5), padx=15, fill="x")
        ctk.CTkLabel(
            log_header,
            text="💻 יומן תהליך (עדכון חי בזמן אמת)",
            font=ctk.CTkFont(size=16, weight="bold"),
            text_color=Theme.TEXT_PRIMARY
        ).pack(side="right")
        ctk.CTkButton(
            log_header,
            text="📋 העתק יומן שגיאות",
            font=ctk.CTkFont(size=12, weight="bold"),
            height=30,
            corner_radius=8,
            fg_color=Theme.CARD_ALT,
            hover_color=Theme.NEUTRAL_HOVER,
            border_width=1,
            border_color=Theme.BORDER,
            command=self._copy_log_to_clipboard
        ).pack(side="left")
        self.log_text = ctk.CTkTextbox(
            self.log_card,
            height=220,
            font=ctk.CTkFont(family="Consolas", size=12),
            fg_color=Theme.BG,
            text_color="#A1A1AA",
            corner_radius=8,
            border_width=0,
            state="disabled"
        )
        self.log_text.pack(pady=(0,15), padx=15, fill="x")

        # --------------------------
        # SETTINGS TAB
        # --------------------------
        self.settings_frame = self.tabview.tab("⚙️ הגדרות")

        # Device status dashboard - reflects the REAL detected hardware/fallback state
        # (HardwareProfile.detect(), see hw_profile) instead of a hardcoded "CUDA-only, locked"
        # claim. Whisper and the Hebrew fluency check both already have real CPU fallback paths
        # (see HardwareProfile.whisper_backend and HebrewFluencyScorer) - this card used to flatly
        # contradict that working behavior, which would make a non-NVIDIA user think the app
        # can't run for them at all when it actually can, just slower.
        dev_card = ctk.CTkFrame(self.settings_frame, corner_radius=12, fg_color=Theme.CARD, border_width=2, border_color=Theme.BORDER)
        dev_card.pack(pady=15, padx=25, fill="x")
        ctk.CTkLabel(dev_card, text="🎛️ מכשיר עיבוד", font=ctk.CTkFont(size=18, weight="bold")).pack(pady=(15,10))
        cuda_on = self.hw_profile["cuda_available"]
        if cuda_on:
            gpu_label = self.hw_profile.get("gpu_name") or "GPU"
            hw_status_text = f"⚡ {gpu_label} (CUDA) - האצת GPU פעילה"
        else:
            hw_status_text = "💻 מצב CPU - לא זוהה כרטיס GPU נתמך (האפליקציה עדיין פועלת, רק לאט יותר)"
        self.lbl_hw_status = ctk.CTkLabel(
            dev_card,
            text=hw_status_text,
            font=ctk.CTkFont(size=14, weight="bold"),
            text_color=Theme.SUCCESS if cuda_on else Theme.WARNING,
            fg_color=Theme.CARD_ALT,
            corner_radius=10,
            height=42
        )
        self.lbl_hw_status.pack(pady=(0,8), padx=25, fill="x")
        self.lbl_mem_status = ctk.CTkLabel(
            dev_card, text="", font=ctk.CTkFont(size=12), text_color=Theme.TEXT_MUTED
        )
        self.lbl_mem_status.pack(pady=(0,15), padx=25, fill="x")
        self._update_hw_status_loop()

        # Whisper Engine (Hardware-Aware Hybrid Engine)
        whisper_card = ctk.CTkFrame(self.settings_frame, corner_radius=12, fg_color=Theme.CARD, border_width=2, border_color=Theme.BORDER)
        whisper_card.pack(pady=10, padx=25, fill="x")
        ctk.CTkLabel(whisper_card, text="🧠 מנוע זיהוי דיבור (Whisper)", font=ctk.CTkFont(size=18, weight="bold")).pack(pady=(15, 5))
        vram_text = f" | {self.hw_profile['vram_gb']:.0f}GB VRAM" if self.hw_profile["cuda_available"] else ""
        ctk.CTkLabel(
            whisper_card,
            text=f"חומרה שזוהתה: {'CUDA GPU' if self.hw_profile['cuda_available'] else 'CPU בלבד'} | "
                 f"{self.hw_profile['ram_gb']:.0f}GB RAM{vram_text}",
            font=ctk.CTkFont(size=12), text_color=Theme.TEXT_MUTED
        ).pack(pady=(0, 12))

        self.whisper_mode_var = ctk.StringVar(value="auto")
        rtl_mirror_indicator(ctk.CTkRadioButton(
            whisper_card, text="🤖 כוונון אוטומטי חכם - Smart Auto-Tune (מומלץ)",
            variable=self.whisper_mode_var, value="auto",
            font=ctk.CTkFont(size=14), fg_color=Theme.ACCENT_BLUE, hover_color=Theme.ACCENT_BLUE_HOVER,
            command=self._on_whisper_mode_change
        )).pack(anchor="e", padx=25, pady=3)
        rtl_mirror_indicator(ctk.CTkRadioButton(
            whisper_card, text="⚙️ בחירה ידנית של גודל מודל",
            variable=self.whisper_mode_var, value="manual",
            font=ctk.CTkFont(size=14), fg_color=Theme.ACCENT_BLUE, hover_color=Theme.ACCENT_BLUE_HOVER,
            command=self._on_whisper_mode_change
        )).pack(anchor="e", padx=25, pady=(3, 10))

        self.whisper_size_var = ctk.StringVar(value=HardwareProfile.select_whisper_model(self.hw_profile))
        self.whisper_size_menu = ctk.CTkOptionMenu(
            whisper_card,
            values=list(WHISPER_MODEL_REQUIREMENTS.keys()),
            font=ctk.CTkFont(size=14),
            fg_color=Theme.CARD_ALT,
            button_color=Theme.ACCENT_BLUE,
            button_hover_color=Theme.ACCENT_BLUE_HOVER,
            variable=self.whisper_size_var,
            state="disabled"
        )
        self.whisper_size_menu.pack(pady=(0, 15), padx=25, fill="x")

        # Model
        model_card = ctk.CTkFrame(self.settings_frame, corner_radius=12, fg_color=Theme.CARD, border_width=2, border_color=Theme.BORDER)
        model_card.pack(pady=10, padx=25, fill="x")
        ctk.CTkLabel(model_card, text="🤖 מודל Ollama", font=ctk.CTkFont(size=18, weight="bold")).pack(pady=(15,10))
        self.model_var = ctk.StringVar(value=self.settings["model"])
        ctk.CTkOptionMenu(
            model_card,
            values=["gemma2:9b"],  # sole supported translation model since 2026-07-18 - see the
                                   # DEFAULTS["model"] comment in Settings for why deepseek-r1:8b/
                                   # llama3.1:8b/qwen2.5:7b were dropped from this list
            font=ctk.CTkFont(size=14),
            fg_color=Theme.CARD_ALT,
            button_color=Theme.ACCENT_BLUE,
            button_hover_color=Theme.ACCENT_BLUE_HOVER,
            variable=self.model_var,
            command=lambda v: self._update_setting("model", v)
        ).pack(pady=(0,15), padx=25, fill="x")

        self.critic_stage_var = ctk.BooleanVar(value=self.settings.get("enable_critic_stage", False))
        rtl_mirror_indicator(ctk.CTkCheckBox(
            model_card,
            text="🧐 שלב ביקורת/עריכה נוסף (Ensemble דו-שלבי) - איטי יותר, איכות גבוהה יותר",
            variable=self.critic_stage_var,
            font=ctk.CTkFont(size=13, weight="bold"),
            fg_color=Theme.ACCENT_PURPLE,
            hover_color=Theme.ACCENT_PURPLE_HOVER,
            text_color=Theme.TEXT_PRIMARY,
            command=lambda: self._update_setting("enable_critic_stage", self.critic_stage_var.get())
        )).pack(pady=(0, 8), padx=25, anchor="e")

        self.fluency_check_var = ctk.BooleanVar(value=self.settings.get("enable_fluency_check", True))
        rtl_mirror_indicator(ctk.CTkCheckBox(
            model_card,
            text="🇮🇱 בדיקת שטף עברית מקומית (dictaBERT) - מזהה ניסוח לא טבעי ומנסח מחדש",
            variable=self.fluency_check_var,
            font=ctk.CTkFont(size=13, weight="bold"),
            fg_color=Theme.ACCENT_PURPLE,
            hover_color=Theme.ACCENT_PURPLE_HOVER,
            text_color=Theme.TEXT_PRIMARY,
            command=lambda: self._update_setting("enable_fluency_check", self.fluency_check_var.get())
        )).pack(pady=(0, 8), padx=25, anchor="e")

        self.vision_context_var = ctk.BooleanVar(value=self.settings.get("enable_vision_context", True))
        rtl_mirror_indicator(ctk.CTkCheckBox(
            model_card,
            text="👁️ ניתוח חזותי לזיהוי מגדר (Vision) - בודק פריימים מהוידאו בשורות דו-משמעיות",
            variable=self.vision_context_var,
            font=ctk.CTkFont(size=13, weight="bold"),
            fg_color=Theme.ACCENT_PURPLE,
            hover_color=Theme.ACCENT_PURPLE_HOVER,
            text_color=Theme.TEXT_PRIMARY,
            command=lambda: self._update_setting("enable_vision_context", self.vision_context_var.get())
        )).pack(pady=(0, 8), padx=25, anchor="e")

        self.vision_model_var = ctk.StringVar(value=self.settings.get("vision_model", "qwen2.5vl:7b"))
        ctk.CTkOptionMenu(
            model_card,
            values=["qwen2.5vl:7b", "moondream", "llava:7b"],
            font=ctk.CTkFont(size=13),
            fg_color=Theme.CARD_ALT,
            button_color=Theme.ACCENT_PURPLE,
            button_hover_color=Theme.ACCENT_PURPLE_HOVER,
            variable=self.vision_model_var,
            command=lambda v: self._update_setting("vision_model", v)
        ).pack(pady=(0, 15), padx=25, fill="x")

        # Sign/on-screen-text OCR translation (Stage B) - its own card, separate from model_card,
        # since it's a video-analysis feature rather than a translation-quality toggle.
        ocr_card = ctk.CTkFrame(self.settings_frame, corner_radius=12, fg_color=Theme.CARD, border_width=2, border_color=Theme.BORDER)
        ocr_card.pack(pady=10, padx=25, fill="x")
        ctk.CTkLabel(ocr_card, text="🪧 תרגום שלטים על המסך (OCR)", font=ctk.CTkFont(size=18, weight="bold")).pack(pady=(15, 10))
        self.sign_translation_var = ctk.BooleanVar(value=self.settings.get("enable_sign_translation", False))
        rtl_mirror_indicator(ctk.CTkCheckBox(
            ocr_card,
            text="📝 זיהוי ותרגום טקסט על המסך (EasyOCR) - מוסיף זמן עיבוד משמעותי, פועל רק במצב Hardsub",
            variable=self.sign_translation_var,
            font=ctk.CTkFont(size=13, weight="bold"),
            fg_color=Theme.ACCENT_PURPLE,
            hover_color=Theme.ACCENT_PURPLE_HOVER,
            text_color=Theme.TEXT_PRIMARY,
            command=lambda: self._update_setting("enable_sign_translation", self.sign_translation_var.get())
        )).pack(pady=(0, 8), padx=25, anchor="e")

        # Hard cap on translated signs per file (see _translate_sign_texts) - user-adjustable
        # since 15 is a judgment call, not a technical limit. A dropdown of presets rather than
        # free-text entry, consistent with vision_model_var above and to avoid parsing/validating
        # arbitrary numeric input.
        max_signs_row = ctk.CTkFrame(ocr_card, fg_color="transparent")
        max_signs_row.pack(pady=(0, 15), padx=25, fill="x")
        ctk.CTkLabel(
            max_signs_row, text="מגבלת שלטים מתורגמים לקובץ (מונע עומס בפתיחים/סיומים):",
            font=ctk.CTkFont(size=13), text_color=Theme.TEXT_MUTED
        ).pack(side="right", padx=(0, 10))
        self.max_signs_var = ctk.StringVar(value=str(self.settings.get("max_signs_per_file", 15)))
        ctk.CTkOptionMenu(
            max_signs_row,
            values=["5", "10", "15", "20", "30", "50"],
            width=80,
            font=ctk.CTkFont(size=13),
            fg_color=Theme.CARD_ALT,
            button_color=Theme.ACCENT_PURPLE,
            button_hover_color=Theme.ACCENT_PURPLE_HOVER,
            variable=self.max_signs_var,
            command=lambda v: self._update_setting("max_signs_per_file", int(v))
        ).pack(side="left")

        # Output Path
        out_card = ctk.CTkFrame(self.settings_frame, corner_radius=12, fg_color=Theme.CARD, border_width=2, border_color=Theme.BORDER)
        out_card.pack(pady=10, padx=25, fill="x")
        ctk.CTkLabel(out_card, text="📁 הגדרות פלט", font=ctk.CTkFont(size=18, weight="bold")).pack(pady=(15,10))
        self.out_mode_var = ctk.StringVar(value=self.settings["output_mode"])
        rtl_mirror_indicator(ctk.CTkRadioButton(
            out_card, text="שמור ליד קובץ הוידאו המקורי", variable=self.out_mode_var, value="next_to_video",
            font=ctk.CTkFont(size=14), fg_color=Theme.ACCENT_BLUE, hover_color=Theme.ACCENT_BLUE_HOVER,
            command=lambda: self._update_setting("output_mode", "next_to_video")
        )).pack(pady=5, padx=30, anchor="e")
        self.custom_frame = ctk.CTkFrame(out_card, fg_color="transparent")
        self.custom_frame.pack(pady=(5,15), padx=25, fill="x")
        rtl_mirror_indicator(ctk.CTkRadioButton(
            self.custom_frame, text="שמור בתיקיה מותאמת:", variable=self.out_mode_var, value="custom_folder",
            font=ctk.CTkFont(size=14), fg_color=Theme.ACCENT_BLUE, hover_color=Theme.ACCENT_BLUE_HOVER,
            command=lambda: self._update_setting("output_mode", "custom_folder")
        )).pack(side="right")
        self.entry_out = ctk.CTkEntry(
            self.custom_frame, font=ctk.CTkFont(size=13), fg_color=Theme.CARD_ALT
        )
        self.entry_out.pack(side="left", padx=(10,10), fill="x", expand=True)
        self.entry_out.insert(0, self.settings["output_folder"])
        ctk.CTkButton(
            self.custom_frame, text="עיון", height=35, corner_radius=8,
            fg_color=Theme.ACCENT_BLUE, hover_color=Theme.ACCENT_BLUE_HOVER,
            command=self._select_output_folder
        ).pack(side="right")

    def _log(self, msg):
        try:
            with open(SESSION_LOG_FILE, "a", encoding="utf-8") as f:
                f.write(f"[{datetime.now().strftime('%Y-%m-%d %H:%M:%S')}] {msg}\n")
        except Exception:
            pass

        def update_log():
            self.log_text.configure(state="normal")
            self.log_text.insert("end", f"[{datetime.now().strftime('%H:%M:%S')}] {msg}\n")
            self.log_text.see("end")
            self.log_text.configure(state="disabled")
        self.after(0, update_log)

    def _copy_log_to_clipboard(self):
        # Read the process log from SESSION_LOG_FILE (written in parallel - see _log) rather
        # than scraping self.log_text directly: it's the authoritative plain-text record of
        # every log line for the whole session, independent of however much is currently
        # scrolled/visible in the widget.
        log_content = ""
        try:
            if os.path.exists(SESSION_LOG_FILE):
                with open(SESSION_LOG_FILE, "r", encoding="utf-8") as f:
                    log_content = f.read().strip()
        except Exception as e:
            logging.error(f"Failed to read {SESSION_LOG_FILE} for clipboard copy: {e}")
        error_log_content = ""
        try:
            if os.path.exists(LOG_FILE):
                with open(LOG_FILE, "r", encoding="utf-8") as f:
                    error_log_content = f.read().strip()
        except Exception as e:
            logging.error(f"Failed to read {LOG_FILE} for clipboard copy: {e}")

        parts = [f"=== יומן תהליך ===\n{log_content}"]
        if error_log_content:
            parts.append(f"=== error_log.txt ===\n{error_log_content}")

        self.clipboard_clear()
        self.clipboard_append("\n\n".join(parts))
        self._log("📋 היומן הועתק ללוח")

    def _update_setting(self, key, value):
        self.settings[key] = value
        Settings.save(self.settings)

    def _current_engine_tag(self):
        """[מקומי] - prefixes per-chunk translation log lines. Always local Ollama now (all
        cloud/API translation paths were removed, 2026-07-24) - kept as a method rather than a
        literal at each call site since _translate_batch also branches on it for batch sizing."""
        return "[מקומי]"

    def _engine_status_text_and_color(self):
        return "🔒 מנוע תרגום פעיל: מקומי (Ollama)", Theme.TEXT_MUTED

    def _refresh_engine_status_label(self):
        """Touches self.lbl_engine_status directly - safe to call from the Tk main thread only.
        From the batch worker thread, always go through self._ui(self._refresh_engine_status_label)
        instead, same as every other widget mutation reachable from that thread."""
        if not hasattr(self, "lbl_engine_status"):
            return
        text, color = self._engine_status_text_and_color()
        self.lbl_engine_status.configure(text=text, text_color=color)

    def _on_whisper_mode_change(self):
        self.whisper_size_menu.configure(state="normal" if self.whisper_mode_var.get() == "manual" else "disabled")

    def _select_videos(self):
        if self.is_processing:
            return
        paths = filedialog.askopenfilenames(
            filetypes=[("קבצי וידאו", "*.mp4 *.mkv *.avi *.mov *.flv")]
        )
        if not paths:
            return
        existing = {item["path"] for item in self.video_queue}
        added = 0
        for path in paths:
            if path in existing:
                continue
            self._add_to_queue(path)
            existing.add(path)
            added += 1
        if added:
            self._log(f"נוספו {added} קבצים לתור")
        self._refresh_queue_summary()

    def _setup_drag_and_drop(self):
        if not DND_AVAILABLE:
            self._log("ℹ️ גרירה ושחרור אינה זמינה בהתקנה זו - השתמש בכפתור 'הוסף קבצים'")
            return
        for target in (self, self.file_card, self.queue_frame):
            try:
                target.drop_target_register(DND_FILES)
                target.dnd_bind('<<Drop>>', self._on_files_dropped)
            except Exception as e:
                logging.error(f"Failed to register drag-and-drop target: {e}")

    def _on_files_dropped(self, event):
        if self.is_processing:
            return
        try:
            dropped = self.tk.splitlist(event.data)
        except Exception as e:
            logging.error(f"Failed to parse dropped files: {e}")
            return

        existing = {item["path"] for item in self.video_queue}
        added = 0
        for path in dropped:
            if os.path.isdir(path):
                for root, _dirs, files in os.walk(path):
                    for fname in files:
                        fpath = os.path.join(root, fname)
                        if os.path.splitext(fname)[1].lower() in VIDEO_EXTENSIONS and fpath not in existing:
                            self._add_to_queue(fpath)
                            existing.add(fpath)
                            added += 1
            elif os.path.splitext(path)[1].lower() in VIDEO_EXTENSIONS and path not in existing:
                self._add_to_queue(path)
                existing.add(path)
                added += 1

        if added:
            self._log(f"🖱️ נגררו ונוספו {added} קבצים לתור")
        self._refresh_queue_summary()

    QUEUE_STATUS_STYLES = {
        "waiting":    ("⏳ ממתין",    Theme.TEXT_MUTED,  Theme.NEUTRAL),
        "processing": ("⚙️ מעבד...",  Theme.ACCENT_BLUE, "#0F2733"),
        "done":       ("✅ הושלם",    Theme.SUCCESS,     "#0F2A1A"),
        "failed":     ("❌ נכשל",     Theme.DANGER,      "#2E1418"),
        "cancelled":  ("⛔ בוטל",     Theme.TEXT_MUTED,  Theme.NEUTRAL),
    }

    def _add_to_queue(self, path):
        row = ctk.CTkFrame(self.queue_frame, fg_color=Theme.CARD_ALT, corner_radius=10)
        row.pack(pady=4, padx=5, fill="x")

        item = {"path": path, "status": "waiting", "row": row}

        lbl_index = ctk.CTkLabel(
            row,
            text=str(len(self.video_queue) + 1),
            font=ctk.CTkFont(size=12, weight="bold"),
            text_color=Theme.TEXT_PRIMARY,
            fg_color=Theme.NEUTRAL,
            corner_radius=14,
            width=26,
            height=26
        )
        lbl_index.pack(side="right", padx=(10, 8), pady=8)

        ctk.CTkLabel(
            row,
            text=f"🎬 {os.path.basename(path)}",
            font=ctk.CTkFont(size=13),
            text_color=Theme.TEXT_PRIMARY,
            anchor="e",
            justify="right"
        ).pack(side="right", padx=(4, 6), pady=8, fill="x", expand=True)

        lbl_status = ctk.CTkLabel(
            row,
            text="⏳ ממתין",
            font=ctk.CTkFont(size=12, weight="bold"),
            text_color=Theme.TEXT_MUTED,
            fg_color=Theme.NEUTRAL,
            corner_radius=12,
            width=100,
            height=26
        )
        lbl_status.pack(side="left", padx=(10, 6), pady=8)

        btn_remove = ctk.CTkButton(
            row,
            text="✕",
            width=28,
            height=28,
            corner_radius=8,
            fg_color=Theme.NEUTRAL,
            hover_color=Theme.DANGER,
            command=lambda: self._remove_from_queue(item)
        )
        btn_remove.pack(side="left", padx=(0, 10), pady=8)

        item["lbl_index"] = lbl_index
        item["lbl_status"] = lbl_status
        item["btn_remove"] = btn_remove
        self.video_queue.append(item)

    def _remove_from_queue(self, item):
        if self.is_processing:
            return
        if item in self.video_queue:
            self.video_queue.remove(item)
        item["row"].destroy()
        self._renumber_queue_rows()
        self._refresh_queue_summary()

    def _clear_queue(self):
        if self.is_processing:
            return
        for item in self.video_queue:
            item["row"].destroy()
        self.video_queue.clear()
        self._refresh_queue_summary()
        self._log("התור נוקה")

    def _renumber_queue_rows(self):
        for idx, item in enumerate(self.video_queue, start=1):
            item["lbl_index"].configure(text=str(idx))

    def _refresh_queue_summary(self):
        count = len(self.video_queue)
        if count == 0:
            self.lbl_file.configure(text="התור ריק - לא נבחרו קבצים", text_color=Theme.TEXT_MUTED)
            self.file_card.configure(border_color=Theme.BORDER)
        else:
            self.lbl_file.configure(text=f"📋 {count} קבצים בתור", text_color=Theme.ACCENT_BLUE)
            self.file_card.configure(border_color=Theme.BORDER_ACCENT)

    def _set_queue_item_status(self, item, state):
        item["status"] = state
        self._ui(self._set_queue_item_status_ui, item, state)

    def _set_queue_item_status_ui(self, item, state):
        text, text_color, bg_color = self.QUEUE_STATUS_STYLES[state]
        lbl_status = item.get("lbl_status")
        if lbl_status is not None:
            lbl_status.configure(text=text, text_color=text_color, fg_color=bg_color)

    def _set_status_pill(self, text, color):
        self.status_pill.configure(text=f"●  {text}", text_color=color)

    def _set_engine_pill(self, device):
        if device == "cuda":
            self._ui(self.engine_pill.configure, text="⚡ GPU (CUDA)", text_color=Theme.SUCCESS)
        else:
            self._ui(self.engine_pill.configure, text="🖥️ CPU", text_color=Theme.WARNING)

    def _update_hw_status_loop(self):
        """Keeps the Settings tab's device card showing live RAM/VRAM usage, independent of
        whether a translation is actually running - _set_engine_pill above only updates once
        Whisper starts loading, so this is the only always-on view of current memory pressure,
        which matters most on exactly the weaker/non-NVIDIA machines this card is for.

        The actual query runs on a throwaway background thread (_update_hw_status_worker), not
        here - this method itself is scheduled via self.after, i.e. it runs ON THE TK MAIN
        THREAD every 5 seconds for the app's entire lifetime, including throughout a batch run.
        It used to call _query_nvidia_smi() (a subprocess spawn + wait, timeout=5) directly here;
        nvidia-smi is fast when the machine is idle, but under the exact load this app itself
        creates (FFmpeg NVENC encoding and Whisper CUDA inference both hammering the GPU/driver
        at once) a subprocess spawn can stall noticeably - and every stall blocked Tkinter's
        event loop outright, which is a real, periodic (every 5s, for as long as the app runs)
        cause of "the GUI looks completely frozen while working," independent of anything the
        batch worker thread was doing correctly or not."""
        threading.Thread(target=self._update_hw_status_worker, daemon=True).start()
        self.after(5000, self._update_hw_status_loop)

    def _update_hw_status_worker(self):
        try:
            vm = psutil.virtual_memory()
            mem_parts = [f"RAM: {vm.used / (1024**3):.1f}/{vm.total / (1024**3):.1f}GB"]
            if self.hw_profile["cuda_available"]:
                _, vram_total, vram_free = _query_nvidia_smi()
                if vram_total is not None and vram_free is not None:
                    mem_parts.append(f"VRAM: {vram_total - vram_free:.1f}/{vram_total:.1f}GB")
            text = "  |  ".join(mem_parts)
        except Exception:
            return
        self._ui(self.lbl_mem_status.configure, text=text)

    def _select_output_folder(self):
        path = filedialog.askdirectory()
        if path:
            self.settings["output_folder"] = path
            self.entry_out.delete(0, "end")
            self.entry_out.insert(0, path)
            Settings.save(self.settings)

    def _resolve_out_dir(self, video_path):
        """Every export lands inside a dedicated 'Translated_Anime' subfolder (next to the
        source video, or inside the configured custom output folder) so a translated file can
        never collide with - let alone overwrite - the original source video's path."""
        if self.settings["output_mode"] == "next_to_video":
            base_out = os.path.dirname(video_path)
        else:
            base_out = os.path.normpath(self.settings["output_folder"]) if self.settings["output_folder"] else os.path.dirname(video_path)
        return os.path.join(base_out, "Translated_Anime")

    def _run_preflight_checks(self, vision_model, whisper_mode, whisper_size):
        """Verify disk space, write permission, file locks, hardware requirements, and
        the FFmpeg dependency before committing to a (potentially hours-long) batch run.

        Runs on a background thread (see _run_preflight_and_start) - vision_model/whisper_mode/
        whisper_size are passed in rather than read here via self.xxx_var.get(), since Tk
        Variables aren't safe to touch off the main thread. self.settings/self.hw_profile/
        self.video_queue are plain dicts/lists, not Tk state, so reading them here is fine."""
        problems = []

        if not os.path.exists(FFMPEG_PATH):
            problems.append(f"FFmpeg לא נמצא בנתיב הצפוי: {FFMPEG_PATH}")

        ollama_reachable = check_ollama_reachable()
        if not ollama_reachable:
            problems.append(
                f"לא ניתן להתחבר ל-Ollama בכתובת {OLLAMA_URL}. ודא ש-Ollama פועל "
                f"('ollama serve') לפני תחילת התרגום - אחרת התור יתקדם דקות ארוכות "
                f"עם ניסיונות חוזרים לפני שייכשל."
            )
        elif self.settings.get("enable_vision_context", True):
            if not check_ollama_model_installed(vision_model):
                problems.append(
                    f"מודל הניתוח החזותי '{vision_model}' אינו מותקן ב-Ollama. "
                    f"הרץ 'ollama pull {vision_model}' לפני תחילת התרגום, או כבה את הניתוח "
                    f"החזותי בהגדרות."
                )

        if whisper_mode == "manual":
            picked = whisper_size
            if not HardwareProfile.meets_requirements(self.hw_profile, picked):
                problems.append(
                    f"החומרה שלך אינה עומדת בדרישות המינימליות למודל '{picked}'. "
                    f"אנא בחר מודל קל יותר כדי לשמור על יציבות המערכת, או עבור לכוונון אוטומטי חכם. "
                    f"(Your hardware does not meet the requirements for this mode. "
                    f"Please select a lighter model to protect your system stability.)"
                )

        for item in self.video_queue:
            path = os.path.normpath(item["path"])
            name = os.path.basename(path)
            if not os.path.exists(path):
                problems.append(f"קובץ לא נמצא: {name}")
                continue
            if not check_file_lock(path):
                problems.append(f"הקובץ נעול/בשימוש על ידי תוכנה אחרת: {name}")

            out_dir = self._resolve_out_dir(path)

            if not check_write_permission(out_dir):
                problems.append(f"אין הרשאת כתיבה לתיקיית הפלט של {name}: {out_dir}")
            if not check_disk_space(path, target_dir=out_dir):
                problems.append(f"אין מספיק מקום בדיסק עבור: {name}")
        return problems

    def _start_translation(self):
        if self.is_processing:
            return
        if not self.video_queue:
            messagebox.showerror("שגיאה", "התור ריק! הוסף לפחות קובץ וידאו אחד.")
            return
        self._run_preflight_and_start()

    def _run_preflight_and_start(self):
        # _run_preflight_checks includes real network I/O (check_ollama_reachable has a 4s
        # timeout, check_ollama_model_installed is another Ollama HTTP call) plus per-file disk
        # checks - running that synchronously on THIS (the button click's, i.e. Tk main) thread
        # froze the whole window for several seconds right when "🚀 התחל תרגום" was clicked
        # (Windows shows this as "Not Responding" - confirmed via user report, 2026-07-25). Same
        # problem class _run_batch's own comment already documents for detect_stale_processes,
        # just never applied here. Tk StringVar/BooleanVar .get() calls are not safe to make off
        # the main thread, so the few UI values the checks need are read HERE, synchronously
        # (cheap - no I/O), and handed to the background thread as plain values instead.
        vision_model = self.vision_model_var.get()
        whisper_mode = self.whisper_mode_var.get()
        whisper_size = self.whisper_size_var.get()
        self.btn_start.configure(state="disabled", text="⏳ בודק מוכנות...")

        def _worker():
            problems = self._run_preflight_checks(vision_model, whisper_mode, whisper_size)
            self.after(0, lambda: self._on_preflight_done(problems))

        threading.Thread(target=_worker, daemon=True).start()

    def _on_preflight_done(self, problems):
        if problems:
            self.btn_start.configure(state="normal", text="🚀 התחל תרגום")
            preview = "\n".join(f"• {p}" for p in problems[:8])
            more = f"\n... ועוד {len(problems) - 8} בעיות" if len(problems) > 8 else ""
            messagebox.showerror(
                "נמצאו בעיות לפני התחלת התהליך",
                f"לא ניתן להתחיל את התור עד לתיקון הבעיות הבאות:\n\n{preview}{more}"
            )
            return
        self._begin_batch_processing()

    def _begin_batch_processing(self):
        self.is_processing = True
        self.cancel_requested = False
        self.batch_total_files = len(self.video_queue)
        self.batch_completed_files = 0
        self.completed_paths = []
        self.process_start_time = time.time()
        self._eta_ema_seconds_per_file = None
        self._current_file_start_time = None

        self.btn_start.configure(state="disabled", text="⏳ בתהליך...")
        self.btn_add_files.configure(state="disabled")
        self.btn_clear_queue.configure(state="disabled")
        self.btn_cancel.configure(state="normal")
        self._set_status_pill("מעבד תור", Theme.ACCENT_BLUE)
        for item in self.video_queue:
            self._set_queue_item_status(item, "waiting")
            item["btn_remove"].configure(state="disabled")
        self._set_progress(0.0, f"מתחיל עיבוד תור של {self.batch_total_files} קבצים...")
        self.file_progress_bar.set(0.0)
        self._set_stage_ui(None)
        self.lbl_batch_counter.configure(text=f"📦 0 מתוך {self.batch_total_files}")
        self._write_batch_state()
        SleepGuard.prevent_sleep()

        threading.Thread(target=self._run_batch, daemon=True).start()

    def _run_batch(self):
        # Detect (not auto-kill, see detect_stale_processes) any zombie ffmpeg.exe/previous app
        # instance right before this run starts, not just at app launch - a run started long
        # after launch (or after a previous run crashed mid-batch) is exactly when a leftover
        # process is most likely to still be holding the GPU/VRAM this run needs. Runs here, on
        # this background thread, not in _begin_batch_processing on the main thread -
        # psutil.process_iter() over every process on the machine can take real, visible
        # seconds; doing that synchronously on the GUI thread froze the whole window (Windows
        # shows a frozen Tk app as "Not Responding") right when the user clicks "start", which
        # reads exactly like a crash even though nothing actually failed.
        try:
            stale = detect_stale_processes()
            if stale:
                self._log(
                    f"⚠️ זוהו {len(stale)} תהליכים ישנים שעשויים להחזיק ב-GPU/VRAM: {stale}. "
                    "אם התרגום נתקע או נכשל, סגור אותם ידנית ב-Task Manager ונסה שוב."
                )

            self._ui(self._refresh_engine_status_label)
            total = len(self.video_queue)
            for idx, item in enumerate(self.video_queue):
                if self.cancel_requested:
                    self._set_queue_item_status(item, "cancelled")
                    continue
                self._set_queue_item_status(item, "processing")
                self._current_file_start_time = time.time()
                try:
                    self._process_single_file(item, idx, total)
                    self._set_queue_item_status(item, "done")
                    self.batch_completed_files += 1
                    self.completed_paths.append(item["path"])
                    self._write_batch_state()

                    # Feed the ETA's moving average from this ACTUAL completed item's duration -
                    # only successful completions count, since a file that failed/was cancelled
                    # partway through isn't a representative sample of real per-file processing time.
                    file_duration = time.time() - self._current_file_start_time
                    if self._eta_ema_seconds_per_file is None:
                        self._eta_ema_seconds_per_file = file_duration
                    else:
                        self._eta_ema_seconds_per_file = (
                            ETA_EMA_ALPHA * file_duration
                            + (1 - ETA_EMA_ALPHA) * self._eta_ema_seconds_per_file
                        )
                except BatchCancelled:
                    self._set_queue_item_status(item, "cancelled")
                except Exception as e:
                    logging.exception(f"Batch item failed ({item['path']})")
                    self._log(f"❌ נכשל: {os.path.basename(item['path'])} - {e}")
                    self._set_queue_item_status(item, "failed")
        except Exception as e:
            # Anything unexpected here - outside the per-file try/except above, which already
            # handles a single file failing without aborting the whole run - used to leave
            # is_processing stuck True forever: the thread just died silently (Python only
            # prints an uncaught-thread-exception traceback, which most users never see), the
            # Start button stayed disabled, and the run looked exactly like a frozen crash with
            # zero feedback. Log it loudly and fall through to the finally block below so the UI
            # always recovers instead.
            logging.exception("Unexpected error in _run_batch, outside per-file handling")
            self._log(f"❌ שגיאה לא צפויה עצרה את התהליך: {e}")
        finally:
            # _on_batch_finished builds a CTkToplevel (CompletionDialog) and touches many
            # widgets - it must run on the Tk main thread, not here on the background batch
            # thread. In `finally` so it always runs, even if the try block above raised -
            # otherwise the button state re-enable, is_processing reset, and completion dialog
            # never happen and the app looks permanently stuck.
            self.after(0, self._on_batch_finished)

    def _try_extract_embedded_subtitles(self, video_path, temp_srt, file_label):
        """Fast path: if the container already carries a text-based subtitle track, pull it
        out directly (seconds, no GPU) instead of transcribing the audio with Whisper
        (minutes). Returns True if temp_srt now holds a usable extraction."""
        streams = probe_subtitle_streams(video_path)
        chosen = pick_extractable_subtitle_stream(streams)
        if not chosen:
            return False

        self._log(
            f"{file_label}: 📝 נמצאה כתובית מוטבעת (זרם {chosen['index']}, {chosen['codec']}) - "
            "מחלץ ישירות, ללא Whisper..."
        )
        if os.path.exists(temp_srt):
            os.remove(temp_srt)
        try:
            self._run_ffmpeg([FFMPEG_PATH, "-i", video_path, "-map", f"0:{chosen['index']}", "-y", temp_srt])
        except BatchCancelled:
            raise
        except Exception as e:
            self._log(f"{file_label}: ⚠️ חילוץ הכתובית המוטבעת נכשל, עובר לתמלול Whisper: {e}")
            return False

        if not verify_output_file(temp_srt) or not parse_srt_file(temp_srt):
            self._log(f"{file_label}: ⚠️ הכתובית שחולצה ריקה או לא תקינה, עובר לתמלול Whisper")
            return False

        self._log(f"{file_label}: ✅ הכתובית חולצה בהצלחה תוך שניות!")
        return True

    def _process_single_file(self, item, file_index, total_files):
        # normpath fixes mixed '/'+'\' separators (e.g. from drag-and-drop or forward-slash
        # paths) before any FFmpeg command or os.path.join touches this path - a mixed-slash
        # path fed into FFmpeg's filtergraph syntax is a common source of cryptic exit codes.
        video_path = os.path.normpath(item["path"])
        temp_audio = os.path.join(tempfile.gettempdir(), f"atp_temp_audio_{file_index}.mp3")
        temp_srt = os.path.join(tempfile.gettempdir(), f"atp_temp_subs_{file_index}.srt")
        temp_ass = os.path.join(tempfile.gettempdir(), f"atp_temp_subs_{file_index}.ass")
        temp_clip = os.path.join(tempfile.gettempdir(), f"atp_quicktest_clip_{file_index}.mkv")

        try:
            if not check_disk_space(video_path):
                raise RuntimeError("אין מספיק מקום בדיסק! דרוש בערך 1.5x גודל הקובץ.")

            # Output Path Setup
            out_dir = self._resolve_out_dir(video_path)
            os.makedirs(out_dir, exist_ok=True)
            base_name = sanitize_filename_component(os.path.splitext(os.path.basename(video_path))[0])
            file_label = f"[{file_index + 1}/{total_files}] {os.path.basename(video_path)}"

            genre = detect_genre_from_filename(video_path)
            self._log(f"{file_label}: 🎭 זוהה ז'אנר - {GENRE_DISPLAY_HE.get(genre, GENRE_DISPLAY_HE['default'])}")

            # Quick Test Run: clip to the first QUICK_TEST_CLIP_SECONDS before anything else,
            # so every later step (subtitle extraction, Whisper, translation, export) runs
            # against a short stream-copied clip instead of the full file. Genre/file_label
            # above are already based on the ORIGINAL filename, which is what we want.
            if self.quick_test_var.get():
                base_name = f"{base_name}_TEST"
                self._log(
                    f"{file_label}: 🧪 מצב בדיקה מהירה - חותך את {QUICK_TEST_CLIP_SECONDS // 60} "
                    "הדקות הראשונות בלבד..."
                )
                if os.path.exists(temp_clip):
                    os.remove(temp_clip)
                self._run_ffmpeg(
                    [FFMPEG_PATH, "-i", video_path, "-t", str(QUICK_TEST_CLIP_SECONDS), "-c", "copy", "-y", temp_clip]
                )
                if verify_output_file(temp_clip):
                    video_path = temp_clip
                    self._log(f"{file_label}: ✅ קטע הבדיקה מוכן - ממשיך רק איתו")
                else:
                    self._log(f"{file_label}: ⚠️ יצירת קטע הבדיקה נכשלה - ממשיך עם הקובץ המלא")

            # Resume support: if a crash/disconnect interrupted a PREVIOUS run of this exact
            # source file after transcription but before the export finished, the (often
            # slow - minutes, not seconds) extraction/Whisper step never needs to be repeated -
            # jump straight to translation using the transcript saved back then.
            checkpoint = load_transcript_checkpoint(item["path"])
            character_registry = CharacterRegistry()
            if checkpoint is not None:
                subtitle_lines, saved_genders = checkpoint
                character_registry = CharacterRegistry(saved_genders)
                self._log(
                    f"{file_label}: 🔄 נמצאה נקודת שמירה מהרצה קודמת שנקטעה - מדלג על "
                    f"חילוץ/תמלול, ממשיך ישירות לתרגום ({len(subtitle_lines)} שורות)"
                )
            else:
                # Step 0: Try the embedded-subtitle fast path first - seconds, no GPU - before
                # ever paying for a full Whisper transcription.
                if self.cancel_requested:
                    raise BatchCancelled("התהליך בוטל על ידי המשתמש")
                self._set_stage("extract")
                self._update_file_progress(file_index, total_files, 0.05, f"{file_label} - בודק כתוביות מוטבעות...")
                used_embedded_subs = self._try_extract_embedded_subtitles(video_path, temp_srt, file_label)

                if used_embedded_subs:
                    subtitle_lines = parse_srt_file(temp_srt)
                else:
                    # Step 1: Extract Audio
                    if self.cancel_requested:
                        raise BatchCancelled("התהליך בוטל על ידי המשתמש")
                    self._update_file_progress(file_index, total_files, 0.1, f"{file_label} - חילוץ אודיו...")
                    self._log(f"{file_label}: חילוץ אודיו...")
                    self._wait_for_thermal_safety(file_label)

                    if os.path.exists(temp_audio): os.remove(temp_audio)
                    # "-map 0:a:0" pins to the first audio track only - anime rips often carry multiple
                    # audio streams (dub/commentary), and mapping all of them into a single-stream mp3 fails
                    self._run_ffmpeg([FFMPEG_PATH, "-i", video_path, "-q:a", "0", "-map", "0:a:0", "-y", temp_audio])
                    self._log(f"{file_label}: אודיו חולץ בהצלחה!")

                    # Step 2: Load Whisper
                    if self.cancel_requested:
                        raise BatchCancelled("התהליך בוטל על ידי המשתמש")
                    self._update_file_progress(file_index, total_files, 0.2, f"{file_label} - טוען מודל Whisper...")
                    self._log(f"{file_label}: טוען מודל Whisper...")

                    # Cross-hardware: device/compute_type come from the detected profile, not a
                    # hardcoded constant - CUDA+float16 when a GPU is present, CPU+int8 otherwise.
                    device, compute_type = HardwareProfile.whisper_backend(self.hw_profile)
                    self._set_engine_pill(device)

                    # Re-query live free VRAM right before loading the model (not just the value
                    # cached at app startup) - usage can shift mid-batch, e.g. the user launches a
                    # game between file #1 and file #5, so this keeps auto-tune honest and avoids
                    # either a CUDA OOM crash on this app or starving whatever else is using the GPU.
                    HardwareProfile.refresh_free_vram(self.hw_profile)

                    if self.whisper_mode_var.get() == "manual":
                        whisper_size = self.whisper_size_var.get()
                        if not HardwareProfile.meets_requirements(self.hw_profile, whisper_size):
                            fallback = HardwareProfile.select_whisper_model(self.hw_profile)
                            self._log(
                                f"⚠️ {file_label}: VRAM פנוי כרגע אינו מספיק למודל '{whisper_size}' שנבחר ידנית "
                                f"(כנראה בשימוש על ידי תוכנה אחרת) - יורד זמנית למודל '{fallback}'"
                            )
                            whisper_size = fallback
                        else:
                            self._log(f"{file_label}: משתמש במודל Whisper '{whisper_size}' (נבחר ידנית)")
                    else:
                        whisper_size = HardwareProfile.select_whisper_model(self.hw_profile)
                        self._log(f"{file_label}: כוונון אוטומטי חכם בחר במודל Whisper '{whisper_size}'")

                    # Laptop protection: on battery power, force a light model regardless of the
                    # auto-tune/manual choice above, to protect battery life and avoid overheating.
                    # Re-checked per file so plugging in mid-batch relaxes the cap on the next file.
                    if ThermalMonitor.is_battery_powered() and \
                            WHISPER_MODEL_ORDER.index(whisper_size) > WHISPER_MODEL_ORDER.index(LAPTOP_BATTERY_MAX_MODEL):
                        self._log(
                            f"🔋 {file_label}: המחשב פועל על סוללה - מגביל למודל קל "
                            f"'{LAPTOP_BATTERY_MAX_MODEL}' (במקום '{whisper_size}') כדי למנוע התחממות יתר ולחסוך בסוללה"
                        )
                        whisper_size = LAPTOP_BATTERY_MAX_MODEL

                    logging.debug(f"{file_label}: loading Whisper model '{whisper_size}' (device={device}, compute_type={compute_type})")
                    _model_load_start = time.time()
                    try:
                        model = WhisperModel(whisper_size, device=device, compute_type=compute_type)
                        logging.debug(f"{file_label}: Whisper model loaded in {time.time() - _model_load_start:.1f}s")
                        self._log(f"Whisper נטען בהצלחה ({'GPU - CUDA, float16' if device == 'cuda' else 'CPU, int8'})!")
                    except Exception as e:
                        if device == "cuda":
                            # CUDA can fail to initialize even when HardwareProfile detected it as
                            # available (driver hiccup, another app grabbing the device, VRAM
                            # fragmentation) - fall back to CPU for this one file instead of failing
                            # the whole batch outright. This is the "never crash, degrade gracefully"
                            # path for cross-hardware compatibility.
                            logging.exception(f"CUDA initialization failed for Whisper on file {video_path}, falling back to CPU")
                            self._log(f"⚠️ {file_label}: אתחול GPU נכשל, עובר זמנית ל-CPU (יהיה איטי משמעותית): {e}")
                            try:
                                device, compute_type = "cpu", "int8"
                                self._set_engine_pill(device)
                                logging.debug(f"{file_label}: retrying Whisper model load on CPU")
                                model = WhisperModel(whisper_size, device=device, compute_type=compute_type)
                                self._log("Whisper נטען בהצלחה (CPU, int8)!")
                            except Exception as e2:
                                logging.exception(f"CPU fallback also failed for Whisper on file {video_path}")
                                raise RuntimeError(f"טעינת מודל Whisper נכשלה גם ב-GPU וגם ב-CPU: {e2}") from e2
                        else:
                            logging.exception(f"CPU initialization failed for Whisper on file {video_path}")
                            raise RuntimeError(f"אתחול מודל Whisper נכשל: {e}") from e

                    # Step 3: Transcribe
                    if self.cancel_requested:
                        raise BatchCancelled("התהליך בוטל על ידי המשתמש")
                    self._update_file_progress(file_index, total_files, 0.3, f"{file_label} - ממיר קול לטקסט...")
                    self._log(f"{file_label}: מתמלל ומתרגם לעברית...")

                    logging.debug(f"{file_label}: starting Whisper transcribe on {temp_audio}")
                    _transcribe_start = time.time()
                    segments, info = model.transcribe(temp_audio, beam_size=5, task="translate")
                    # faster-whisper's transcribe() returns a lazy generator - segments only start
                    # actually running through the model once iterated, so this loop (not the call
                    # above) is where the real, potentially long, work happens. Iterated manually
                    # instead of list(segments) so cancellation is checked after every segment
                    # (a few seconds of audio each) instead of only after the WHOLE file finishes -
                    # a several-minute transcription used to make emergency-stop wait out the
                    # entire remaining runtime of this step. Also drives real progress-bar movement
                    # during transcription (previously pinned at a static 20%->30% jump with
                    # nothing in between, how ever long the file took), which is exactly what a
                    # long transcribe on a slow/CPU machine read as "the app froze".
                    segments_list = []
                    audio_duration = getattr(info, "duration", 0) or 0
                    _last_transcribe_progress = time.time()
                    for seg in segments:
                        if self.cancel_requested:
                            raise BatchCancelled("התהליך בוטל על ידי המשתמש")
                        segments_list.append(seg)
                        now = time.time()
                        if audio_duration > 0 and now - _last_transcribe_progress >= 1.0:
                            _last_transcribe_progress = now
                            transcribe_fraction = 0.2 + 0.1 * min(seg.end / audio_duration, 1.0)
                            self._update_file_progress(
                                file_index, total_files, transcribe_fraction,
                                f"{file_label} - ממיר קול לטקסט... ({seg.end:.0f}/{audio_duration:.0f} שניות)"
                            )
                    logging.debug(f"{file_label}: transcribe finished in {time.time() - _transcribe_start:.1f}s, {len(segments_list)} segments")
                    self._log(f"שפה מזוהה: {info.language}, נמצאו {len(segments_list)} מקטעים!")
                    subtitle_lines = [
                        {"start": self._format_time(seg.start), "end": self._format_time(seg.end), "text": seg.text.strip()}
                        for seg in segments_list
                    ]

                    # Free the Whisper model now - translation happens over HTTP against Ollama and
                    # doesn't need it, so releasing VRAM/RAM here keeps low-spec machines stable across a batch
                    del model
                    HardwareProfile.release_gpu_memory()
                    logging.debug(f"{file_label}: Whisper model released, GPU memory freed")

                # Persist the transcript now, BEFORE translation starts - if the app crashes or
                # the console/remote session dies partway through translation, the next run's
                # checkpoint check above will pick this file up and skip straight back here.
                save_transcript_checkpoint(item["path"], subtitle_lines, character_registry.to_dict())

            # Step3.4: On-screen sign OCR pass (Stage B, off by default) - staged and GPU-
            # sequential like every other model pass in this pipeline: EasyOCR loads, scans the
            # whole file, and is freed before the vision/translation Ollama calls below ever
            # start, so it never competes with them for VRAM. Independent of subtitle_lines/
            # dialogue timing entirely - see _run_sign_ocr_pass.
            self._set_stage("ocr_signs")
            self._update_file_progress(file_index, total_files, 0.3, f"{file_label} - סורק שלטים על המסך...")
            detected_signs = self._run_sign_ocr_pass(video_path, file_label)

            # Step3.5: Vision-context pass - staged BEFORE translation starts, entirely separate
            # from the Ollama calls below, so the vision model (if any) loads once, runs its
            # whole batch of checkpoints, and gets swapped out by Ollama for the translation
            # model exactly once - see _run_vision_pass.
            self._set_stage("vision")
            self._update_file_progress(file_index, total_files, 0.35, f"{file_label} - ניתוח חזותי...")
            vision_hints = self._run_vision_pass(video_path, subtitle_lines, file_label)

            # Step4: Translate to Hebrew - batched (see OLLAMA_BATCH_SIZE) so a long file sends
            # a handful of multi-line requests instead of one request per subtitle line, and
            # never overwhelms Ollama with a huge burst of concurrent/rapid-fire calls.
            total_lines = len(subtitle_lines)
            self._set_stage("translate")
            self._update_file_progress(file_index, total_files, 0.4, f"{file_label} - מתרגם לעברית...")
            self._log(f"{self._current_engine_tag()} {file_label}: מתרגם {total_lines} שורות לעברית (באצווה, עד {OLLAMA_BATCH_SIZE} שורות לבקשה)...")

            # Detected signs are translated here, right alongside the main dialogue translation
            # call below (both against the same already-loaded text model, so Ollama never has
            # to swap models for this) - see _translate_sign_texts.
            if detected_signs:
                detected_signs = self._translate_sign_texts(detected_signs, file_label)

            # Only the clean natural-language core of each line ever reaches Ollama - decorative
            # HTML/ASS tags from the source track are stripped outright (see strip_all_tags),
            # never reattached, since the app enforces its own uniform Netflix-style look anyway.
            # Known family address terms (Big Brother/Onii-chan/etc.) are pre-substituted with
            # their correct Hebrew form here too, before any translation call ever sees them -
            # see mark_known_address_terms.
            cores = [mark_known_address_terms(strip_all_tags(line["text"])) for line in subtitle_lines]

            # Reset per-file, not carried over from a previous file in the queue (see the
            # attribute comment in __init__) - the translation phase for THIS file starts now.
            self._line_rate_phase_start_time = time.time()
            self._line_rate_last_calc_time = self._line_rate_phase_start_time
            self._line_rate_lines_per_min = None

            def _on_translate_progress(done, total):
                if self.cancel_requested:
                    raise BatchCancelled("התהליך בוטל על ידי המשתמש")
                local_fraction = 0.4 + (done / max(total, 1)) * 0.3
                status_text = f"{file_label} - מתרגם לעברית... ({done}/{total})"

                # Recompute the displayed rate at most every 5s (also always on the final call,
                # done>=total, so the last status line isn't stale) - on_progress already only
                # fires once per OLLAMA_BATCH_SIZE chunk in practice (every ~10-30s per the
                # validation runs today), so this is a defensive ceiling, not the primary
                # throttle; there is no actual GPU cost to a Tkinter label update either way -
                # this is a native widget redraw on the UI thread, not a GPU-rendered frame, so
                # a frame-rate-style cap wouldn't be measuring a real cost here.
                now = time.time()
                if done > 0 and (now - self._line_rate_last_calc_time >= 5.0 or done >= total):
                    elapsed = now - self._line_rate_phase_start_time
                    if elapsed > 0:
                        self._line_rate_lines_per_min = done / elapsed * 60.0
                    self._line_rate_last_calc_time = now

                status_text += format_rate_eta_suffix(self._line_rate_lines_per_min, done, total)

                self._update_file_progress(file_index, total_files, local_fraction, status_text)
                # Only pause point: real GPU/CPU temperature over threshold (_wait_for_thermal_
                # safety/ThermalMonitor). Deliberately no separate CPU-load-based check here or
                # anywhere else in the app - see _wait_for_thermal_safety's docstring.
                self._wait_for_thermal_safety(file_label)

            translated_cores = self._translate_batch(
                cores, genre, on_progress=_on_translate_progress, registry=character_registry,
                vision_hints=vision_hints
            )

            if self.manual_review_var.get():
                all_rows = [
                    {
                        "index": idx, "start": line["start"], "end": line["end"],
                        "source": cores[idx], "hebrew": translated.strip(),
                        "flagged": flag_suspicious_translation(translated.strip()),
                        "alt1": None, "alt2": None
                    }
                    for idx, (line, translated) in enumerate(zip(subtitle_lines, translated_cores))
                ]
                flagged_rows = [row for row in all_rows if row["flagged"]]
                if flagged_rows:
                    self._log(f"🔍 {file_label}: {len(flagged_rows)} שורות סומנו לבקרת איכות ידנית - מבקש הצעות AI...")
                    for row in flagged_rows:
                        if self.cancel_requested:
                            raise BatchCancelled("התהליך בוטל על ידי המשתמש")
                        try:
                            alt1, alt2 = self._generate_review_alternatives(row["source"], row["hebrew"], genre)
                        except RuntimeError as e:
                            # _generate_review_alternatives is documented best-effort (a missing
                            # suggestion just means that row shows no AI-suggested buttons - the
                            # user can still type a correction by hand) - but _ollama_call's
                            # circuit breaker raises RuntimeError after 3 consecutive failures,
                            # which used to propagate straight out of this loop and fail the
                            # WHOLE file, discarding an already-fully-translated result over an
                            # optional nicety. Confirmed in practice (2026-07-18): a full
                            # translation (636 lines) completed fine, then Ollama's ongoing
                            # instability tripped the breaker partway through 97 flagged-row
                            # suggestion calls and the entire file came back "failed", 0/1
                            # completed. Stop asking for suggestions and fall through to manual
                            # review with whatever alt1/alt2 were already gathered instead.
                            self._log(
                                f"⚠️ {file_label}: Ollama לא יציב - מדלג על הצעות AI לשאר השורות "
                                f"המסומנות ({e})"
                            )
                            break
                        row["alt1"], row["alt2"] = alt1, alt2
                    self._log(f"🔍 {file_label}: {len(flagged_rows)} שורות סומנו לבדיקה")
                self._ui(self.lbl_status.configure, text=f"{file_label} - ממתין לעריכת כתוביות...")
                corrections = self._run_manual_review(file_label, all_rows, video_path)
                for index, corrected_text in corrections.items():
                    if corrected_text:
                        translated_cores[index] = corrected_text
                self._log(f"✅ {file_label}: עריכת הכתוביות הושלמה - {len(corrections)} שורות עודכנו.")

            skipped_lines = 0
            with open(temp_srt, "w", encoding="utf-8") as f_srt:
                for idx, (line, translated) in enumerate(zip(subtitle_lines, translated_cores), start=1):
                    # _translate_batch/_translate_core now only ever return clean Hebrew or "" -
                    # never raw source-language text (see contains_foreign_script) - so an empty
                    # result here means translation genuinely failed even after retries. Skip
                    # that cue cleanly (no dialogue event at all) rather than ever falling back
                    # to the untranslated original, which is what used to leak Chinese/Japanese/
                    # English text into the final subtitle.
                    heb_text = translated.strip()
                    if not heb_text:
                        skipped_lines += 1
                        continue
                    heb_text = force_rtl_base_direction(heb_text)
                    f_srt.write(f"{idx}\n{line['start']} --> {line['end']}\n{heb_text}\n\n")
            if skipped_lines:
                self._log(f"⚠️ {file_label}: {skipped_lines} שורות לא תורגמו ודולגו (כדי לא להציג טקסט לא מתורגם)")
            self._log(f"{file_label}: תרגום {total_lines} שורות הושלם!")

            # Step5: Export
            if self.cancel_requested:
                raise BatchCancelled("התהליך בוטל על ידי המשתמש")
            self._wait_for_thermal_safety(file_label)
            self._set_stage("export")
            self._update_file_progress(file_index, total_files, 0.8, f"{file_label} - מייצא קובץ סופי...")

            if self.mode_var.get() == "srt_only":
                out_path = os.path.normpath(os.path.join(out_dir, f"{base_name}_translated_HE.srt"))
                self._log(f"{file_label}: שומר קובץ כתוביות SRT בלבד (ללא עיבוד וידאו)...")
                shutil.copy(temp_srt, out_path)
            elif self.mode_var.get() == "express":
                out_path = os.path.normpath(os.path.join(out_dir, f"{base_name}_translated_HE.mkv"))
                self._log(f"{file_label}: יוצר MKV עם כתוביות רכות...")
                # Copy video/audio streams untouched and mux the Hebrew SRT as a proper soft-sub track
                # (mov_text is only valid for MP4/MOV - MKV needs the native "srt" subtitle codec)
                self._run_ffmpeg(
                    [FFMPEG_PATH, "-i", video_path, "-i", temp_srt,
                     "-map", "0:v:0", "-map", "0:a?", "-map", "1:0",
                     "-c:v", "copy", "-c:a", "copy", "-c:s", "srt",
                     "-disposition:s:0", "default",
                     "-y", out_path]
                )
            else:
                out_path = os.path.normpath(os.path.join(out_dir, f"{base_name}_translated_HE.mp4"))
                self._log(f"{file_label}: יוצר Hardsub בסגנון Netflix...")
                # Create ASS - check the result instead of silently continuing. Feeding FFmpeg's
                # subtitles filter a .ass file that was never written just produces a cryptic
                # generic exit code, not a clear error, so fail fast here with a real message.
                ass_ok = create_netflix_style_ass(
                    temp_srt, temp_ass, video_path, SUBTITLE_POS_Y_PERCENT,
                    font_scale=self.preview.font_px / 28,
                    primary_color_hex=SUBTITLE_COLOR_HEX,
                    sign_events=detected_signs
                )
                if not ass_ok or not verify_output_file(temp_ass):
                    raise RuntimeError(
                        f"יצירת קובץ הכתוביות (ASS) נכשלה עבור {file_label} - בדוק את {LOG_FILE} לפרטים"
                    )
                self._burn_netflix_hardsub(video_path, temp_ass, out_path, file_label)

            # Post-process QA: don't report success for a truncated/missing export
            if not verify_output_file(out_path):
                raise RuntimeError(f"קובץ הפלט לא נוצר כראוי או ריק (0 בייטים): {out_path}")

            # Also save a standalone .srt file alongside the main export in "express" (MKV) mode,
            # where the translation otherwise only exists muxed inside the video with no way to
            # reuse it on its own (a different player, re-muxing later, quick editing) without
            # re-running translation or pulling it back out of the video. "netflix" (hardsub MP4)
            # mode is deliberately EXCLUDED from this (2026-07-25, user report): its subtitles are
            # already burned into the video's pixels, so a companion .srt there is just clutter
            # the user explicitly didn't want next to the finished file - if they want a reusable
            # .srt for a hardsub run, "כתוביות בלבד" mode already exists for exactly that.
            # "srt_only" mode already IS this file (out_path itself), so skip the redundant
            # self-copy there too. Best-effort: the main export already succeeded and was just
            # verified above, so a failure here logs but never fails the whole file.
            if self.mode_var.get() == "express":
                srt_out_path = os.path.normpath(os.path.join(out_dir, f"{base_name}_translated_HE.srt"))
                try:
                    shutil.copy(temp_srt, srt_out_path)
                    self._log(f"{file_label}: קובץ כתוביות SRT נפרד נשמר גם הוא ({os.path.basename(srt_out_path)})")
                except Exception as e:
                    logging.error(f"Failed to save standalone companion SRT alongside {out_path}: {e}")

            # File is fully done - the saved transcript (if any) would otherwise make a FUTURE
            # unrelated re-run of this same source file skip straight to translation using a
            # stale transcript instead of noticing the file should just be re-exported fresh.
            clear_transcript_checkpoint(item["path"])

            self.last_output_dir = out_dir
            self.last_output_path = out_path
            self._set_stage("done")
            self._update_file_progress(file_index, total_files, 1.0, f"{file_label} - הושלם!")
            self._log(f"✅ {file_label}: הושלם בהצלחה! (אומת: קובץ פלט תקין)")

        finally:
            # Cleanup
            for f in [temp_audio, temp_srt, temp_ass, temp_clip]:
                try:
                    os.remove(f)
                except Exception:
                    pass
            HardwareProfile.release_gpu_memory()

    def _update_file_progress(self, file_index, total_files, local_fraction, status_text):
        local_fraction = max(0.0, min(local_fraction, 1.0))
        overall = (file_index + local_fraction) / max(total_files, 1)
        self._set_progress(overall, status_text)
        self._set_file_progress(local_fraction)
        self._ui(self.lbl_batch_counter.configure, text=f"📦 קובץ {file_index + 1} מתוך {total_files}")

    def _on_batch_finished(self):
        self.is_processing = False
        was_cancelled = self.cancel_requested
        self.btn_start.configure(state="normal", text="🚀 התחל תרגום")
        self.btn_add_files.configure(state="normal")
        self.btn_clear_queue.configure(state="normal")
        self.btn_cancel.configure(state="normal")
        for item in self.video_queue:
            item["btn_remove"].configure(state="normal")

        SleepGuard.allow_sleep()
        # Whisper already releases its own GPU memory per-file (see the translate step), but the
        # Hebrew fluency scorer's dictaBERT model (see HebrewFluencyScorer) stays resident for the
        # app's lifetime once first used - freeing the CUDA allocator's cached blocks here, at the
        # natural point where the whole queue is done and nothing else needs the GPU, keeps VRAM
        # pressure down for the weaker/shared-GPU machines this matters most for.
        HardwareProfile.release_gpu_memory()

        completed = self.batch_completed_files
        total = self.batch_total_files
        if was_cancelled:
            self.lbl_status.configure(text=f"⛔ הביצוע בוטל ({completed}/{total} הושלמו)")
            self._log(f"התור בוטל על ידי המשתמש - {completed}/{total} קבצים הושלמו")
            self._set_status_pill("בוטל", Theme.WARNING)
        elif completed == total and total > 0:
            self.progress_bar.set(1.0)
            self.lbl_progress_percent.configure(text="100%")
            self.lbl_status.configure(text=f"✅ התור הושלם! {completed}/{total} קבצים")
            self._log(f"כל התור הושלם בהצלחה! {completed}/{total} קבצים עובדו")
            show_toast("אנימה טרנסלטור פרו", f"התור הושלם! {completed}/{total} קבצים מוכנים")
            self._set_status_pill("הושלם", Theme.SUCCESS)
            self._clear_batch_state()
            play_completion_chime()
            CompletionDialog(
                self, "✅ הצלחה!", f"התור הושלם! {completed}/{total} קבצים תורגמו בהצלחה",
                output_dir=self.last_output_dir, output_path=self.last_output_path, accent=Theme.SUCCESS
            )
        else:
            self.lbl_status.configure(text=f"⚠️ הסתיים עם שגיאות ({completed}/{total} הצליחו)")
            self._log(f"התור הסתיים עם שגיאות - {completed}/{total} קבצים הצליחו")
            self._set_status_pill("הסתיים עם שגיאות", Theme.DANGER)
            CompletionDialog(
                self, "⚠️ הסתיים עם שגיאות",
                f"{completed}/{total} קבצים תורגמו בהצלחה. בדוק את היומן ואת {LOG_FILE} לפרטים.",
                output_dir=self.last_output_dir, output_path=self.last_output_path, accent=Theme.WARNING
            )

        self.cancel_requested = False
        if self.tray_icon:
            try:
                self.tray_icon.title = "AnimeTranslatorPro"
            except Exception:
                pass

    def _format_time(self, secs):
        h = int(secs // 3600)
        m = int((secs %3600)//60)
        s = int(secs%60)
        ms = int((secs%1)*1000)
        return f"{h:02}:{m:02}:{s:02},{ms:03}"

    # Three hardening rules merged in from the general-purpose assistant prompt reviewed with
    # the user - deliberately NOT the full slash-command/auto-detect system, which would
    # conflict with _parse_batch_response's requirement that every reply be exactly N
    # translated lines (a model free to decide "summarize instead" breaks the SRT timing,
    # since each line must map 1:1 back to its original timestamp).
    _HARDENING_RULES_HE = (
        " אל תוסיף שום משפט פתיחה, הקדמה או ניסוח כמו 'הנה התרגום:' - הפלט צריך להיות אך ורק "
        "התוצאה הסופית, בלי שום תוספת מסביב. שמור בדיוק על כל קוד, תגית HTML/ASS או מבנה JSON "
        "שמופיע בטקסט המקורי - אל תתרגם ואל תשנה אותם. הפלט חייב להיות טקסט נקי ותקין: בלי "
        "תווים שבורים, בלי תגית פתוחה ללא סגירה, ובלי תגיות שלא היו במקור. "
        "אם מופיעה בטקסט המקורי מילה או ביטוי עברי בתוך סוגריים מרובעים כגון [אח גדול] - זהו "
        "תרגום נכון שהוכן מראש עבור מונח פנייה משפחתי (כמו Big Brother/Onii-chan), ואינו טעות "
        "הקלדה או תג טכני: שלב את התוכן שבתוך הסוגריים בדיוק כפי שהוא (ללא הסוגריים המרובעים "
        "עצמם) במקומו הטבעי בתוך המשפט העברי המתורגם, במקום המילה האנגלית המקורית - אל תתרגם "
        "אותו מחדש, אל תשנה אותו ואל תמציא לו חלופה אחרת. "
        "אתה מתמחה אך ורק בזוג השפות עברית-אנגלית (תרגום דו-כיווני ביניהן) - אינך תומך ואינך "
        "רשאי להשתמש בשום שפה שלישית כלשהי בתשובה שלך, מכל סיבה שהיא: לא רוסית/קירילית, לא "
        "ערבית, לא סינית, לא יפנית, לא קוריאנית ולא כל שפה אחרת. תרגם אך ורק לעברית - יהיה "
        "השפה המקורית אשר תהיה, התוצאה הסופית חייבת להיות עברית מלאה בלבד. לעולם אל תשאיר "
        "ולו מילה אחת בשפת המקור, ולעולם אל תערבב שתי שפות באותה שורה - לא חצי משפט מתורגם "
        "וחצי במקור. אם שם או מילה אינם ניתנים לתרגום ישיר, תעתק אותם לעברית פונטית לפי "
        "הצליל שלהם (ראה כלל התעתוק למטה) - לעולם אל תכתוב אותם באותיות של שפה שלישית כלשהי. "
        "אם אינך מצליח להבין או לתרגם שורה מסוימת, תרגם אותה בצורה חופשית וסבירה ככל האפשר - "
        "אך בשום מקרה אל תחזיר את הטקסט המקורי הלא-מתורגם ואל תמציא תשובה בשפה שאינה עברית. "
        "מדיניות אפס-הסברים: בשום מקרה אל תוסיף הסבר, ניתוח, פרשנות או הערה כלשהי על החלטות "
        "התרגום שלך - לא לפני התרגום, לא אחריו ולא בתוכו. גם אם תוכן המשפט המקורי עצמו עוסק "
        "בהגייה, באיות, בדקדוק, בפירוש מילה או בשם של דמות (למשל דמות שמסבירה בעצמה כיצד לבטא "
        "שם), אל תפרש זאת כפנייה אליך או כבקשה שתענה עליה או תנתח אותה - התייחס לכל קלט אך ורק "
        "כדיאלוג להעברה טבעית לעברית, בדיוק כפי שהוא, ותרגם אותו בלבד. הפלט חייב להכיל את "
        "התרגום עצמו בלבד, ולא אף מילה שמסבירה, מתארת או מנמקת את תהליך התרגום. "
        "לעולם אל תכלול בתשובתך קו תחתון (_) או כל מזהה, תג, placeholder או שאריות טכניות "
        "פנימיות מכל סוג - הפלט חייב להיות עברית טבעית וקריאה בלבד, בדיוק כמו שכתוביות מקצועיות "
        "אמורות להיראות."
    )

    # Concrete rules + minimal-pair examples (a model follows "X not Y" far more reliably than
    # an abstract instruction like "use correct grammar"), covering exactly the failure classes
    # reported in practice: gendered verb/pronoun agreement, adjective-noun agreement, blind
    # phonetic transliteration of foreign names, and literal calque phrasing instead of natural
    # Hebrew word order.
    _GRAMMAR_RULES_HE = (
        " חוקי דקדוק עבריים שאסור להפר: "
        "(1) התאמת מין ומספר בין כינוי גוף לפועל היא חוקית ואינה גמישה, ולא רק בגוף שלישי - "
        "לעולם אל תחזיר צירוף כמו 'הוא לא קיבלה' או 'היא אמר'. זה חל על כל גוף: גוף ראשון "
        "('אני חושב' כשהדובר זכר, לעומת 'אני חושבת' כשהדובר נקבה), גוף שני יחיד בפניה ישירה "
        "('אתה בטוח?' לזכר, לעומת 'את בטוחה?' לנקבה), גוף שני רבים ('אתם הלכתם' לעומת 'אתן "
        "הלכתן'), וגוף שלישי רבים ('הם ידעו' לעומת 'הן ידעו'). זהה את מגדר הדובר/הנמען מההקשר "
        "(שם, כינוי, הקשר קודם) ובחר את הצורה הנכונה - לעולם אל תבחר ברירת מחדל בלשון זכר כברירת "
        "מחדל כשההקשר מצביע במפורש על נקבה. "
        "(2) שם תואר מתאים במין ובמספר לשם העצם שהוא מתאר - 'ציפור קטנה' ולא 'ציפור קטן'. "
        "(3) שם של דמות שלא קיים בעברית מתועתק פונטית לפי הצליל שלו באנגלית, ולעולם לא מוחלף "
        "בשם עברי קיים שנשמע דומה במקרה - למשל 'Chabi' הופך ל'צ'אבי', לא ל'צבי'. "
        "(4) תרגם משמעות, לא מבנה תחבירי מילה-במילה - נסח מחדש בסדר מילים טבעי לעברית במקום "
        "העתקה מילולית של מבנה המשפט האנגלי; למשל 'מכשפה של עמק הבודד' הוא תרגום מילולי גרוע, "
        "'המכשפה מהעמק הבודד' הוא הניסוח הטבעי הנכון. "
        "(5) כינויי פנייה משפחתיים שמקורם ביפנית (Onii-chan/Aniki/'Big Brother'/'Bro' כפנייה "
        "לאח; Onee-chan/'Big Sister'/'Sis' כפנייה לאחות) מתורגמים תמיד לכינוי הפנייה המשפחתי "
        "העברי הטבעי המקביל - 'אחי' או 'אח גדול' לאח, 'אחותי' או 'אחותי הגדולה' לאחות - ולעולם "
        "לא לתרגום מילולי-הזוי או למונח שאינו קשור למשמעות המקורית (לדוגמה: 'Big Brother' "
        "חייב להפוך לכינוי פנייה לאח, לא ל'אבא' או לכל דמות/מונח אחר שלא הוזכר בטקסט המקורי). "
        "כלל זה חל באותה מידה גם כשהמילה המקורית כתובה בכתיב לא-תקני שמחקה מבטא, גמגום או דיבור "
        "של ילד קטן (למשל 'Bwudder' במקום 'Brother', 'wittle' במקום 'little') - זהה תמיד את "
        "המילה התקנית שמאחורי הכתיב החריג ותרגם את משמעותה הנכונה; אסור בתכלית האיסור להמציא "
        "תרגום שגוי, לא קשור או הזוי רק בגלל איות לא רגיל."
    )

    def _build_system_prompt(self, genre, batch=False):
        style_hint = GENRE_STYLE_HE.get(genre, GENRE_STYLE_HE["default"])
        base = (
            "אתה מתרגם אנימה מקצועי ומנוסה. "
            f"{style_hint} "
            "תרגם מאנגלית לעברית טבעית, מודרנית וזורמת - עברית יומיומית ומדוברת כפי שאנשים "
            "באמת מדברים היום, לא עברית ארכאית, גבוהה או ספרותית מדי - תוך שמירה על ההקשר, "
            "הסלנג וההתאמה המגדרית הנכונה. אל תתרגם מילה-במילה באופן מכני: עדיף ניסוח טבעי "
            "וזורם על תרגום מילולי שנשמע מאולץ. "
            "אם בטקסט המקורי מופיעות תגיות עיצוב באמצע המשפט (כגון <i>, <b> או קודי {\\...}), "
            "השאר אותן בדיוק כפי שהן, במיקומן המקורי, ותרגם רק את הטקסט הטבעי סביבן."
            f"{self._GRAMMAR_RULES_HE}"
            f"{self._HARDENING_RULES_HE}"
        )
        if batch:
            return (
                f"{base} תקבל בהודעת המשתמש, לפי הסדר: (א) רשימת דמויות ומגדרן שכבר זוהו "
                "בסצנה עד כה - השתמש בה כדי לשמור על מגדר עקבי לאורך כל התרגום, לעולם אל תסתור "
                "אותה; (ב) 'הקשר קודם' - שורות קודמות עם המקור והתרגום שכבר בוצע להן, להבנת "
                "השיחה בלבד, אסור לתרגם או להחזיר אותן שוב; (ג) כמה שורות כתוביות ממוספרות "
                "לתרגום בפועל; (ד) ייתכן ותקבל גם 'רמזים חזותיים' - תיאור אוטומטי של הדמויות "
                "הנראות בפריים מהוידאו בזמן שורה מסוימת, שנועד לעזור בקביעת מגדר כשאין רמז "
                "טקסטואלי ברור. זהו רמז תומך בלבד, לא עובדה מוחלטת - אם יש סתירה בינו לבין "
                "רשימת הדמויות הידועה או ההקשר הטקסטואלי הברור, תן תמיד עדיפות לטקסט; (ה) "
                "'השורה הבאה' - רמז לכיוון שהשיחה הולכת אליו, גם אותה אסור "
                "לתרגם עכשיו. תרגם רק את השורות הממוספרות בסעיף (ג), כל אחת מתוך מלוא ההקשר "
                "שסביבה, והחזר בדיוק אותו מספר שורות באותה מספור - כל שורה בפורמט 'מספר) תרגום' "
                "ותו לא. בסיום, אם זיהית דמויות חדשות (או המגדר שלהן התבהר) בשורות שתרגמת "
                "עכשיו, הוסף שורה אחרונה נפרדת בפורמט המדויק: 'דמויות: שם1=זכר; שם2=נקבה' "
                "(רק אם יש דמויות חדשות לדווח - אחרת השמט את השורה הזו לגמרי). ללא הערות, ללא "
                "כותרות וללא הסברים נוספים מעבר לזה, וללא הקדמות כמו 'Sure, here is the "
                "translation'. לדוגמה, אם קיבלת בדיוק את השורות '1) Hello\\n2) Goodbye' הפלט "
                "התקין היחיד הוא בדיוק:\n1) שלום\n2) להתראות\nללא שום טקסט נוסף מכל סוג שהוא "
                "לפני, אחרי, או בין השורות הממוספרות."
            )
        return f"{base} החזר אך ורק את התרגום בעברית, ללא הערות וללא מילים נוספות."


    def _build_batch_user_content(self, texts, context_pairs=None, next_line=None, registry=None, vision_hints=None):
        parts = []
        if registry is not None:
            registry_text = registry.as_context_text()
            if registry_text:
                parts.append(f"דמויות ומגדר שכבר זוהו (שמור על עקביות!): {registry_text}")
        if context_pairs:
            ctx_lines = "\n".join(f"- מקור: {src} | תרגום: {tr}" for src, tr in context_pairs)
            parts.append(f"הקשר קודם (מקור+תרגום שכבר בוצע - לצורך המשכיות בלבד, אל תתרגם שוב):\n{ctx_lines}")
        parts.append("\n".join(f"{i}) {t}" for i, t in enumerate(texts, start=1)))
        if vision_hints:
            # vision_hints is keyed by the SAME 1-based numbering used in the block above (see
            # _translate_batch, which remaps global subtitle_lines indices to this chunk's local
            # 1-based numbers before calling in). Soft signal only - see the "(ד)" clause in
            # _build_system_prompt's batch instructions for how the model is told to weigh it.
            hint_lines = "\n".join(f"- שורה {i}: {desc}" for i, desc in sorted(vision_hints.items()))
            parts.append(
                "רמזים חזותיים (תיאור אוטומטי של הדמויות הנראות בפריים מהוידאו - רמז תומך "
                f"בלבד, ראה הנחיה):\n{hint_lines}"
            )
        if next_line:
            parts.append(f"השורה הבאה בשיחה (רמז הקשר בלבד - אל תתרגם אותה עכשיו): {next_line}")
        return "\n\n".join(parts)

    # Stage 2 of the dual-stage ensemble (see _translate_batch): the same Ollama model is called
    # again, right after Stage 1 produces a draft, with a dedicated proofreading-only prompt -
    # deliberately reusing _parse_batch_response's exact numbered-line format so this needed zero
    # new parsing code. A single model in two different roles (translator, then editor) was
    # chosen over two different models specifically to avoid Ollama swapping model weights in and
    # out of VRAM between every chunk, which would cost real reload latency per batch on top of
    # the extra call itself.
    _CRITIC_HARDENING_RULES_HE = (
        " החזר אך ורק את השורות המתוקנות (או המקוריות, אם אין מה לתקן) באותו פורמט המספור "
        "בדיוק, שורה אחת לכל שורה שקיבלת לעריכה - בלי כותרות, בלי הסברים, בלי לציין מה שינית "
        "ובלי הקדמות. אל תוסיף, תשמיט או תמזג שורות, ואל תשנה את מספרן. שמור בדיוק על כל תגית "
        "HTML/ASS או קוד שמופיע בטקסט - אל תיגע בהם. הפלט שלך חייב להיות עברית בלבד. מדיניות "
        "אפס-הסברים: גם אם התרגום או המקור עוסקים בהגייה, באיות או בפירוש מילה, תפקידך הוא רק "
        "להגיה את הטקסט, לא לענות עליו או לנתח אותו - אל תוסיף אף מילה שאינה חלק מהתרגום "
        "המתוקן עצמו. לדוגמה, אם קיבלת לעריכה שתי שורות, הפלט התקין היחיד הוא בדיוק:\n1) "
        "התרגום המתוקן הראשון\n2) התרגום המתוקן השני\nללא שום טקסט נוסף מכל סוג שהוא לפני, "
        "אחרי, או בין השורות הממוספרות. לעולם אל תכלול קו תחתון (_) או כל מזהה/תג/placeholder "
        "פנימי בתרגום המתוקן - עברית נקייה וקריאה בלבד."
    )

    def _build_critic_system_prompt(self, genre):
        style_hint = GENRE_STYLE_HE.get(genre, GENRE_STYLE_HE["default"])
        return (
            "אתה עורך/מגיה מקצועי לתרגומי אנימה מאנגלית לעברית - השלב השני בצינור תרגום "
            "דו-שלבי. מתרגם אחר כבר תרגם כל שורה; תפקידך היחיד הוא הגהה, לא תרגום מחדש: לתקן "
            "התאמת מגדר/גוף/זמן, ניסוח מאולץ או לא טבעי, וסדר מילים לא-עברי - ולהשאיר כל שורה "
            f"שכבר תקינה בדיוק כפי שהיא, מילה במילה, בלי לגעת בה. {style_hint} תקבל לכל שורה גם "
            "את המקור באנגלית וגם את טיוטת התרגום לעברית, כדי שתוכל לבדוק התאמה למשמעות "
            "המקורית - אך אתה מתקן את העברית, לא מתרגם את האנגלית מחדש."
            f"{self._GRAMMAR_RULES_HE}"
            f"{self._CRITIC_HARDENING_RULES_HE}"
        )

    def _build_critic_batch_user_content(self, source_texts, draft_translations):
        lines = "\n".join(
            f"{i}) מקור: {src}\n   טיוטה: {draft}"
            for i, (src, draft) in enumerate(zip(source_texts, draft_translations), start=1)
        )
        return (
            f"הגה את {len(source_texts)} השורות הבאות. לכל שורה החזר את מספרה ולאחריו התרגום "
            f"הסופי בפורמט 'מספר) תרגום' בלבד, בדיוק {len(source_texts)} שורות:\n\n{lines}"
        )

    def _ollama_call(self, system_prompt, user_content, context_label):
        """Shared Ollama transport for every text-translation-shaped LLM call in this app
        (batch/single-line translation, critic edit, gender correction, fluency retry, sign
        translation, manual-review suggestions, the free-text utility panel). Uses /api/chat
        (system+user messages) rather than /api/generate (one flat prompt) - see the comment at
        OLLAMA_CHAT_URL for why. Retries on network errors and trips the circuit breaker after
        OLLAMA_CIRCUIT_BREAKER_THRESHOLD consecutive failures (see the raise below). Returns the
        model's reply text, or None if a non-network failure occurred (caller should then keep
        the original, untranslated text).

        stream=True against Ollama, not stream=False: reading the reply as incremental token
        chunks (instead of one opaque blocking call) means an emergency-stop click aborts within
        about one token's latency instead of having to wait out the rest of a call that can
        legitimately run for tens of seconds - up to OLLAMA_TIMEOUT_SECONDS in the worst case -
        with the batch loop's own cancel check (see _translate_batch) only running BETWEEN calls.
        It also keeps self.lbl_status visibly moving during one long chunk instead of looking
        stuck at whatever text was there before the call started, which is exactly what a slow
        chunk read as "the app froze" in practice.

        temperature=0.2 (lowered from 0.3): translation accuracy/consistency benefits from a
        more deterministic, lower-variance sampling than free-form creative writing would - this
        is a focused Hebrew<->English translation specialist, not a brainstorming assistant.
        Not pushed all the way to 0.0, which some local models are prone to looping/repeating
        output under. repeat_penalty is nudged slightly above Ollama's own default for the same
        reason at this lower temperature."""
        payload = {
            "model": self.model_var.get(),
            "messages": [
                {"role": "system", "content": system_prompt},
                {"role": "user", "content": user_content},
            ],
            "stream": True,
            "options": {"temperature": 0.2, "top_p": 0.9, "repeat_penalty": 1.15}
        }
        for attempt in range(1, OLLAMA_MAX_RETRIES + 1):
            if self.cancel_requested:
                raise BatchCancelled("התהליך בוטל על ידי המשתמש")
            logging.debug(f"{context_label}: Ollama request attempt {attempt}/{OLLAMA_MAX_RETRIES} (model={payload['model']}, {len(user_content)} chars)")
            _ollama_start = time.time()
            try:
                with requests.post(OLLAMA_CHAT_URL, json=payload, timeout=OLLAMA_TIMEOUT_SECONDS, stream=True) as resp:
                    resp.raise_for_status()
                    chunks = []
                    chars_received = 0
                    last_status_update = _ollama_start
                    for raw_line in resp.iter_lines():
                        if self.cancel_requested:
                            resp.close()
                            raise BatchCancelled("התהליך בוטל על ידי המשתמש")
                        if not raw_line:
                            continue
                        # Raw bytes, not iter_lines(decode_unicode=True): that path decodes
                        # using resp.encoding, which requests has to GUESS from response headers
                        # for a content-type like Ollama's ndjson stream that carries no charset -
                        # a wrong guess would silently corrupt the Hebrew text inside every
                        # chunk. json.loads accepts bytes directly and auto-detects UTF-8 per the
                        # JSON spec (RFC 8259), the same safe path resp.json() already used above
                        # in the old non-streaming version.
                        piece = json.loads(raw_line)
                        content = piece.get("message", {}).get("content", "")
                        if content:
                            chunks.append(content)
                            chars_received += len(content)
                            # Throttled to 2x/sec - same idea as _on_translate_progress's rate
                            # calc: a native label redraw is cheap, but there is no reason to
                            # fire it on every single token either.
                            now = time.time()
                            if now - last_status_update >= 0.5:
                                last_status_update = now
                                self._ui(
                                    self.lbl_status.configure,
                                    text=f"{context_label} - מקבל תגובה מהמודל... ({chars_received} תווים)"
                                )
                        if piece.get("done"):
                            break
                    text = "".join(chunks).strip()
                logging.debug(f"{context_label}: Ollama responded in {time.time() - _ollama_start:.1f}s")
                # Reasoning models (e.g. deepseek-r1) prepend a <think>...</think> block -
                # strip it so only the actual translation is ever cached/written out.
                for close_tag in ("</think>", "</thought>"):
                    if close_tag in text:
                        text = text.split(close_tag)[-1].strip()
                self._ollama_fail_streak = 0
                return text
            except BatchCancelled:
                raise
            except (requests.exceptions.ReadTimeout, requests.exceptions.ConnectionError, requests.exceptions.HTTPError) as e:
                # HTTPError (raise_for_status - a 500 etc.) is now retried and counted toward
                # the circuit breaker exactly like a timeout/connection error, not given up on
                # instantly. Confirmed necessary in practice (2026-07-17): a real full-episode
                # run hit repeated "500 Internal Server Error" responses from Ollama (most likely
                # transient VRAM pressure right after the vision-model pass handed off to the
                # translation model - see the explicit unload call this bug also motivated, at
                # the end of _run_vision_pass) - under the OLD code each 500 returned None
                # instantly with NO retry and WITHOUT incrementing _ollama_fail_streak at all, so
                # the circuit breaker below could never trip on a run of 500s, however long. The
                # app ground through the rest of a 636-line file for over an hour instead of
                # aborting (resumably) within a few failed calls.
                if attempt < OLLAMA_MAX_RETRIES:
                    self._log(
                        f"⚠️ {context_label} נכשל (ניסיון {attempt}/{OLLAMA_MAX_RETRIES}): {e}. "
                        f"מנסה שוב בעוד {OLLAMA_RETRY_DELAY_SECONDS} שניות..."
                    )
                    time.sleep(OLLAMA_RETRY_DELAY_SECONDS)
                else:
                    logging.exception(f"{context_label} failed after {OLLAMA_MAX_RETRIES} attempts")
                    self._log(f"❌ {context_label} נכשל אחרי {OLLAMA_MAX_RETRIES} ניסיונות: {e}")
            except Exception as e:
                # Non-network, non-HTTP failures (a malformed response body, etc.) won't fix
                # themselves on retry, so fail this call immediately.
                logging.exception(f"{context_label} failed")
                self._log(f"שגיאת תרגום: {e}")
                return None

        # Circuit breaker: if Ollama has now failed OLLAMA_CIRCUIT_BREAKER_THRESHOLD calls in a
        # row, it is almost certainly down entirely (not just one slow request) - grinding
        # through the rest of the file at 3 retries x several seconds PER CALL would waste huge
        # amounts of time and silently produce a file that's "done" but not actually translated
        # at all. Abort the whole file loudly instead, so the batch loop marks it "failed" (not
        # "done"), which keeps it out of completed_paths and makes it resumable once Ollama is
        # back up (see _check_crash_recovery).
        self._ollama_fail_streak = getattr(self, "_ollama_fail_streak", 0) + 1
        if self._ollama_fail_streak >= OLLAMA_CIRCUIT_BREAKER_THRESHOLD:
            raise RuntimeError(
                f"Ollama אינו מגיב אחרי {self._ollama_fail_streak} קריאות רצופות שנכשלו - "
                f"ודא ש-Ollama פועל בכתובת {OLLAMA_CHAT_URL} ונסה שוב (ניתן יהיה להמשיך מהמקום שנעצר)."
            )
        return None

    def _llm_call(self, system_prompt, user_content, context_label):
        """Single entry point for every translation-shaped LLM call in this app (batch/single-line
        translation, AI review suggestions, gender auto-correction, fluency rewrite, sign OCR
        translation) - local Ollama only. All cloud/API translation paths (OpenRouter Free Hub
        and personal-key custom provider) were removed per explicit request, 2026-07-24."""
        return self._ollama_call(system_prompt, user_content, context_label)

    def _generate_review_alternatives(self, source_text, hebrew_text, genre):
        """Ask the local model for 2 alternative Hebrew translations of one Manual Review Mode
        flagged line, for the review dialog's one-click suggestion buttons. Best-effort: any
        failure just means that row shows no suggestion buttons - it never blocks or fails the
        review itself, since the user can always type a correction by hand."""
        prompt = (
            "התרגום הבא לעברית סומן כחשוד (יתכן שנשאר בו טקסט לא מתורגם, או שגיאה אחרת). "
            "הצע 2 חלופות תרגום טובות, נקיות וטבעיות בעברית למשפט המקורי באנגלית. "
            "החזר אך ורק שתי שורות, בדיוק בפורמט הזה:\n1. <חלופה ראשונה>\n2. <חלופה שנייה>\n"
            "ללא כותרות, ללא הסברים וללא שום טקסט נוסף."
        )
        user_content = f"מקור (אנגלית): {source_text}\nתרגום נוכחי (חשוד): {hebrew_text}"
        result = self._llm_call(prompt, user_content, "הצעות AI לבקרת איכות")
        if not result:
            return None, None
        alt1 = alt2 = None
        for line in result.splitlines():
            m = self._BATCH_LINE_RE.match(line)
            if not m:
                continue
            num, text = int(m.group(1)), m.group(2).strip()
            if num == 1 and text:
                alt1 = text
            elif num == 2 and text:
                alt2 = text
        return alt1, alt2

    def _run_manual_review(self, file_label, all_rows, video_path):
        """Manual Review Mode checkpoint: blocks the CALLING thread (always the batch worker
        thread here, never the Tk main thread) until the user closes the SubtitleEditorDialog.
        Dialog creation is marshaled onto the main thread via _ui (Tkinter widgets must never be
        touched off-thread - see _ui's docstring); the corrected-lines dict crosses back over a
        plain dict + threading.Event rather than a Tk variable, for the same reason.

        Polls done_event with a short timeout instead of a plain blocking wait() specifically so
        emergency-stop can reach in here: this is the one step in the whole pipeline that waits
        on a HUMAN, not a bounded computation, so it's also the one place an old plain wait()
        could leave a cancelled batch stuck forever with no way to actually stop (confirmed in
        practice, 2026-07-26 - the dialog can end up hidden behind some other window on the
        user's desktop with no obvious sign it's even open, and the previously "immediate"
        emergency-stop fix everywhere else in this pipeline still could not reach past this
        specific wait). On cancel, force-closes the dialog itself rather than waiting for the
        user to find and dismiss it."""
        done_event = threading.Event()
        result_holder = {}
        dialog_holder = {}

        def _open_dialog():
            def _on_done(corrections):
                result_holder["corrections"] = corrections
                done_event.set()
            # SubtitleEditorDialog.__init__ already forces itself to the front (lift/focus_force)
            # - see its own docstring/comment for why that's needed on top of transient()+grab_set().
            dialog_holder["dialog"] = SubtitleEditorDialog(self, file_label, all_rows, video_path, on_done=_on_done)

        def _force_close_dialog():
            dialog = dialog_holder.get("dialog")
            if dialog is not None:
                try:
                    dialog.grab_release()
                except Exception:
                    pass
                try:
                    dialog.destroy()
                except Exception:
                    pass

        self._ui(_open_dialog)
        while not done_event.wait(timeout=0.2):
            if self.cancel_requested:
                self._ui(_force_close_dialog)
                break
        return result_holder.get("corrections", {})

    # Third-attempt-only fallback for _translate_core (added 2026-07-17, after a live
    # validation run against a real anime clip caught deepseek-r1:8b translating one line into
    # RUSSIAN, then CHINESE, on two consecutive attempts - not garbage, a coherent translation
    # each time, just into the wrong target language entirely, despite _HARDENING_RULES_HE
    # already forbidding exactly that in the full prompt used for attempts 1-2. Deliberately
    # short and standalone rather than the full genre/grammar/hardening prompt stack - repeating
    # the same long instruction a third time had already failed twice by that point.
    _STRICT_HEBREW_ONLY_PROMPT_HE = (
        "אתה מתרגם מאנגלית לעברית. החזר את התרגום העברי של המשפט הבא, ותו לא. "
        "אסור בהחלט להחזיר את התשובה בשום שפה אחרת מלבד עברית - לא רוסית, לא סינית, לא יפנית, "
        "לא קוריאנית, לא אנגלית. גם אם אתה מתלבט - עדיין חובה לענות אך ורק בעברית."
    )

    def _translate_core(self, text, genre="default"):
        cache_key = TranslationCache.make_key(genre, text)
        cached = TranslationCache.get(cache_key)
        if cached and not contains_foreign_script(cached):
            self._ollama_fail_streak = 0
            return cached

        # Up to 3 attempts: a model occasionally echoes the source language back, or - rarer,
        # confirmed live - translates correctly but into the wrong target language entirely
        # instead of Hebrew. Attempts 1-2 reuse the normal full prompt; attempt 3 switches to
        # _STRICT_HEBREW_ONLY_PROMPT_HE instead of repeating the same already-ignored
        # instruction a third time. A result that still contains non-Hebrew script after all 3
        # attempts is NEVER cached (see below) and never trusted as-is.
        for attempt in range(3):
            prompt = self._build_system_prompt(genre) if attempt < 2 else self._STRICT_HEBREW_ONLY_PROMPT_HE
            result = self._llm_call(prompt, text, "תרגום שורה")
            if result and not contains_foreign_script(result):
                TranslationCache.set(cache_key, result)
                return result
            if result:
                logging.warning(f"Discarding translation still containing non-Hebrew script (attempt {attempt + 1}): {result!r}")

        # All 3 attempts failed (confirmed live 2026-07-17: some specific lines - e.g. one
        # combining "academy" with a military-rank concept - reproducibly corrupt across
        # Arabic/Cyrillic/CJK on every attempt for this model, not just a one-off fluke retrying
        # would fix). Falling back to the original untranslated text instead of "" is a
        # deliberate change from the previous behavior: a blank subtitle line is a silent,
        # invisible gap in the dialogue with no indication anything went wrong, which is worse
        # than one visibly-still-English line - the viewer sees stale-language text, not
        # nothing. Never cached (would permanently freeze a giving-up result in as if it were a
        # real translation), and downstream contains_foreign_script checks correctly still flag
        # it as non-Hebrew, so it stays visible in logs/manual review rather than looking clean.
        logging.warning(f"All 3 translation attempts failed for line, falling back to original text: {text!r}")
        return text

    def _auto_correct_gender(self, hebrew_text):
        """Cheap safety net for the one gender-agreement mistake looks_like_gender_mismatch
        flags (a masculine pronoun next to a feminine-suffixed verb). Asks the model to fix
        ONLY that, or return the line unchanged if it was actually fine - so a false-positive
        heuristic trigger just costs one extra call, never a wrong output."""
        prompt = (
            "יתכן שיש בעיית התאמה מגדרית (זכר/נקבה) בין כינוי גוף לפועל במשפט העברי הבא. "
            "אם אכן יש טעות - תקן אותה. אם המשפט תקין דקדוקית כפי שהוא - החזר אותו בדיוק כמו "
            "שהוא, ללא שינוי. החזר אך ורק את המשפט (המתוקן או המקורי), בלי שום הסבר או הערה."
        )
        result = self._llm_call(prompt, hebrew_text, "תיקון מגדר אוטומטי")
        if result and not contains_foreign_script(result):
            return result.strip()
        return hebrew_text  # correction call failed - keep the original rather than losing the line

    def _critic_edit_batch(self, source_texts, draft_translations, genre):
        """Stage 2 of the dual-stage ensemble: sends this chunk's source text + Stage-1 draft
        translations to the critic prompt, reusing _parse_batch_response as-is. Best-effort like
        every other quality pass in this class: a totally failed Ollama call returns None (caller
        keeps the whole Stage-1 draft unchanged), while a partially malformed reply only falls
        back to the Stage-1 draft for the specific lines the critic didn't cleanly return."""
        response = self._llm_call(
            self._build_critic_system_prompt(genre),
            self._build_critic_batch_user_content(source_texts, draft_translations),
            "עריכה/ביקורת (שלב 2)"
        )
        if not response:
            return None
        edited, _ = self._parse_batch_response(response, len(draft_translations))
        missing = sum(1 for e in edited if not e)
        if missing == len(edited):
            self._log("⚠️ תגובת שלב הביקורת לא התפענחה כראוי - נשארים עם תרגום השלב הראשון")
        elif missing:
            self._log(
                f"⚠️ שלב הביקורת לא החזיר {missing} מתוך {len(edited)} שורות - "
                f"נשמר תרגום השלב הראשון עבורן"
            )
        # Never let the critic introduce a foreign-script or empty regression into one line, and
        # never let a line it failed to return at all discard the rest of the chunk's edits -
        # fall back to that single line's Stage-1 draft instead.
        for j, (edited_line, draft_line) in enumerate(zip(edited, draft_translations)):
            if not edited_line or contains_foreign_script(edited_line):
                edited[j] = draft_line
        return edited

    def _fluency_retry(self, source_text, genre):
        """One bounded re-translation attempt through the Stage-1 translator, fired only when
        HebrewFluencyScorer.looks_unnatural flags the current result as implausible Hebrew.
        Best-effort: any failure just means the caller keeps the existing (flagged) text rather
        than losing the line."""
        system_prompt = (
            self._build_system_prompt(genre)
            + " הניסוח שקיבלת בעבר עבור המשפט הזה יצא לא טבעי בעברית - נסח אותו מחדש, בצורה "
            "שוטפת וטבעית יותר, תוך שמירה מלאה על המשמעות המקורית."
        )
        return self._llm_call(system_prompt, source_text, "ניסוח מחדש (בדיקת שטף עברית)")

    # Tolerant of the numbering variants real Ollama replies use in practice (verified live
    # against deepseek-r1:8b/Ollama 0.32): plain '1)'/'1.', parenthesized '(1)', markdown-bold
    # '**1)**', and '1:' - an optional bullet/markdown prefix, an optional wrapping '(', then
    # the digits, then one of '.', ')', ':' or '-' as the separator, then an optional closing
    # ')' and optional markdown-bold suffix before the actual content.
    _BATCH_LINE_RE = re.compile(
        r'^\s*[\*_"\'\-•>]{0,3}\s*\(?\s*(\d+)\s*[\.\):\-]\)?\s*[\*_"\']{0,2}\s*(.*)$'
    )
    _CHARACTER_REPORT_RE = re.compile(r'^\s*דמויות:\s*(.+)$', re.MULTILINE)

    def _parse_batch_response(self, response_text, expected_count):
        """Returns (translations, character_report_text_or_None). translations is always a
        list of exactly expected_count entries; any index the model didn't return a clean
        non-empty numbered line for is None instead of failing the whole batch - a reasoning
        model garbling or skipping one line out of eleven is common, and previously that
        discarded the ENTIRE chunk's translation, forcing a full one-line-at-a-time redo (the
        actual cause of the "3 minutes for 11 lines" slowdown). Callers now only need to
        re-translate the specific None slots. The character report (an optional trailing
        'דמויות: name=gender; ...' line - see _build_system_prompt) is parsed independently of
        how many numbered lines parsed cleanly, since it's a plain-text bonus, not something
        the SRT timing depends on."""
        found = {}
        for line in response_text.splitlines():
            m = self._BATCH_LINE_RE.match(line)
            if m:
                idx = int(m.group(1))
                text = m.group(2).strip()
                if 1 <= idx <= expected_count and text:
                    found[idx] = text
        char_match = self._CHARACTER_REPORT_RE.search(response_text)
        char_report = char_match.group(1).strip() if char_match else None
        return [found.get(i) for i in range(1, expected_count + 1)], char_report

    # Vision-context pass (see VISION_HINT_VALIDITY_SECONDS for the design rationale and the
    # 2026-07-17 validation notes). English-only prompt: Qwen2.5-VL was tested and validated
    # against this exact wording, and the task itself is a plain visual description, not
    # translation, so there's no reason to route it through the Hebrew hardening-rules
    # machinery built for _build_system_prompt.
    _VISION_PROMPT = (
        "You are analyzing a single frame from an anime for subtitle-translation context. "
        "List each visible character left-to-right, and for each one give your best guess at "
        "their apparent gender presentation (male / female / unclear) based on visual design "
        "cues only (hair, clothing, body shape, face) - do not guess based on names or voices, "
        "you cannot hear anything. If NO characters/people are visible in the frame (e.g. it's "
        "an object, background, logo, or effect), say exactly 'NO CHARACTERS VISIBLE' and "
        "nothing else. Keep each character's line short: 'Position: gender guess (short visual "
        "reason)'."
    )

    def _select_vision_checkpoints(self, subtitle_lines):
        """Selective trigger for the vision pass: picks the smallest set of subtitle_lines
        indices worth pulling a video frame for, instead of every line. A line only becomes a
        checkpoint if it contains a first/second-person pronoun (Hebrew grammar requires
        gendering "I"/"you"/"we" on almost every verb, so this is where ambiguity actually
        costs a wrong translation) AND we're not still within VISION_HINT_VALIDITY_SECONDS of
        the previous checkpoint - nearby lines in the same exchange share one frame's context
        instead of each re-triggering their own extraction+inference call."""
        checkpoints = []
        last_checkpoint_end = None
        for i, line in enumerate(subtitle_lines):
            if not _AMBIGUOUS_PRONOUN_RE.search(strip_all_tags(line["text"])):
                continue
            start_s = _srt_timestamp_to_timedelta(line["start"].replace(",", ".")).total_seconds()
            if last_checkpoint_end is not None and (start_s - last_checkpoint_end) < VISION_HINT_VALIDITY_SECONDS:
                continue
            checkpoints.append(i)
            last_checkpoint_end = _srt_timestamp_to_timedelta(line["end"].replace(",", ".")).total_seconds()
        return checkpoints

    def _extract_frame_at_timestamp(self, video_path, timestamp_seconds, out_path):
        """Pulls a single JPEG frame from video_path via FFmpeg, for one vision checkpoint (see
        _run_vision_pass). Uses fast input-side seeking (-ss before -i) rather than
        frame-accurate output-side seeking - a gender/scene hint doesn't need frame-perfect
        precision, and input seeking is dramatically faster for a pass that may run many times
        per file. Returns True on success, False on any failure (best-effort: a missing frame
        just means that checkpoint gets no hint, never blocks the batch)."""
        ts = self._format_time(max(0.0, timestamp_seconds)).replace(",", ".")
        try:
            self._run_ffmpeg(
                [FFMPEG_PATH, "-ss", ts, "-i", video_path, "-vframes", "1", "-q:v", "2", "-y", out_path],
                timeout=VISION_FRAME_EXTRACT_TIMEOUT_SECONDS
            )
            return os.path.exists(out_path)
        except BatchCancelled:
            raise
        except Exception as e:
            logging.warning(f"Vision frame extraction failed at {ts}: {e}")
            return False

    def _ollama_vision_call(self, image_path):
        """Sends one frame to the local vision model (Settings 'vision_model') for the gender
        hint pass. Separate from _ollama_call: images ride in a dedicated 'images' field on the
        user message that the text-translation path never uses, and there's no retry/circuit-
        breaker machinery here - a single failure just means that one checkpoint gets no hint
        (see _run_vision_pass for the consecutive-failure abort, which handles the "model isn't
        pulled at all" case instead of retrying a doomed call repeatedly).

        Returns (description, error_reason): exactly one of the two is None. error_reason is a
        short, human-readable Hebrew classification (not the raw exception text, which still
        goes to error_log.txt via logging.warning) so _run_vision_pass's abort message can tell
        the user something more useful than "it failed" - a 404 (model not pulled) needs a
        different fix than a timeout or a connection refusal."""
        try:
            with open(image_path, "rb") as f:
                img_b64 = base64.b64encode(f.read()).decode("ascii")
        except Exception as e:
            logging.warning(f"Could not read extracted vision frame {image_path}: {e}")
            return None, "לא ניתן היה לקרוא את הפריים שחולץ מהוידאו"
        payload = {
            "model": self.vision_model_var.get(),
            "messages": [{"role": "user", "content": self._VISION_PROMPT, "images": [img_b64]}],
            "stream": False,
            "options": {"temperature": 0.1},
        }
        try:
            resp = requests.post(OLLAMA_CHAT_URL, json=payload, timeout=VISION_TIMEOUT_SECONDS)
            resp.raise_for_status()
            return resp.json().get("message", {}).get("content", "").strip(), None
        except requests.exceptions.Timeout as e:
            logging.warning(f"Vision analysis timed out for {image_path}: {e}")
            return None, f"המודל לא הגיב תוך {VISION_TIMEOUT_SECONDS} שניות (עומס/GPU תפוס)"
        except requests.exceptions.ConnectionError as e:
            logging.warning(f"Vision analysis connection failed for {image_path}: {e}")
            return None, "לא ניתן להתחבר ל-Ollama"
        except requests.exceptions.HTTPError as e:
            status = e.response.status_code if e.response is not None else "?"
            logging.warning(f"Vision analysis HTTP {status} for {image_path}: {e}")
            if status == 404:
                return None, f"המודל '{self.vision_model_var.get()}' אינו מותקן ב-Ollama"
            return None, f"Ollama החזיר שגיאה (קוד {status})"
        except Exception as e:
            logging.warning(f"Vision analysis failed for {image_path}: {e}")
            return None, "שגיאה לא צפויה"

    def _run_vision_pass(self, video_path, subtitle_lines, file_label):
        """Staged pipeline step between subtitle extraction and translation (see
        _process_single_file): runs every vision checkpoint _select_vision_checkpoints picks
        BEFORE any translation call touches Ollama, so the vision model loads into VRAM once,
        runs its whole batch, and gets swapped out for the translation model exactly once by
        Ollama's own normal model-swap behavior - never interleaved per-line (see the VRAM/
        model-swap design note above _VISION_PROMPT's constants). Returns a dict mapping
        subtitle_lines index -> raw vision description text; a checkpoint's description is
        applied to every line up to the next checkpoint or VISION_HINT_VALIDITY_SECONDS after
        it, whichever comes first, so nearby lines share the one frame's context instead of
        needing their own. Best-effort throughout: any failure just means fewer (or zero) lines
        get a hint, never blocks the translation stage that follows."""
        if not self.settings.get("enable_vision_context", True):
            return {}
        checkpoints = self._select_vision_checkpoints(subtitle_lines)
        if not checkpoints:
            return {}
        self._log(
            f"{file_label}: מריץ ניתוח חזותי ({self.vision_model_var.get()}) על "
            f"{len(checkpoints)} רגעים דו-משמעיים..."
        )
        hints = {}
        consecutive_failures = 0
        with tempfile.TemporaryDirectory() as tmp_dir:
            for n, idx in enumerate(checkpoints):
                if self.cancel_requested:
                    raise BatchCancelled("התהליך בוטל על ידי המשתמש")
                line = subtitle_lines[idx]
                start_s = _srt_timestamp_to_timedelta(line["start"].replace(",", ".")).total_seconds()
                end_s = _srt_timestamp_to_timedelta(line["end"].replace(",", ".")).total_seconds()
                mid_s = start_s + min(0.5, (end_s - start_s) / 2)
                frame_path = os.path.join(tmp_dir, f"vision_frame_{idx}.jpg")

                description, error_reason = None, None
                if self._extract_frame_at_timestamp(video_path, mid_s, frame_path):
                    description, error_reason = self._ollama_vision_call(frame_path)
                else:
                    error_reason = "חילוץ הפריים מהוידאו נכשל"

                if description is None:
                    consecutive_failures += 1
                    if consecutive_failures >= 2:
                        self._log(
                            f"⚠️ ניתוח חזותי נכשל פעמיים ברצף ({error_reason}) - מדלג על שאר "
                            f"הבדיקות עבור קובץ זה."
                        )
                        break
                    continue
                consecutive_failures = 0

                if "NO CHARACTERS VISIBLE" in description.upper():
                    continue

                next_boundary = checkpoints[n + 1] if n + 1 < len(checkpoints) else len(subtitle_lines)
                hint_valid_until = end_s + VISION_HINT_VALIDITY_SECONDS
                for j in range(idx, next_boundary):
                    j_start_s = _srt_timestamp_to_timedelta(
                        subtitle_lines[j]["start"].replace(",", ".")
                    ).total_seconds()
                    if j_start_s > hint_valid_until:
                        break
                    hints[j] = description
        if hints:
            self._log(f"{file_label}: ניתוח חזותי הושלם - {len(hints)} שורות קיבלו רמז חזותי.")
        # Explicitly evict the vision model from Ollama's VRAM now, rather than trusting its own
        # keep_alive TTL to expire before the translation stage's first call. Added 2026-07-17
        # after a real full-episode run hit a storm of "500 Internal Server Error" responses and
        # multi-minute hangs from Ollama immediately after this pass handed off to the
        # translation model - the two models (qwen2.5vl:7b + deepseek-r1:8b) briefly resident
        # together is exactly the VRAM-overlap risk this staged design was meant to avoid (see
        # the design note above _VISION_PROMPT's constants); Ollama's own default eviction
        # timing apparently wasn't fast/reliable enough on its own to prevent it in practice.
        self._ollama_unload_model(self.vision_model_var.get())
        return hints

    def _ollama_unload_model(self, model_name):
        """Explicitly tells Ollama to evict model_name from VRAM immediately (keep_alive: 0
        with no messages to generate), instead of waiting for its normal keep_alive TTL to
        expire on its own. Best-effort: a failure here just means the next model load might
        contend for VRAM a little longer than ideal, never blocks the pipeline."""
        try:
            requests.post(
                OLLAMA_CHAT_URL,
                json={"model": model_name, "messages": [], "stream": False, "keep_alive": 0},
                timeout=30
            )
        except Exception as e:
            logging.warning(f"Failed to explicitly unload Ollama model {model_name}: {e}")

    # On-screen sign/text OCR pass (Stage B). Independent of subtitle_lines entirely - a sign
    # can appear at any point in the video regardless of dialogue timing, so this samples the
    # whole file on a fixed clock (OCR_SCAN_INTERVAL_SECONDS) rather than at line checkpoints
    # like the vision pass above. Same GPU-sequential discipline as everywhere else in this
    # pipeline: EasyOCR loads once, runs its whole scan, and is freed before anything else
    # touches the GPU again.
    @staticmethod
    def _box_center(box):
        x1, y1, x2, y2 = box
        return (x1 + x2) / 2, (y1 + y2) / 2

    def _get_easyocr_reader(self):
        """Lazy, guarded import: easyocr (and its dependencies - opencv, scikit-image,
        torchvision) are only pulled in if the sign-translation feature is actually used, so
        everyone else pays zero extra startup cost/exe size for a feature they have off by
        default. Also applies the python-bidi compatibility shim validated in isolation
        (2026-07-17) before wiring this in: easyocr expects `from bidi import get_display` (a
        newer python-bidi API shape), but this app pins python-bidi to the version its OWN
        Hebrew RTL live-preview rendering already depends on, which only exposes
        bidi.algorithm.get_display (see the import block near the top of this file - that's the
        real, working RTL rendering, never touched here). Re-exposing the SAME function at the
        path easyocr expects avoids ever changing the shared package version."""
        import bidi
        import bidi.algorithm
        bidi.get_display = bidi.algorithm.get_display
        import easyocr
        return easyocr.Reader(["ja", "en"], gpu=bool(self.hw_profile.get("cuda_available")))

    def _run_sign_ocr_pass(self, video_path, file_label):
        """Samples video_path on a fixed clock, runs each sampled frame through EasyOCR, and
        tracks detections across consecutive samples into "sign" entries: a detection only
        becomes a trusted sign if the SAME text keeps reappearing at roughly the SAME screen
        position (within OCR_POSITION_DRIFT_TOLERANCE_PX) across at least OCR_MIN_PERSISTENCE_
        SAMPLES consecutive samples - one-off OCR flukes and camera pans (position drifts, so
        the match breaks) both naturally fail to accumulate enough samples and get dropped, no
        separate scene-cut/motion-tracking logic needed. Returns a list of {"text", "box",
        "start", "end"} dicts (seconds, pixel box in the video's native resolution) - NOT yet
        translated, see _translate_sign_texts. Best-effort throughout: any failure returns
        whatever was found so far (possibly empty), never blocks the rest of the pipeline."""
        if not self.settings.get("enable_sign_translation", False):
            return []
        if self.mode_var.get() in ("srt_only", "express"):
            # Positioned per-region overlays only survive the Netflix-style hardsub export -
            # skip the (expensive) scan entirely rather than do work nothing will ever use.
            return []
        duration = probe_video_duration_seconds(video_path)
        if duration <= 0:
            return []
        try:
            reader = self._get_easyocr_reader()
        except Exception as e:
            logging.error(f"EasyOCR unavailable, skipping sign-translation pass: {e}")
            return []

        sample_count = int(duration // OCR_SCAN_INTERVAL_SECONDS) + 1
        self._log(f"{file_label}: סורק שלטים על המסך (EasyOCR, {sample_count} דגימות)...")
        open_tracks = []
        finalized = []
        try:
            with tempfile.TemporaryDirectory() as tmp_dir:
                for n in range(sample_count):
                    if self.cancel_requested:
                        raise BatchCancelled("התהליך בוטל על ידי המשתמש")
                    t = n * OCR_SCAN_INTERVAL_SECONDS
                    frame_path = os.path.join(tmp_dir, f"ocr_frame_{n}.jpg")
                    if not self._extract_frame_at_timestamp(video_path, t, frame_path):
                        continue
                    try:
                        detections = reader.readtext(frame_path)
                    except Exception as e:
                        logging.warning(f"EasyOCR failed on frame at {t:.1f}s: {e}")
                        continue

                    current = []
                    for box_points, text, conf in detections:
                        text = text.strip()
                        if conf < OCR_CONFIDENCE_THRESHOLD or len(text) < OCR_MIN_TEXT_LENGTH:
                            continue
                        xs = [p[0] for p in box_points]
                        ys = [p[1] for p in box_points]
                        current.append({"text": text, "box": (min(xs), min(ys), max(xs), max(ys))})

                    prev_open = open_tracks
                    open_tracks = []
                    matched_ids = set()
                    for det in current:
                        cx, cy = self._box_center(det["box"])
                        match = None
                        for track in prev_open:
                            if id(track) in matched_ids or track["text"] != det["text"]:
                                continue
                            tcx, tcy = self._box_center(track["box"])
                            if abs(cx - tcx) <= OCR_POSITION_DRIFT_TOLERANCE_PX and abs(cy - tcy) <= OCR_POSITION_DRIFT_TOLERANCE_PX:
                                match = track
                                break
                        if match:
                            match["end"] = t
                            match["box"] = det["box"]
                            match["samples"] += 1
                            matched_ids.add(id(match))
                            open_tracks.append(match)
                        else:
                            open_tracks.append({"text": det["text"], "box": det["box"], "start": t, "end": t, "samples": 1})

                    for track in prev_open:
                        if id(track) not in matched_ids:
                            finalized.append(track)
        finally:
            del reader
            HardwareProfile.release_gpu_memory()

        finalized.extend(open_tracks)
        signs = [t for t in finalized if t["samples"] >= OCR_MIN_PERSISTENCE_SAMPLES]
        self._log(f"{file_label}: זוהו {len(signs)} שלטים יציבים (מתוך {len(finalized)} שזוהו בסך הכל).")
        return signs

    # Deliberately English: this is a plain visual-description/labeling task, not translation,
    # so there's no reason to route it through the Hebrew hardening-rules machinery built for
    # _build_system_prompt - kept consistent with _VISION_PROMPT's own reasoning above.
    _SIGN_TRANSLATION_SYSTEM_PROMPT = (
        "אתה מתרגם טקסט משלטים ומסכים באנימה (Sign Translation) מיפנית/אנגלית לעברית. הטקסט "
        "המקורי הגיע ממנוע OCR אוטומטי וייתכן שיש בו טעויות פענוח קלות - תרגם את הכוונה הסבירה "
        "ביותר, לא את המחרוזת המדויקת אם היא נראית שגויה בעליל. זהו טקסט על שלט/כיתוב/תווית, "
        "לא משפט דיאלוג - תרגם בהתאם: תמציתי וברור, לא בסגנון שיחה. אם אינך יכול לזהות משמעות "
        "סבירה כלל, החזר את הטקסט המקורי ללא שינוי. החזר אך ורק את התרגום הסופי - ללא הערות, "
        "ציטוטים, כותרות או הסברים מכל סוג."
    )

    def _translate_sign_texts(self, signs, file_label):
        """One-at-a-time Ollama call per detected sign (reuses the main text model, right
        alongside the main dialogue translate call so Ollama never swaps models for this) -
        there are typically only a handful of signs per episode, nowhere near enough to justify
        the numbered-batch/parse machinery built for hundreds of dialogue lines. Best-effort:
        a sign whose translation call fails or comes back empty/foreign-scripted is simply
        skipped at render time (see create_netflix_style_ass), never blocks the export.

        Capped at Settings 'max_signs_per_file' (default 15) - confirmed necessary in practice
        (2026-07-17): an OP/ED credits sequence alone produced 44 detected "signs" (each staff
        name/role is its own short-lived text overlay) in just the first 2 minutes of a real
        episode, at 4-17s per Ollama call. Signs beyond the cap are left with no "translated"
        key at all, which create_netflix_style_ass already treats as "skip this one" - so
        capping here is enough on its own, no caller-side filtering needed."""
        if not signs:
            return signs
        cap = self.settings.get("max_signs_per_file", 15)
        to_translate = signs[:cap] if cap and len(signs) > cap else signs
        if cap and len(signs) > cap:
            self._log(
                f"⚠️ {file_label}: זוהו {len(signs)} שלטים - מתרגם רק את {cap} הראשונים "
                "(ניתן לשנות מגבלה זו בהגדרות) כדי למנוע זמן עיבוד ארוך מדי, כפי שקורה "
                "בפתיחים/סיומים עם קרדיטים מרובים."
            )
        for sign in to_translate:
            if self.cancel_requested:
                raise BatchCancelled("התהליך בוטל על ידי המשתמש")
            result = self._llm_call(self._SIGN_TRANSLATION_SYSTEM_PROMPT, sign["text"], "תרגום שלט (OCR)")
            sign["translated"] = result.strip() if result and not contains_foreign_script(result) else None
        translated_count = sum(1 for s in to_translate if s["translated"])
        self._log(f"{file_label}: תורגמו {translated_count} מתוך {len(to_translate)} שלטים שנשלחו לתרגום.")
        return signs

    def _translate_batch(self, texts, genre="default", on_progress=None, registry=None, vision_hints=None):
        """Translate many subtitle lines with as few round-trips as possible, in sequential
        OLLAMA_BATCH_SIZE-sized chunks. Deliberately SEQUENTIAL, not concurrent: each
        chunk's context is the ACTUAL preceding lines' translations (not just their source
        text) plus the running character/gender registry, both of which only exist once the
        previous chunk has actually completed - true context/gender consistency is a sequential
        dependency, there's no way to parallelize it away without giving up exactly the
        correctness this method exists for. Cached lines never touch the network. Any line a
        chunk's response doesn't return a clean numbered entry for falls back to translating
        just that line individually (see _parse_batch_response) - not the whole chunk, unless
        every line in it failed to parse. Each chunk's Stage-1 draft then optionally passes
        through a Stage-2 critic/editor
        call (_critic_edit_batch) and a local Hebrew fluency check (HebrewFluencyScorer) - both
        toggleable in Settings, both best-effort and never blocking. Every final line then still
        passes through looks_like_gender_mismatch as a last-line defense, firing one cheap
        _auto_correct_gender call only when it fires. on_progress(done_count, total_count), if
        given, fires after each chunk and after the cache-hit pass, so the UI can track progress
        at batch granularity. vision_hints, if given, is a dict mapping a texts index to a
        vision-model description of that moment's frame (see _run_vision_pass) - any such line
        always skips the cache (read AND write): TranslationCache's key is (genre, source text)
        alone, with no notion of "which frame's context produced this," so trusting a cache hit
        here could silently reuse a translation made under a different scene's gender context -
        the same class of staleness bug TRANSLATION_PROMPT_VERSION exists to prevent."""
        vision_hints = vision_hints or {}
        results = [None] * len(texts)
        pending_indices = []
        for i, text in enumerate(texts):
            if i in vision_hints:
                pending_indices.append(i)
                continue
            cached = TranslationCache.get(TranslationCache.make_key(genre, text))
            if cached and not contains_foreign_script(cached):
                results[i] = cached
            else:
                pending_indices.append(i)

        done = len(texts) - len(pending_indices)
        if on_progress:
            on_progress(done, len(texts))

        chunk_start = 0
        while chunk_start < len(pending_indices):
            if self.cancel_requested:
                raise BatchCancelled("התהליך בוטל על ידי המשתמש")
            engine_tag = self._current_engine_tag()
            chunk_indices = pending_indices[chunk_start:chunk_start + OLLAMA_BATCH_SIZE]
            chunk_start += OLLAMA_BATCH_SIZE
            chunk_texts = [texts[i] for i in chunk_indices]

            # Real context: the preceding lines' ACTUAL translations (already computed, since
            # we're sequential), not just their source text.
            context_start = max(0, chunk_indices[0] - TRANSLATION_CONTEXT_WINDOW)
            context_pairs = [
                (texts[i], results[i]) for i in range(context_start, chunk_indices[0])
                if results[i] and texts[i].strip()
            ]
            next_idx = chunk_indices[-1] + 1
            next_line = texts[next_idx] if next_idx < len(texts) and texts[next_idx].strip() else None
            # Remap global subtitle_lines indices to this chunk's local 1-based numbering, the
            # same numbering the "N) text" block above uses - see _build_batch_user_content.
            chunk_vision_hints = {
                local_i + 1: vision_hints[i]
                for local_i, i in enumerate(chunk_indices) if i in vision_hints
            }

            self._log(f"{engine_tag} מתרגם שורות {chunk_indices[0] + 1}-{chunk_indices[-1] + 1} מתוך {len(texts)}...")
            response = self._llm_call(
                self._build_system_prompt(genre, batch=True),
                self._build_batch_user_content(chunk_texts, context_pairs, next_line, registry, chunk_vision_hints),
                f"תרגום אצווה ({len(chunk_texts)} שורות)"
            )
            parsed, char_report = (
                self._parse_batch_response(response, len(chunk_texts)) if response
                else ([None] * len(chunk_texts), None)
            )
            if registry is not None and char_report:
                registry.update_from_report(char_report)

            # A batch reply can be partially malformed: most lines parse cleanly but one or two
            # don't (garbled numbering, a skipped index, an empty entry). Only the specific
            # missing slots need a one-line-at-a-time redo now, not the entire chunk - see
            # _parse_batch_response.
            missing = [j for j, t in enumerate(parsed) if not t]
            if missing:
                if len(missing) == len(chunk_texts):
                    self._log(
                        f"⚠️ פענוח תגובת האצווה נכשל או שלא הוחזרה אף שורה - "
                        f"חוזר לתרגום שורה-אחר-שורה עבור {len(chunk_texts)} שורות"
                    )
                else:
                    self._log(
                        f"⚠️ {len(missing)} מתוך {len(chunk_texts)} שורות באצווה לא התפענחו כראוי "
                        f"- משלים אותן בתרגום נפרד"
                    )
                for j in missing:
                    parsed[j] = self._translate_core(chunk_texts[j], genre)

            # A batch response can parse cleanly (right count, right numbering) and STILL be
            # wrong: the model sometimes echoes the source language back for one specific
            # line instead of translating it. Re-translate just that line in isolation
            # (with its own retry-then-skip logic) rather than accepting Chinese/Japanese/
            # Korean text into the final subtitle. Caching now happens once, at the end of
            # this chunk (below), after the critic/fluency passes have had a chance to
            # improve on this Stage-1 draft - not here anymore, so the cache never freezes in
            # a pre-critic result. Lines just filled in above by _translate_core are already
            # vetted against foreign script internally, so re-checking them here is a no-op.
            for j, (i, translated) in enumerate(zip(chunk_indices, parsed)):
                if contains_foreign_script(translated):
                    self._log("⚠️ שורה בתוך אצווה חזרה עם טקסט לא-עברי - מתרגם אותה בנפרד")
                    parsed[j] = self._translate_core(texts[i], genre)

            # Stage 2 of the dual-stage ensemble: same model, dedicated proofreading-only prompt
            # (see _critic_edit_batch) - toggleable, and best-effort (keeps the Stage-1 draft
            # untouched on any failure).
            if self.settings.get("enable_critic_stage", False):
                chunk_source_texts = [texts[i] for i in chunk_indices]
                edited = self._critic_edit_batch(chunk_source_texts, parsed, genre)
                if edited is not None:
                    parsed = edited

            # Last-line defense: catch the "הוא לא קיבלה"-style gender mismatch even if it slid
            # through the batch/fallback/critic paths above, whatever their source.
            for j, translated in enumerate(parsed):
                if translated and looks_like_gender_mismatch(translated):
                    self._log("⚠️ אפשרות לאי-התאמה מגדרית זוהתה - שולח לתיקון אוטומטי")
                    corrected = self._auto_correct_gender(translated)
                    if not contains_foreign_script(corrected):
                        parsed[j] = corrected

            # Local Hebrew fluency check (dictaBERT pseudo-perplexity, see HebrewFluencyScorer) -
            # an independent signal from either Ollama stage above. Fires at most one bounded
            # re-translation attempt per line; keeps the existing text if that retry doesn't
            # actually score better or fails outright.
            if self.settings.get("enable_fluency_check", True):
                scorer = get_hebrew_fluency_scorer()
                for j, (i, translated) in enumerate(zip(chunk_indices, parsed)):
                    if translated and scorer.looks_unnatural(translated):
                        self._log("⚠️ בדיקת שטף עברית סימנה ניסוח לא טבעי - מנסח מחדש")
                        retried = self._fluency_retry(texts[i], genre)
                        if retried and not contains_foreign_script(retried) and not scorer.looks_unnatural(retried):
                            parsed[j] = retried

            for j, (i, translated) in enumerate(zip(chunk_indices, parsed)):
                if translated and not contains_foreign_script(translated) and i not in vision_hints:
                    TranslationCache.set(TranslationCache.make_key(genre, texts[i]), translated)
                results[i] = translated

            done += len(chunk_indices)
            if on_progress:
                on_progress(done, len(texts))

        return results

    def setup_tray_icon(self):
        try:
            # In a real build, 'icon.png' should be in the datas of the .spec file
            image = Image.open(resource_path("icon.png"))
        except FileNotFoundError:
            # Fallback icon generation
            image = Image.new('RGBA', (64, 64), (0, 0, 0, 0))
            draw = ImageDraw.Draw(image)
            draw.rounded_rectangle((4, 4, 60, 60), radius=10, fill="#0F1015")
            try:
                font = ImageFont.truetype("arialbd.ttf", 36)
            except IOError:
                font = ImageFont.load_default()
            draw.text((18, 12), "AT", font=font, fill="#00A8FF")

        menu = (item('Show', self.show_window, default=True), item('Exit', self.quit_window))
        
        try:
            self.tray_icon = icon('AnimeTranslatorPro', image, "AnimeTranslatorPro", menu)
            threading.Thread(target=self.tray_icon.run, daemon=True).start()
        except Exception as e:
            logging.error(f"Failed to create tray icon: {e}")

    def show_window(self):
        self.deiconify()
        self.lift()
        self.focus_force()

    def quit_window(self):
        if self.is_processing:
            if not messagebox.askyesno("Confirm Exit", "A translation is in progress. Are you sure you want to exit?", icon='warning'):
                return
        if self.tray_icon:
            self.tray_icon.stop()
        self.destroy()


def validate_dependencies():
    """Self-healing environment check: log precisely what's missing instead of crashing
    with a raw traceback. Returns a list of human-readable problem strings (empty if clean)."""
    problems = []
    for module_name in ("torch", "ctranslate2", "faster_whisper", "customtkinter", "psutil", "ass", "requests"):
        try:
            __import__(module_name)
        except Exception as e:
            msg = f"Missing/broken dependency: {module_name} ({e})"
            logging.error(msg)
            problems.append(msg)
    if not os.path.exists(FFMPEG_PATH):
        msg = f"Missing: FFmpeg not found at {FFMPEG_PATH}"
        logging.error(msg)
        problems.append(msg)
    return problems


if __name__ == "__main__":
    ConsoleGuard.install()
    dependency_problems = validate_dependencies()
    startup_hw_profile = HardwareProfile.detect()

    try:
        with open(SESSION_LOG_FILE, "a", encoding="utf-8") as f:
            ts = datetime.now().strftime('%Y-%m-%d %H:%M:%S')
            for p in dependency_problems:
                f.write(f"[{ts}] ⚠️ {p}\n")
            f.write(
                f"[{ts}] הפעלה: GPU={'כן' if startup_hw_profile['cuda_available'] else 'לא'} "
                f"({startup_hw_profile.get('gpu_name') or 'לא זוהה'})\n"
            )
    except Exception:
        pass

    if not startup_hw_profile["cuda_available"]:
        # Cross-hardware compatibility: no CUDA GPU is no longer a hard stop - log it and
        # start in CPU mode instead. HardwareProfile.whisper_backend/select_whisper_model
        # already know how to pick a CPU-appropriate device and model size from here on.
        logging.warning("No CUDA-capable GPU detected - starting in CPU mode (slower transcription).")

    app = AnimeTranslatorApp(hw_profile=startup_hw_profile)

    # Closes the PyInstaller bootloader's native splash screen (see Splash() in app.spec) now
    # that the real window is fully built and painted. Only exists when frozen - running via
    # `python app.py` (e.g. run.bat) has no bootloader/splash at all, so this is a no-op there.
    if getattr(sys, "frozen", False):
        try:
            app.update()
            import pyi_splash
            pyi_splash.close()
        except Exception as e:
            logging.warning(f"Failed to close splash screen: {e}")

    app.mainloop()

