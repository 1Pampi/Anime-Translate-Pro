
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
# Local application modules (2026-07-27 refactor - see each module's own docstring)
# --------------------------
import error_handling  # installs sys.excepthook/threading.excepthook as an import side effect
from error_handling import ConsoleGuard
from config import (
    BASE_DIR, APP_DATA_DIR, APP_VERSION, VIDEO_EXTENSIONS, LOG_FILE, SESSION_LOG_FILE,
    HISTORY_FILE, TRANSLATION_CACHE_DB, STATE_FILE, CHECKPOINTS_DIR, FFMPEG_PATH, FONTS_DIR,
    VLC_DIR, resource_path, get_app_logo_image, vlc, VLC_AVAILABLE,
    OLLAMA_URL, OLLAMA_CHAT_URL, OLLAMA_TIMEOUT_SECONDS, OLLAMA_MAX_RETRIES,
    OLLAMA_RETRY_DELAY_SECONDS, OLLAMA_CIRCUIT_BREAKER_THRESHOLD, OLLAMA_BATCH_SIZE,
    TRANSLATION_PROMPT_VERSION, TRANSLATION_CONTEXT_WINDOW, ETA_EMA_ALPHA,
    QUICK_TEST_CLIP_SECONDS, FFMPEG_TIMEOUT_SECONDS, VISION_FRAME_EXTRACT_TIMEOUT_SECONDS,
    VISION_TIMEOUT_SECONDS, VISION_HINT_VALIDITY_SECONDS, _AMBIGUOUS_PRONOUN_RE,
    OCR_SCAN_INTERVAL_SECONDS, OCR_CONFIDENCE_THRESHOLD, OCR_MIN_TEXT_LENGTH,
    OCR_POSITION_DRIFT_TOLERANCE_PX, OCR_MIN_PERSISTENCE_SAMPLES, SUBTITLE_POS_Y_PERCENT,
    SUBTITLE_COLOR_HEX, PIPELINE_STAGES,
)
from theme import Theme
from rtl_text import (
    RTL_SHAPING_AVAILABLE, fix_rtl_word_order, shape_for_treeview_column,
    force_rtl_base_direction, rtl_mirror_indicator,
)
from settings import Settings, BatchCancelled
from hardware import (
    ThermalMonitor, HardwareProfile, SleepGuard, WHISPER_MODEL_ORDER,
    LAPTOP_BATTERY_MAX_MODEL, WHISPER_MODEL_DISPLAY_HE, WHISPER_MODEL_REQUIREMENTS,
    CPU_AUTO_TUNE_MODEL,
)
from translation_cache import TranslationCache
from translation_quality import (
    CharacterRegistry, looks_like_gender_mismatch, strip_all_tags, mark_known_address_terms,
    format_rate_eta_suffix, contains_foreign_script, flag_suspicious_translation,
    get_hebrew_fluency_scorer,
)
from subtitle_processing import (
    split_long_line, create_netflix_style_ass, parse_srt_file,
    pick_extractable_subtitle_stream, ensure_hebrew_font_dir, PREFERRED_HEBREW_FONTS,
)
from ffmpeg_utils import probe_subtitle_streams, probe_video_duration_seconds
from file_utils import (
    check_disk_space, check_ollama_reachable, check_ollama_model_installed,
    check_write_permission, check_file_lock, sanitize_filename_component, verify_output_file,
    load_transcript_checkpoint, save_transcript_checkpoint, clear_transcript_checkpoint,
    cleanup_stale_temp_files, detect_stale_processes, detect_genre_from_filename,
    GENRE_KEYWORDS, GENRE_DISPLAY_HE, GENRE_STYLE_HE,
)
from notifications import play_completion_chime, show_toast
from text_utility import extract_inline_command, run_text_utility_command
from ui_dialogs import (
    DisclaimerModal, FFmpegMissingModal, CompletionDialog, OutputPreviewDialog,
    CooldownDialog, WelcomeModal,
)
from ui_vlc_player import VlcVideoPlayer
from ui_subtitle_editor import SubtitleEditorDialog
from ui_live_preview import LivePreviewFrame
from ui_text_panel import TextUtilityPanel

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
        error_handling._show_crash_dialog("Tkinter callback", val)

    def __init__(self, hw_profile=None):
        super().__init__()
        error_handling._APP_INSTANCE = self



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

