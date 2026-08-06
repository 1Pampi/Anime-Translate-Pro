"""Process-wide crash safety net: uncaught-exception hooks (main thread + background threads),
a rate-limited "something went wrong" dialog, and a Windows console-control-event guard.

Installed as a side effect of importing this module (sys.excepthook/threading.excepthook are
set at the bottom) - app.py imports it early, before any thread is started.
"""
import sys
import time
import logging
import threading
from tkinter import messagebox

from config import LOG_FILE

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
