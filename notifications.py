"""Desktop notification helpers: completion chime and a Windows toast balloon (run out-of-
process via PowerShell - see show_toast's docstring for why win10toast was dropped)."""
import logging
import subprocess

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
