"""Embedded video+audio playback widget for the Subtitle Editor and output-preview dialogs,
backed by python-vlc with a Win32 SetParent-based embedding fallback for when libvlc's own
set_hwnd() pops out a separate top-level window instead of embedding into the given frame.
"""
import os
import time
import logging
import tkinter as tk
import customtkinter as ctk

from config import vlc, VLC_AVAILABLE, WIN32_AVAILABLE, win32gui, win32con, win32process
from theme import Theme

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




def _format_ms_clock(ms):
    """Format a millisecond position (VlcVideoPlayer's playback clock) as 'MM:SS'."""
    total_seconds = max(0, int(ms / 1000))
    return f"{total_seconds // 60:02d}:{total_seconds % 60:02d}"
