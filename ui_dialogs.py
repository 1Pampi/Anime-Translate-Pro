"""Standalone modal/informational dialogs: legal disclaimer, missing-FFmpeg warning, batch
completion summary, a lightweight output-preview player, the thermal-cooldown popup, and the
first-run welcome/setup guide.
"""
import os
import logging
import customtkinter as ctk

from config import BASE_DIR, VIDEO_EXTENSIONS, get_app_logo_image
from theme import Theme
from ui_vlc_player import VlcVideoPlayer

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

