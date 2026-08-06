"""Standalone free-text command panel (/ghost, /devil, /tldr, etc.) - entirely independent of
the SRT batch-translation pipeline; see text_utility.py for the underlying Ollama call."""
import threading
import logging
import customtkinter as ctk

from theme import Theme
from text_utility import TEXT_UTILITY_COMMAND_LABELS_HE, extract_inline_command, run_text_utility_command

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
