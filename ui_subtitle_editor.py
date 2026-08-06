"""Manual Review Mode's full interactive subtitle editor: a scrollable table of every line in
the file (time/source/Hebrew translation) backed by a real VlcVideoPlayer with seeking, plus an
AI-flagging side panel for quick triage of suspicious lines in a long episode.
"""
import os
import logging
import tkinter as tk
from tkinter import ttk
import customtkinter as ctk

from theme import Theme
from rtl_text import fix_rtl_word_order, shape_for_treeview_column, force_rtl_base_direction
from ui_vlc_player import VlcVideoPlayer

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
