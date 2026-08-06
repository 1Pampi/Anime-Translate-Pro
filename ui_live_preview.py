"""Live subtitle style preview shown in the main window - renders a mock Hebrew subtitle line
with the exact font/outline/position that will be burned into the real export."""
import os
import customtkinter as ctk
from PIL import Image, ImageDraw, ImageFont, ImageTk

from config import FONTS_DIR, SUBTITLE_POS_Y_PERCENT, SUBTITLE_COLOR_HEX
from theme import Theme
from rtl_text import shape_rtl_for_raster
from subtitle_processing import PREFERRED_HEBREW_FONTS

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
