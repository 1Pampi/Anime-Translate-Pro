"""SRT/ASS subtitle file handling: on-screen line wrapping, the bundled-Hebrew-font resolver,
the Netflix-style ASS subtitle builder, and SRT parsing."""
import os
import sys
import re
import shutil
import subprocess
import logging
from datetime import timedelta

from config import FONTS_DIR, FFMPEG_PATH
from rtl_text import force_rtl_base_direction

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



SUBTITLE_CODEC_EXTRACTABLE = {"ass", "ssa", "subrip", "mov_text", "webvtt"}

def pick_extractable_subtitle_stream(streams, preferred_lang="eng"):
    """Prefer a text-based track in preferred_lang; fall back to any other text-based
    track. Returns None if the container has no extractable (non-bitmap) subtitle track."""
    text_streams = [s for s in streams if s["codec"] in SUBTITLE_CODEC_EXTRACTABLE]
    for s in text_streams:
        if s["lang"] == preferred_lang:
            return s
    return text_streams[0] if text_streams else None

_SRT_BLOCK_RE = re.compile(
    r'\d+\s*\r?\n(\d{2}:\d{2}:\d{2},\d{3})\s*-->\s*(\d{2}:\d{2}:\d{2},\d{3})\r?\n(.*?)(?=\r?\n\r?\n|\Z)',
    re.DOTALL
)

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
