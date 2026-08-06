"""Hebrew/RTL text-rendering fixes for Tk/customtkinter widgets, plus the raster (PIL) and
Treeview-specific shaping helpers that build on top of the same word-order fix.

Importing this module has a side effect: it monkey-patches CTkLabel/CTkButton/CTkCheckBox/
CTkRadioButton/CTkTextbox at import time (see _patch_ctk_widgets_for_rtl call at the bottom) so
every widget in the app gets correct Hebrew word order for free. Must be imported before any of
those widgets are constructed - app.py imports it early for exactly this reason.
"""
import re
import logging
import customtkinter as ctk

try:
    from bidi.algorithm import get_display
    import arabic_reshaper
    RTL_SHAPING_AVAILABLE = True
except Exception:
    get_display = None
    arabic_reshaper = None
    RTL_SHAPING_AVAILABLE = False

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
