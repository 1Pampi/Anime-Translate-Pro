"""Translation-quality signals and helpers: per-file character/gender tracking, gender-agreement
and foreign-script detection, tag/address-term text cleanup, rate/ETA formatting, and the local
Hebrew fluency judge (dictaBERT pseudo-perplexity).
"""
import re
import logging

from config import resource_path

class CharacterRegistry:
    """Tracks character names -> detected Hebrew gender (זכר/נקבה) across a single file's
    translation run. Ollama reports newly-identified characters at the end of each batch (a
    trailing 'דמויות: name=gender; ...' line - see _parse_batch_response), and this merges them
    into a running registry that gets fed back as context on every LATER batch (see
    _build_batch_user_content). This is what keeps a character's gender consistent for the rest
    of the episode instead of the model re-guessing blind, independently, batch by batch."""

    _ENTRY_RE = re.compile(r'([^=;,\n]+?)\s*=\s*(זכר|נקבה)')

    def __init__(self, genders=None):
        self._genders = dict(genders) if genders else {}

    def update_from_report(self, report_text):
        if not report_text:
            return
        for name, gender in self._ENTRY_RE.findall(report_text):
            name = name.strip()
            if name:
                self._genders[name] = gender

    def as_context_text(self):
        if not self._genders:
            return None
        return "; ".join(f"{name}={gender}" for name, gender in self._genders.items())

    def to_dict(self):
        return dict(self._genders)

# Heuristic, not a full Hebrew parser: flags the single most common and clearest gender-
# agreement mistake a local model makes - a masculine 3rd-person pronoun (הוא/הם) immediately
# followed by a verb carrying a FEMININE suffix (past tense "-ה", present/participle "-ת"), e.g.
# "הוא לא קיבלה". Short words are excluded (\S{3,}) to skip common non-verb ה/ת-final words
# (זה, לה, את...) that would otherwise false-positive. A false positive here only costs one
# cheap extra Ollama call (see _auto_correct_gender) that returns the line unchanged if it was
# already correct - so a heuristic that over-triggers slightly is safe, not just tolerated.
_GENDER_MISMATCH_RE = re.compile(r'\b(?:הוא|הם)\b(?:\s+לא)?\s+\S{3,}[הת]\b')


def looks_like_gender_mismatch(hebrew_text):
    return bool(_GENDER_MISMATCH_RE.search(hebrew_text))

# Matches HTML-style (<i>, <b>, <font face=... size=... color=...>) or ASS override
# ({\i1}, {\an7}, {\c&H...&}) tags ANYWHERE in a subtitle line, not just at its edges - FFmpeg's
# own ASS-to-SRT conversion (used by the embedded-subtitle fast path) re-encodes the source
# ASS's inline font/size/color styling as exactly this kind of pseudo-HTML. Earlier this app
# peeled off only LEADING/TRAILING tag runs and reattached them verbatim after translation, on
# the assumption every player/libass would render them - in practice neither does: libass has no
# idea what a bare <font face="..."> tag means (ASS wants {\...} override codes), and most SRT
# players don't support the face=/size= attributes FFmpeg emits, so the tags surfaced as literal
# garbage text over the video instead of real styling. The app already applies one deliberate,
# uniform "Netflix style" (see create_netflix_style_ass/SUBTITLE_COLOR_HEX) to every line, so
# per-line source styling was never going to be honored anyway - stripping it outright, wherever
# it appears, is simpler and actually fixes what the user sees.
_ANY_TAG_RE = re.compile(r'<[^>]+>|\{\\[^}]*\}')


def strip_all_tags(text):
    """Remove every HTML-style/ASS-override tag from text and collapse the whitespace left
    behind, so the app's own uniform subtitle style is never fought by decorative markup from
    the source track."""
    return re.sub(r'\s+', ' ', _ANY_TAG_RE.sub('', text)).strip()

# Closed set of Japanese-honorific-derived family address terms that English fansub tracks
# commonly carry through untranslated or loosely rendered (Onii-chan/Aniki -> "Big Brother",
# Onee-chan -> "Big Sister", etc.), plus the exact dialectal/toddler-speech spelling ("Big
# Bwudder") confirmed in a real episode's source track. Pre-substituted with the already-correct
# Hebrew term wrapped in square brackets - the SAME "preserve exactly, don't touch" convention
# _HARDENING_RULES_HE already teaches the model for ASS/HTML tags - rather than trusting the
# translation model's own judgment call on every occurrence. Added 2026-07-17 after live-testing
# showed the grammar-rule prompt instruction alone (see _GRAMMAR_RULES_HE rule 5) was still
# unreliable on a genuinely weak local model: on the same 4 real test lines, "Onee-chan" still
# came back as a garbled invented word instead of "אחותי", and "Big Brother" as "אב גדול" (a
# wrong relation - father instead of brother) even with the explicit rule in place. A closed,
# deterministic substitution for this specific known-term class is far more reliable than
# hoping an 8B-parameter model gets a nuanced address-term mapping right every single time.
_ADDRESS_TERM_RE_MAP = [
    (re.compile(r'\bBig\s+Bwudder\b', re.IGNORECASE), "אח גדול"),
    (re.compile(r'\bBig\s+Brother\b', re.IGNORECASE), "אח גדול"),
    (re.compile(r'\bBig\s+Bro\b', re.IGNORECASE), "אח גדול"),
    (re.compile(r'\bOnii-?chan\b', re.IGNORECASE), "אח גדול"),
    (re.compile(r'\bOnii-?san\b', re.IGNORECASE), "אח גדול"),
    (re.compile(r'\bAniki\b', re.IGNORECASE), "אח גדול"),
    (re.compile(r'\bBig\s+Sister\b', re.IGNORECASE), "אחותי"),
    (re.compile(r'\bBig\s+Sis\b', re.IGNORECASE), "אחותי"),
    (re.compile(r'\bOnee-?chan\b', re.IGNORECASE), "אחותי"),
    (re.compile(r'\bOnee-?san\b', re.IGNORECASE), "אחותי"),
]


def mark_known_address_terms(text):
    """Pre-substitutes known family address terms (see _ADDRESS_TERM_RE_MAP) with their
    already-correct Hebrew form, wrapped in square brackets so _build_system_prompt can tell
    the model to keep the content and drop only the brackets - see the instruction added
    alongside the existing tag-preservation rule in _HARDENING_RULES_HE."""
    for pattern, hebrew in _ADDRESS_TERM_RE_MAP:
        text = pattern.sub(f"[{hebrew}]", text)
    return text


def format_rate_eta_suffix(lines_per_min, done, total):
    """Pure formatting/math for the translation-phase status line's rate+ETA suffix - split out
    from _on_translate_progress's closure (see _process_single_file) specifically so this part
    (the actual calculation, the part most likely to have an off-by-one/rounding bug) is
    unit-testable on its own, separate from the closure's stateful timing/throttle bookkeeping
    which needs a live run to exercise. Returns "" (no suffix) if there's no rate yet - callers
    should append the result directly to their existing status string."""
    if not lines_per_min or lines_per_min <= 0:
        return ""
    suffix = f" | {lines_per_min:.0f} שורות/דקה"
    remaining = max(0, total - done)
    if remaining > 0:
        eta_minutes = remaining / lines_per_min
        eta_text = "פחות מדקה" if eta_minutes < 1 else f"כ-{round(eta_minutes)} דק'"
        suffix += f" | נותרו {eta_text}"
    return suffix


# Common CJK ranges (Chinese Han ideographs 一-鿿, Hiragana/Katakana ぀-ヿ, Hangul 가-힯), plus
# Cyrillic (Ѐ-ӿ) and Arabic (؀-ۿ), plus a bare underscore - if translated Hebrew subtitle text
# still contains any of these, the "translation" is not actually translated (the model echoed
# the source language back, or hallucinated a stray word/token in full or mixed in with real
# Hebrew) and must never reach the final subtitle file. Cyrillic/Arabic were originally missing
# here (only wired into the separate soft flag_suspicious_translation heuristic below, which
# merely flags a line for human review instead of blocking it) - confirmed in real use as the
# exact reason a garbled Cyrillic word (rendered with Latin-lookalike glyphs, e.g. "cerogHя")
# slipped past every retry/cache guard in _translate_core/_translate_batch and shipped straight
# into a translated line. The underscore was added the same way for the same reason (2026-07-17):
# a leaked internal-looking fragment ("SR_", "_SR") shipped into a real subtitle ("אייל ו-SR_התר")
# because it was short enough (2 letters before the underscore) to slip past
# flag_suspicious_translation's separate 3+-letter Latin-word heuristic, which only flags for
# Manual Review anyway rather than blocking. A bare underscore never appears in legitimate
# Hebrew or English dialogue, so this is safe to treat as a hard signal, not just a soft flag -
# and every existing call site already gating on contains_foreign_script inherits the fix for
# free, with nothing else to change (the same precedent as the Cyrillic/Arabic addition above).
_FOREIGN_SCRIPT_RE = re.compile('[一-鿿぀-ヿ가-힯Ѐ-ӿ؀-ۿ]|_')

# This deny-list alone (specific bad Unicode blocks) has a real blind spot: a result written
# ENTIRELY in Latin letters - either a leftover English echo, or (confirmed live 2026-07-17
# via a validation run against a real anime clip) a phonetic transliteration spelled out in
# Latin letters instead of actual Hebrew script, e.g. "chein she-' Hokama yotzei, Kurena irá
# alaḥar..." - contains none of the blocked ranges above and sailed straight through as a
# "clean" translation. _HEBREW_RE/_LEFTOVER_LATIN_WORD_RE below add a POSITIVE check: a result
# is also rejected if it has real Latin-alphabet content (2+ words of 3+ letters, or one 6+
# letter word - the same threshold flag_suspicious_translation already used as a soft signal)
# AND contains no Hebrew letters at all. Deliberately conservative: a line that's mostly Hebrew
# with one embedded English name/acronym still passes here (that partial case is what the softer
# flag_suspicious_translation, below, is for) - only a translation with ZERO Hebrew content is
# hard-rejected, to avoid false-positive retry loops on otherwise-good lines.
_HEBREW_RE = re.compile('[א-ת]')
_LEFTOVER_LATIN_WORD_RE = re.compile(r'[A-Za-z]{3,}')


def contains_foreign_script(text):
    if _FOREIGN_SCRIPT_RE.search(text):
        return True
    if not _HEBREW_RE.search(text):
        latin_words = _LEFTOVER_LATIN_WORD_RE.findall(text)
        if len(latin_words) >= 2 or any(len(w) >= 6 for w in latin_words):
            return True
    return False


# Manual Review Mode (see AnimeTranslatorApp._run_manual_review): a SOFT quality flag that marks
# a translated line for human review instead of discarding it outright the way
# contains_foreign_script does. Cyrillic/Arabic are now also covered by _FOREIGN_SCRIPT_RE itself
# (so contains_foreign_script alone rejects/retries them too) - kept as an explicit first check
# here as well since it's cheap and self-documenting; the real added value of this function is
# flagging a leftover untranslated English word/phrase MIXED INTO an otherwise-real-Hebrew line -
# the partial-contamination case contains_foreign_script deliberately leaves alone (see its
# comment above) since hard-rejecting it would risk retry loops on lines that are mostly fine.
_CYRILLIC_RE = re.compile('[Ѐ-ӿ]')
_ARABIC_RE = re.compile('[؀-ۿ]')


def flag_suspicious_translation(hebrew_text):
    """True if a translated line looks like it needs a human's eyes before it ships - either a
    non-Hebrew script leaked into it, or it contains stray Latin words that read as "the model
    didn't actually translate this" rather than an intentional short loanword/acronym/name kept
    in its original script (a single short token like "OK" or a character's Latin-script name is
    common and NOT itself suspicious)."""
    if not hebrew_text:
        return False
    if _CYRILLIC_RE.search(hebrew_text) or _ARABIC_RE.search(hebrew_text):
        return True
    if contains_foreign_script(hebrew_text):
        return True
    latin_words = _LEFTOVER_LATIN_WORD_RE.findall(hebrew_text)
    return len(latin_words) >= 2 or any(len(w) >= 6 for w in latin_words)

# dictaBERT (dicta-il/dictabert, MIT) rather than the older heBERT - a plain Hebrew BERT-base
# masked-language-model, bundled locally under models/dictabert/ (see app.spec) so this never
# needs internet access at runtime. IMPORTANT what this actually is: a fluency/plausibility
# JUDGE, not a grammar corrector - a real Hebrew sentence gets high average per-token probability
# under the MLM when each token is masked and predicted from its context (pseudo-log-likelihood,
# Salazar et al. 2020); garbled/word-salad output does not. This is one more independent signal
# alongside contains_foreign_script/looks_like_gender_mismatch, used to trigger a single bounded
# re-translation attempt (see AnimeTranslatorApp._fluency_retry) - never the sole gate on a line,
# and it never blocks or fails the batch if the model can't load for any reason.
class HebrewFluencyScorer:
    MODEL_DIR = "models/dictabert"
    MAX_TOKENS_SCORED = 40  # caps worst-case per-line latency on unusually long lines
    # Calibrated against a small hand-built sample (2026-07-17): natural Hebrew sentences scored
    # -0.8 to -1.2, a natural sentence built around an unusual transliterated character name
    # scored -5.6 (rare proper nouns cost the model real probability mass even in otherwise fine
    # Hebrew), and deliberately broken word-salad sentences scored -8.8 to -9.0. -7.0 sits below
    # the name-heavy natural example (so character names alone won't trigger a spurious retry)
    # while still comfortably catching genuine word-salad. This is a small sample, not a proper
    # validation set - watch SESSION_LOG_FILE for "בדיקת שטף" entries to see real-world scores and
    # tighten this further once more data comes in.
    UNNATURAL_LOGPROB_THRESHOLD = -7.0

    def __init__(self):
        self._tokenizer = None
        self._model = None
        self._device = None
        self._load_failed = False

    def _ensure_loaded(self):
        if self._model is not None or self._load_failed:
            return
        try:
            import torch
            from transformers import AutoTokenizer, AutoModelForMaskedLM
            model_path = resource_path(self.MODEL_DIR)
            self._device = "cuda" if torch.cuda.is_available() else "cpu"
            self._tokenizer = AutoTokenizer.from_pretrained(model_path)
            self._model = AutoModelForMaskedLM.from_pretrained(model_path).to(self._device).eval()
            if self._device == "cpu":
                # Dynamic INT8 quantization of the Linear layers - a standard, well-established
                # technique for BERT-sized models specifically (unlike CUDA, where PyTorch's
                # native dynamic-quantized kernels run on the CPU backend only and would gain
                # nothing). This matters most exactly for the non-NVIDIA machines this CPU branch
                # already targets: meaningfully faster per-line scoring with the accuracy cost a
                # non-issue here, since this is a coarse plausibility check, not the translation
                # itself.
                self._model = torch.quantization.quantize_dynamic(
                    self._model, {torch.nn.Linear}, dtype=torch.qint8
                )
                logging.info("Hebrew fluency scorer (dictaBERT) loaded on cpu, INT8-quantized")
            else:
                logging.info(f"Hebrew fluency scorer (dictaBERT) loaded on {self._device}")
        except Exception:
            logging.exception("Failed to load Hebrew fluency scorer - fluency checks disabled for this session")
            self._load_failed = True

    def looks_unnatural(self, hebrew_text):
        """Best-effort only: any failure (model not loaded, tokenizer error, OOM, ...) just
        returns False (i.e. "assume it's fine") rather than ever raising into the caller."""
        if not hebrew_text or not hebrew_text.strip():
            return False
        self._ensure_loaded()
        if self._model is None:
            return False
        try:
            import torch
            encoded = self._tokenizer(hebrew_text, return_tensors="pt", truncation=True, max_length=64)
            input_ids = encoded["input_ids"][0]
            attention_mask = encoded["attention_mask"].to(self._device)
            special_ids = set(self._tokenizer.all_special_ids)
            real_positions = [p for p in range(len(input_ids)) if input_ids[p].item() not in special_ids]
            if len(real_positions) < 3:
                return False  # too short a line to judge meaningfully either way
            if len(real_positions) > self.MAX_TOKENS_SCORED:
                real_positions = real_positions[:self.MAX_TOKENS_SCORED]

            log_probs = []
            with torch.no_grad():
                for pos in real_positions:
                    masked = input_ids.clone()
                    true_token = masked[pos].item()
                    masked[pos] = self._tokenizer.mask_token_id
                    logits = self._model(
                        input_ids=masked.unsqueeze(0).to(self._device),
                        attention_mask=attention_mask
                    ).logits[0, pos]
                    log_probs.append(torch.log_softmax(logits, dim=-1)[true_token].item())

            avg_logp = sum(log_probs) / len(log_probs)
            logging.debug(f"בדיקת שטף עברית: avg_logp={avg_logp:.2f} עבור: {hebrew_text!r}")
            return avg_logp < self.UNNATURAL_LOGPROB_THRESHOLD
        except Exception:
            logging.exception("Fluency scoring failed for one line - skipping the check for this line")
            return False

_hebrew_fluency_scorer = None


def get_hebrew_fluency_scorer():
    """Process-wide lazy singleton - the underlying BERT model is loaded once (on first actual
    use, not at import time) and reused for every line, instead of reloading it per call."""
    global _hebrew_fluency_scorer
    if _hebrew_fluency_scorer is None:
        _hebrew_fluency_scorer = HebrewFluencyScorer()
    return _hebrew_fluency_scorer
