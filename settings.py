"""Persisted user settings (history.json) and the batch-cancellation signal exception."""
import os
import json
import logging

from config import HISTORY_FILE

class BatchCancelled(Exception):
    """Raised to unwind out of a single-file translation when the user cancels the batch."""
    pass


class Settings:
    DEFAULTS = {
        "device": "cuda",
        "model": "gemma2:9b",  # sole supported translation model since 2026-07-18. deepseek-r1:8b
                               # (the previous default) was confirmed in practice to be unreliable
                               # for Hebrew output on this pipeline - frequent Chinese/Russian token
                               # leakage into the Hebrew translation, occasional empty responses,
                               # and - since it's a reasoning model that emits <think> blocks - it
                               # could trigger a real Ollama-side crash ("model produced output
                               # that does not match the expected peg-native format", HTTP 500)
                               # under this app's system-prompt-heavy translation calls. gemma2:9b
                               # is not a reasoning model (no <think> blocks) and produced clean,
                               # correct Hebrew translations in direct testing against the same
                               # prompts. Removed from the model dropdown entirely (see
                               # SettingsFrame's model_card) rather than merely re-defaulted, so a
                               # stray click can't silently regress translation quality/stability.
        "output_mode": "next_to_video",
        "output_folder": "",
        "subtitle_pos": 80,
        "first_launch": True,
        "disclaimer_accepted": False,
        "manual_review_enabled": False,
        "enable_critic_stage": False,  # dual-stage ensemble: same Ollama model re-run with a
                                       # dedicated proofreading-only prompt after Stage-1 translates.
                                       # Off by default since 2026-07-17: the critic stage sends the
                                       # largest/most complex prompts this app makes, and they were
                                       # disproportionately responsible for triggering a peg-parser
                                       # crash bug in Ollama's own <think> handling (see
                                       # common_chat_peg_parse in Ollama's server log) that caused
                                       # HTTP 500s and, in sustained runs, full request hangs.
        "enable_fluency_check": True,  # local dictaBERT pseudo-perplexity pass flagging unnatural
                                       # Hebrew phrasing for one bounded auto-retry
        "vision_model": "qwen2.5vl:7b",  # local vision model for the gender-context pass, see
                                          # VISION_HINT_VALIDITY_SECONDS
        "enable_vision_context": False,  # staged frame-analysis pass feeding soft gender hints
                                        # into the translation prompt, see _run_vision_pass. Off
                                        # by default since 2026-07-26 (user report): a real
                                        # 653-line/86-checkpoint episode spent ~8 of its ~22 total
                                        # processing minutes here alone - the single biggest time
                                        # cost in the whole pipeline, for a SUPPLEMENTARY gender
                                        # signal (the text-only grammar/gender-agreement checks in
                                        # _translate_batch - looks_like_gender_mismatch,
                                        # HebrewFluencyScorer - run regardless and are what
                                        # actually keeps Hebrew output correct). Still available
                                        # as a toggle in Settings for anyone who wants the extra
                                        # accuracy and can spare the time.
        "enable_sign_translation": False,  # EasyOCR sign/on-screen-text detection + translation
                                           # pass, see _run_sign_ocr_pass. Off by default: unlike
                                           # the vision pass, this adds real, multi-minute time to
                                           # a full episode (see OCR_SCAN_INTERVAL_SECONDS) and
                                           # only affects the Netflix-style hardsub export mode.
        "max_signs_per_file": 15,  # hard cap on how many detected signs actually get an Ollama
                                    # translation call, see _translate_sign_texts. Confirmed
                                    # necessary in practice (2026-07-17): an OP/ED credits
                                    # sequence alone produced 44 individually-detected "signs"
                                    # (each staff name/role is its own short-lived text overlay)
                                    # in just the first 2 minutes of a real episode, at ~4-17s
                                    # per Ollama call - over 5 minutes spent translating credits
                                    # nobody wants translated as if they were in-story signs.
    }

    @staticmethod
    def load():
        if not os.path.exists(HISTORY_FILE):
            return Settings.DEFAULTS.copy()
        try:
            with open(HISTORY_FILE, "r", encoding="utf-8") as f:
                saved = json.load(f)
                return {**Settings.DEFAULTS, **saved}
        except Exception as e:
            logging.error(f"Failed to load settings: {e}")
            return Settings.DEFAULTS.copy()

    @staticmethod
    def save(settings):
        try:
            with open(HISTORY_FILE, "w", encoding="utf-8") as f:
                json.dump(settings, f, ensure_ascii=False, indent=2)
        except Exception as e:
            logging.error(f"Failed to save settings: {e}")

