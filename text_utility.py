"""The standalone free-text utility panel's command definitions and Ollama call - entirely
independent of the SRT batch-translation pipeline (see TextUtilityPanel in ui_text_panel.py)."""
import requests

from config import OLLAMA_CHAT_URL, OLLAMA_TIMEOUT_SECONDS

TEXT_UTILITY_HARDENING = (
    "=== SYSTEM RULES (CRITICAL) ===\n"
    "- NO YAPPING: Do not include introductory phrases (e.g., \"Sure, here is...\"), conversational "
    "filler, or explanations unless explicitly requested by the command. Output ONLY the final "
    "processed result.\n"
    "- CODE PRESERVATION: If the input text contains code snippets, HTML tags, markdown formatting, "
    "or JSON keys, preserve them exactly as they are. Do not translate code variables, functions, "
    "or syntax structure.\n"
    "- FORMAT SANITY: Ensure the output contains no broken characters, incomplete markdown, or "
    "hallucinated system tags. Output clean, raw text unless requested otherwise."
)

TEXT_UTILITY_COMMANDS = {
    "/ghost": "Translate or rewrite the text using natural, fluent, and highly idiomatic language. "
              "Completely remove any \"machine/AI translation\" feel. Make it sound like a native speaker.",
    "/brief": "Translate or rewrite the text as concisely and briefly as possible, keeping it accurate "
              "while saving maximum character space (perfect for UI or subtitles).",
    "/compare": "Provide two distinct translation alternatives (e.g., formal/professional vs. "
                "casual/colloquial) and briefly highlight the difference.",
    "/critique": "Translate or rewrite the text, run an immediate self-correction pass to improve the "
                 "flow, grammar, and style by 30%, and output only the final polished result.",
    "/slang": "Translate or rewrite the text using modern, natural, everyday street slang in the "
              "target language.",
    "/email": "Convert the text into a highly professional, polite, and well-structured business email.",
    "/proofread": "Correct typos, spelling, and grammar mistakes in the input text without changing "
                  "its tone, vocabulary, or overall structure.",
    "/json": "Convert or format the provided data/text into a perfectly valid JSON object. Output "
             "ONLY the raw JSON code block, nothing else.",
    "/devil": "Play devil's advocate. Stop being a \"yes-man\" and give a harsh, objective critique "
              "of the ideas, logic, or arguments in the text.",
    "/steelman": "Build the strongest, most logical counterargument possible against the opinion or "
                 "claim written in the text.",
    "/scout": "Analyze the text (plans, ideas, or code) and identify all hidden risks, potential "
              "failure points, and flaws.",
    "/explain": "Explain the concept in the text in simple, easy-to-understand terms "
                "(ELI5 - Explain Like I'm 5).",
    "/10x": "Significantly upgrade the writing quality, vocabulary, and depth of the text, making it "
            "sound 10x more professional and impactful.",
    "/tldr": "Summarize the input text into 3 bullet points max.",
    "/code": "If the input is code, optimize it for performance and readability, and add clean "
             "comments explaining the changes.",
}

TEXT_UTILITY_AUTODETECT = (
    "The user did NOT provide a slash command. Analyze the input text yourself, determine the "
    "single most appropriate skill to apply, and execute it automatically, using this priority:\n"
    "- If the text looks like raw/draft code -> apply the /code behavior (optimize for performance "
    "and readability, add clean comments).\n"
    "- If the text is a long article or document -> apply the /tldr behavior (summarize into 3 "
    "bullet points max).\n"
    "- If the text is a professional email or formal letter -> apply the /email behavior.\n"
    "- If the text is casual/messy conversational Hebrew or English -> apply the /ghost or /slang "
    "behavior (make it natural).\n"
    "- If it is a direct statement or argument -> apply the /critique behavior (polish it).\n"
    "- Otherwise, default to a high-quality, natural translation."
)

# Hebrew labels for the dropdown in TextUtilityPanel - "auto" must stay first (default selection).
TEXT_UTILITY_COMMAND_LABELS_HE = {
    "auto": "🤖 זיהוי אוטומטי (ברירת מחדל)",
    "/ghost": "👻 Ghost - ניסוח טבעי ושוטף",
    "/brief": "✂️ Brief - תמציתי וקצר",
    "/compare": "⚖️ Compare - שתי גרסאות תרגום",
    "/critique": "🔍 Critique - ליטוש עצמי",
    "/slang": "🗣️ Slang - סלנג יומיומי",
    "/email": "✉️ Email - מייל עסקי מנומס",
    "/proofread": "✅ Proofread - תיקון שגיאות",
    "/json": "🧩 JSON - פירמוט ל-JSON",
    "/devil": "😈 Devil's Advocate - ביקורת קשוחה",
    "/steelman": "🛡️ Steelman - הטיעון הנגדי החזק ביותר",
    "/scout": "🔎 Scout - איתור סיכונים וכשלים",
    "/explain": "🧒 ELI5 - הסבר פשוט",
    "/10x": "🚀 10x - שדרוג הכתיבה",
    "/tldr": "📝 TL;DR - תקציר בשלוש נקודות",
    "/code": "💻 Code - אופטימיזציה לקוד",
}


def extract_inline_command(raw_text):
    """If raw_text itself starts with a known /command token (typed directly by the user),
    split it off. Returns (command_key or None, remaining_text). Only used when the panel's
    dropdown is left on "auto" - an explicit dropdown selection always wins."""
    stripped = raw_text.lstrip()
    for key in TEXT_UTILITY_COMMANDS:
        if stripped.startswith(key):
            return key, stripped[len(key):].lstrip(" :\n")
    return None, raw_text


def run_text_utility_command(model_name, command_key, raw_text):
    """Runs one standalone text command against Ollama. Independent HTTP call, independent
    system prompt, no interaction with the SRT translation pipeline's cache/circuit-breaker."""
    instruction = TEXT_UTILITY_COMMANDS.get(command_key, TEXT_UTILITY_AUTODETECT) \
        if command_key != "auto" else TEXT_UTILITY_AUTODETECT

    system_prompt = (
        "You are an advanced, multi-functional AI text-processing assistant.\n\n"
        f"{TEXT_UTILITY_HARDENING}\n\n"
        f"TASK: {instruction}"
    )
    payload = {
        "model": model_name,
        "messages": [
            {"role": "system", "content": system_prompt},
            {"role": "user", "content": raw_text},
        ],
        "stream": False,
        "options": {"temperature": 0.4, "top_p": 0.9},
    }
    resp = requests.post(OLLAMA_CHAT_URL, json=payload, timeout=OLLAMA_TIMEOUT_SECONDS)
    resp.raise_for_status()
    text = resp.json().get("message", {}).get("content", "").strip()
    for close_tag in ("</think>", "</thought>"):
        if close_tag in text:
            text = text.split(close_tag)[-1].strip()
    return text


# --------------------------
# UI Components
# --------------------------
