"""FFmpeg-based media probing (no bundled ffprobe.exe - parses ffmpeg's own '-i' stderr banner)."""
import sys
import re
import subprocess
import logging

from config import FFMPEG_PATH

_SUBTITLE_STREAM_RE = re.compile(r'Stream #0:(\d+)(?:\((\w+)\))?[^\n]*?Subtitle:\s*(\w+)')

def probe_subtitle_streams(video_path):
    """Ask FFmpeg which subtitle streams a container has, by parsing its own '-i' stderr
    banner (this app bundles only ffmpeg.exe, not ffprobe.exe, so it can't rely on ffprobe
    being present). Returns a list of {"index", "lang", "codec"} dicts in stream order."""
    try:
        result = subprocess.run(
            [FFMPEG_PATH, "-i", video_path, "-hide_banner"],
            capture_output=True, text=True, timeout=30,
            creationflags=subprocess.CREATE_NO_WINDOW if sys.platform == "win32" else 0
        )
        return [
            {"index": int(m.group(1)), "lang": m.group(2), "codec": m.group(3)}
            for m in _SUBTITLE_STREAM_RE.finditer(result.stderr)
        ]
    except Exception as e:
        logging.error(f"Failed to probe subtitle streams for {video_path}: {e}")
        return []

_DURATION_RE = re.compile(r"Duration:\s*(\d{2}):(\d{2}):(\d{2})\.(\d{2})")


def probe_video_duration_seconds(video_path):
    """Total duration of video_path in seconds, via FFmpeg's own '-i' stderr banner (same
    no-ffprobe-bundled constraint as probe_subtitle_streams above). Used by _run_sign_ocr_pass
    to know how many timestamps to sample across the whole file - unlike every other probe in
    this codebase, sign detection isn't tied to subtitle line timing at all. Returns 0.0 on any
    failure, which callers treat as "skip the pass" rather than crash."""
    try:
        result = subprocess.run(
            [FFMPEG_PATH, "-i", video_path, "-hide_banner"],
            capture_output=True, text=True, timeout=30,
            creationflags=subprocess.CREATE_NO_WINDOW if sys.platform == "win32" else 0
        )
        m = _DURATION_RE.search(result.stderr)
        if not m:
            return 0.0
        h, mnt, s, cs = (int(g) for g in m.groups())
        return h * 3600 + mnt * 60 + s + cs / 100
    except Exception as e:
        logging.error(f"Failed to probe video duration for {video_path}: {e}")
        return 0.0
