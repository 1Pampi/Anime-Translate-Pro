"""Hardware detection and safety monitors: real GPU/CPU temperature (not load) for the thermal
guard, VRAM-aware Whisper model auto-tuning, and Windows sleep prevention during a batch run.
"""
import os
import sys
import gc
import subprocess
import logging
import psutil

class ThermalMonitor:
    # Real overheating starting point for a consumer CPU or NVIDIA GPU under sustained load -
    # both commonly throttle somewhere in the high 80s/low 90s, so this sits below that with
    # margin to actually mean something rather than reacting only once throttling has begun.
    UNSAFE_TEMP_C = 85

    @staticmethod
    def get_temp():
        temps = []
        # Not implemented on Windows at all in most psutil builds (confirmed empirically,
        # 2026-07-26: hasattr(psutil, 'sensors_temperatures') itself is False here) - wrapped in
        # try/except anyway since psutil's actual behavior varies by build/platform, and this
        # must never be able to raise into is_safe()'s caller.
        if hasattr(psutil, "sensors_temperatures"):
            try:
                for _name, entries in psutil.sensors_temperatures().items():
                    for entry in entries:
                        temps.append(entry.current)
            except Exception:
                pass
        # The actually-available, meaningful signal on this app's target hardware: this app's
        # own heavy-load steps (FFmpeg NVENC hardsub encoding, Whisper CUDA transcription) are
        # GPU-bound, not CPU-bound, and GPU temperature IS queryable via nvidia-smi on Windows
        # even though psutil's CPU sensor path above is not - see _query_nvidia_gpu_temp.
        gpu_temp = _query_nvidia_gpu_temp()
        if gpu_temp is not None:
            temps.append(gpu_temp)
        return max(temps) if temps else 40

    @staticmethod
    def is_safe():
        return ThermalMonitor.get_temp() < ThermalMonitor.UNSAFE_TEMP_C

    @staticmethod
    def is_battery_powered():
        try:
            battery = psutil.sensors_battery()
            return battery is not None and battery.power_plugged is False
        except Exception:
            return False


WHISPER_MODEL_ORDER = ["tiny", "base", "small", "medium", "large-v3"]
LAPTOP_BATTERY_MAX_MODEL = "small"

# Cross-hardware compatibility: the app used to hard-require CUDA at startup (see the old
# show_critical_gpu_error gate, now removed) and hardcode device="cuda"/compute_type="float16"
# everywhere. It now detects the real hardware per-machine (HardwareProfile.whisper_backend)
# and runs on CPU (int8) when no usable GPU is present, so it can actually be handed to someone
# without an RTX card instead of refusing to launch.
CPU_AUTO_TUNE_MODEL = "small"  # default auto-picked model with no GPU - memory is rarely the
                               # constraint on CPU, raw compute speed is; "the biggest model
                               # that technically fits in RAM" could run many times slower
                               # than realtime. Manual mode can still pick a bigger model.

WHISPER_MODEL_REQUIREMENTS = {
    "tiny":     {"vram_gb": 1, "ram_gb": 2},
    "base":     {"vram_gb": 1, "ram_gb": 2},
    "small":    {"vram_gb": 2, "ram_gb": 4},
    "medium":   {"vram_gb": 5, "ram_gb": 8},
    # Real-world faster-whisper large-v3 (float16, CUDA) usage is ~6-8GB, not 10 - the old
    # figure silently downgraded capable 10-12GB cards (e.g. an RTX 4070) to "medium" any time
    # a couple GB of VRAM was already claimed by the desktop/browser/etc., which is the normal
    # case on a real machine, not a rare exception.
    "large-v3": {"vram_gb": 8, "ram_gb": 16},
}
WHISPER_MODEL_DISPLAY_HE = {
    "tiny": "Tiny (הכי מהיר, פחות מדויק)",
    "base": "Base",
    "small": "Small",
    "medium": "Medium",
    "large-v3": "Large-v3 (המדויק ביותר, דורש חומרה חזקה)",
}

def _query_nvidia_smi():
    """Ask nvidia-smi directly for the GPU name + total/free VRAM. This works regardless of
    which torch/ctranslate2 build happens to be installed, since it talks to the driver
    directly. Free VRAM is queried live (not cached) so a game or other GPU app already
    holding memory is correctly accounted for before we decide how big a model to load."""
    try:
        creationflags = subprocess.CREATE_NO_WINDOW if sys.platform == "win32" else 0
        result = subprocess.run(
            ["nvidia-smi", "--query-gpu=name,memory.total,memory.free", "--format=csv,noheader,nounits"],
            capture_output=True, text=True, timeout=5, creationflags=creationflags
        )
        if result.returncode == 0 and result.stdout.strip():
            name, vram_total_mb, vram_free_mb = [p.strip() for p in result.stdout.strip().splitlines()[0].split(",")]
            return name, float(vram_total_mb) / 1024, float(vram_free_mb) / 1024
    except Exception:
        pass
    return None, None, None


def _query_nvidia_gpu_temp():
    """GPU die temperature in °C via nvidia-smi, or None if unavailable/no NVIDIA GPU. Separate
    from _query_nvidia_smi (VRAM/name) since it's called from a different place (ThermalMonitor,
    see below) for a different reason - this app's actual heavy-load bottleneck (FFmpeg NVENC
    encoding, Whisper CUDA inference) is GPU-bound, not CPU-bound, so GPU temperature is the
    thermally meaningful signal, and psutil.sensors_temperatures() (ThermalMonitor's only other
    source) is not implemented on Windows at all - confirmed empirically (2026-07-26): even
    hasattr(psutil, 'sensors_temperatures') is False on this platform/psutil build, so
    ThermalMonitor.get_temp() was silently returning its 40°C fallback forever, meaning
    is_safe() could never actually detect real overheating on Windows before this."""
    try:
        creationflags = subprocess.CREATE_NO_WINDOW if sys.platform == "win32" else 0
        result = subprocess.run(
            ["nvidia-smi", "--query-gpu=temperature.gpu", "--format=csv,noheader,nounits"],
            capture_output=True, text=True, timeout=5, creationflags=creationflags
        )
        if result.returncode == 0 and result.stdout.strip():
            return float(result.stdout.strip().splitlines()[0].strip())
    except Exception:
        pass
    return None


class HardwareProfile:
    """GPU-only hardware probe. faster-whisper actually runs on ctranslate2 (not raw torch), so
    ctranslate2's own CUDA device count is the authoritative signal for whether inference can
    use the GPU; torch is a secondary signal, and nvidia-smi supplies the display name/VRAM."""

    VRAM_SAFETY_MARGIN_GB = 1.5  # headroom left un-claimed so a concurrently running game/app
                                   # (or the desktop compositor) never gets starved of VRAM

    @staticmethod
    def detect():
        profile = {
            "cuda_available": False, "cpu_count": os.cpu_count() or 4,
            "ram_gb": 8.0, "vram_gb": 0.0, "vram_free_gb": 0.0, "gpu_name": None,
        }
        try:
            profile["ram_gb"] = psutil.virtual_memory().total / (1024 ** 3)
        except Exception as e:
            logging.error(f"RAM detection failed, assuming 8GB: {e}")

        gpu_name, smi_vram_total_gb, smi_vram_free_gb = _query_nvidia_smi()
        if gpu_name:
            profile["gpu_name"] = gpu_name
            profile["vram_gb"] = smi_vram_total_gb or 0.0
            profile["vram_free_gb"] = smi_vram_free_gb if smi_vram_free_gb is not None else profile["vram_gb"]

        ct2_cuda = False
        try:
            import ctranslate2
            ct2_cuda = ctranslate2.get_cuda_device_count() > 0
        except Exception as e:
            logging.error(f"ctranslate2 CUDA device check failed: {e}")

        torch_cuda = False
        try:
            import torch
            torch_cuda = bool(torch.cuda.is_available())
            if torch_cuda:
                if not profile["vram_gb"]:
                    profile["vram_gb"] = torch.cuda.get_device_properties(0).total_memory / (1024 ** 3)
                if not profile["vram_free_gb"]:
                    try:
                        free_bytes, _total_bytes = torch.cuda.mem_get_info(0)
                        profile["vram_free_gb"] = free_bytes / (1024 ** 3)
                    except Exception:
                        profile["vram_free_gb"] = profile["vram_gb"]
                if not profile["gpu_name"]:
                    profile["gpu_name"] = torch.cuda.get_device_name(0)
        except Exception as e:
            logging.error(f"torch CUDA check failed: {e}")

        # Either backend actually being able to use CUDA is what matters for real inference.
        profile["cuda_available"] = ct2_cuda or torch_cuda
        return profile

    @staticmethod
    def refresh_free_vram(profile):
        """Re-query just the live free-VRAM figure (cheap, ~tens of ms). Called right before
        loading each Whisper model in a batch, since VRAM usage can shift between when the
        batch was queued and when file #5 actually starts (e.g. the user launched a game)."""
        _name, _total, free_gb = _query_nvidia_smi()
        if free_gb is not None:
            profile["vram_free_gb"] = free_gb
        return profile

    @staticmethod
    def whisper_backend(profile):
        """(device, compute_type) for faster-whisper, chosen from the detected hardware -
        CUDA+float16 when a usable GPU is present (float16 is what engages NVIDIA Tensor
        Cores), otherwise CPU+int8 (ctranslate2's efficient, universally-supported CPU
        compute type). This is the single place that decides GPU vs CPU for Whisper - nothing
        else in the app should hardcode "cuda" or "cpu"."""
        if profile.get("cuda_available"):
            return "cuda", "float16"
        return "cpu", "int8"

    @staticmethod
    def select_whisper_model(profile):
        """Smart Auto-Tune: on a GPU, pick the strongest Whisper model that FREE (not total)
        VRAM can safely run, minus a safety margin, so a concurrently running game or app
        never gets starved of VRAM by this app claiming memory that looks free at startup but
        isn't by the time a later file in the batch loads its model. GPU thresholds are read
        from WHISPER_MODEL_REQUIREMENTS - the same table meets_requirements() checks - so the
        auto-tune ladder and the manual-mode gate can never silently disagree with each other.
        On CPU, memory is rarely the real constraint - compute speed is - so this defaults to
        a fast, safe model (CPU_AUTO_TUNE_MODEL) rather than the biggest one that technically
        fits in RAM."""
        if not profile.get("cuda_available"):
            ram = profile.get("ram_gb", 0)
            if ram < WHISPER_MODEL_REQUIREMENTS["base"]["ram_gb"]:
                return "tiny"
            return CPU_AUTO_TUNE_MODEL if ram >= WHISPER_MODEL_REQUIREMENTS[CPU_AUTO_TUNE_MODEL]["ram_gb"] else "base"

        available = max(0.0, profile.get("vram_free_gb", profile["vram_gb"]) - HardwareProfile.VRAM_SAFETY_MARGIN_GB)
        for model_size in reversed(WHISPER_MODEL_ORDER):
            if available >= WHISPER_MODEL_REQUIREMENTS[model_size]["vram_gb"]:
                return model_size
        return WHISPER_MODEL_ORDER[0]

    @staticmethod
    def meets_requirements(profile, model_size):
        """Whether the current hardware clears the minimum bar for a manually-picked model
        size. On a GPU this checks FREE VRAM (minus safety margin) - free rather than total so
        a card already busy with a game or another app is correctly reported as unable to fit
        a big model. On CPU this checks total system RAM instead (there is no VRAM to check),
        purely as a memory-feasibility floor - it does not promise the model will run fast."""
        req = WHISPER_MODEL_REQUIREMENTS.get(model_size)
        if not req:
            return True
        if not profile.get("cuda_available"):
            return profile.get("ram_gb", 0) >= req["ram_gb"]
        available = max(0.0, profile.get("vram_free_gb", profile["vram_gb"]) - HardwareProfile.VRAM_SAFETY_MARGIN_GB)
        return available >= req["vram_gb"]

    @staticmethod
    def ffmpeg_extra_args(profile):
        """Cap FFmpeg's thread count so a long background batch never saturates every CPU
        core - always leaving at least 2 cores free for the foreground app (e.g. a game),
        not just on machines that already qualify as "low spec". This only throttles
        FFmpeg's own CPU-side encoding work, never the GPU Whisper engine."""
        cpu_count = profile["cpu_count"]
        capped = max(1, cpu_count - 2) if cpu_count > 2 else 1
        return ["-threads", str(capped)]

    @staticmethod
    def is_low_spec(profile):
        return profile["cpu_count"] <= 4 or profile["ram_gb"] < 8

    @staticmethod
    def release_gpu_memory():
        # gc.collect() (a full generational sweep) is what lets torch's CUDA allocator actually
        # reclaim device memory afterward - it needs every Python reference to a tensor/model
        # dropped first, which is the whole reason this is called after Whisper/EasyOCR/etc. On
        # a CPU-only machine there is no CUDA cache to reclaim, so paying for that full sweep at
        # every one of this function's several call sites per file accomplishes nothing - skip
        # it there (this app must run acceptably on hardware with no NVIDIA GPU at all, not just
        # the RTX 4070 it's mainly been tested on) and let Python's own generational GC run on
        # its normal schedule instead. Zero behavior change on a CUDA machine - same gc.collect()
        # + empty_cache() as before.
        try:
            import torch
            cuda_available = torch.cuda.is_available()
        except Exception:
            cuda_available = False
        if not cuda_available:
            return
        gc.collect()
        try:
            torch.cuda.empty_cache()
        except Exception:
            pass


class SleepGuard:
    """Keeps Windows from sleeping (or turning off the display) while a batch is running."""
    ES_CONTINUOUS = 0x80000000
    ES_SYSTEM_REQUIRED = 0x00000001
    ES_DISPLAY_REQUIRED = 0x00000002

    @classmethod
    def prevent_sleep(cls):
        if sys.platform != "win32":
            return
        try:
            import ctypes
            ctypes.windll.kernel32.SetThreadExecutionState(
                cls.ES_CONTINUOUS | cls.ES_SYSTEM_REQUIRED | cls.ES_DISPLAY_REQUIRED
            )
        except Exception as e:
            logging.error(f"Failed to prevent system sleep: {e}")

    @classmethod
    def allow_sleep(cls):
        if sys.platform != "win32":
            return
        try:
            import ctypes
            ctypes.windll.kernel32.SetThreadExecutionState(cls.ES_CONTINUOUS)
        except Exception as e:
            logging.error(f"Failed to restore normal sleep behavior: {e}")
