
# -*- mode: python ; coding: utf-8 -*-
#
# Folder (onedir) build: dist/AnimeTranslatorPro/ contains AnimeTranslatorPro.exe plus an
# _internal/ folder with the Python runtime, CUDA/torch/ctranslate2 binaries, customtkinter
# assets, and ffmpeg.exe. Startup is fast (no self-extraction step) since nothing needs to be
# unpacked to a temp directory on every launch - to distribute, zip/send the whole
# dist/AnimeTranslatorPro/ folder rather than a single file. To switch back to a single-file
# build, set exclude_binaries=True on EXE() below and drop a[.binaries] etc. into COLLECT()
# instead of EXE() directly.

import os
import site
from PyInstaller.utils.hooks import collect_all
from PyInstaller.building.api import COLLECT
from PyInstaller.building.splash import Splash

# Find NVIDIA CUDA libs
nvidia_dll_paths = []
site_packages = site.getsitepackages()
for pkg in site_packages:
    nvidia_path = os.path.join(pkg, "nvidia")
    if os.path.exists(nvidia_path):
        for root, dirs, files in os.walk(nvidia_path):
            if "bin" in dirs:
                bin_path = os.path.join(root, "bin")
                for file in os.listdir(bin_path):
                    if file.endswith(".dll"):
                        nvidia_dll_paths.append((os.path.join(bin_path, file), "."))

# Also add ctranslate2 libs just in case
ct2_dll_paths = []
for pkg in site_packages:
    ct2_path = os.path.join(pkg, "ctranslate2")
    if os.path.exists(ct2_path):
        for file in os.listdir(ct2_path):
            if file.endswith(".dll"):
                ct2_dll_paths.append((os.path.join(ct2_path, file), "."))

# Explicitly collect psutil package files and hidden modules
psutil_datas, psutil_binaries, psutil_hiddenimports = collect_all('psutil')
# Explicitly collect customtkinter assets for runtime resource resolution
customtkinter_datas, customtkinter_binaries, customtkinter_hiddenimports = collect_all('customtkinter')
# Explicitly collect tkinterdnd2's bundled tkdnd Tcl extension (native drag-and-drop)
tkdnd_datas, tkdnd_binaries, tkdnd_hiddenimports = collect_all('tkinterdnd2')
# Explicitly collect PyAV's bundled libav*/libavcodec/libavformat DLLs - this is a TRANSITIVE
# dependency of faster_whisper itself (faster_whisper/audio.py imports av directly for audio
# decoding), not something app.py imports on its own, so PyInstaller's static analysis can miss
# it; a bare 'av' hiddenimport alone also does not reliably pull in its native binaries.
av_datas, av_binaries, av_hiddenimports = collect_all('av')

# Bundle VLC's own core library + codec plugins (libvlc.dll, libvlccore.dll, plugins/) directly
# under vlc/ - the Subtitle Editor's video+audio player (VlcVideoPlayer, via python-vlc) needs
# these at runtime, and bundling them means zero separate VLC install is ever needed on the end
# user's machine (see VLC_DIR / PYTHON_VLC_LIB_PATH near BASE_DIR in app.py).
vlc_datas = []
vlc_src_dir = os.path.join(os.path.dirname(os.path.abspath(SPEC)), 'vlc')
if os.path.isdir(vlc_src_dir):
    for root, dirs, files in os.walk(vlc_src_dir):
        rel_root = os.path.relpath(root, vlc_src_dir)
        dest_dir = 'vlc' if rel_root == '.' else os.path.join('vlc', rel_root)
        for fname in files:
            vlc_datas.append((os.path.join(root, fname), dest_dir))

# Explicitly collect transformers' package data/hidden imports - needed for the local Hebrew
# fluency check (HebrewFluencyScorer, see app.py), which loads AutoTokenizer/AutoModelForMaskedLM
# from the bundled dictaBERT checkpoint below rather than hitting the HuggingFace Hub.
transformers_datas, transformers_binaries, transformers_hiddenimports = collect_all('transformers')

# Bundle the dictaBERT checkpoint (models/dictabert/, saved locally via save_pretrained - see the
# comment on HebrewFluencyScorer in app.py) so the fluency check works fully offline, the same
# way vlc/ and fonts/ are bundled below rather than fetched at runtime.
dictabert_datas = []
dictabert_src_dir = os.path.join(os.path.dirname(os.path.abspath(SPEC)), 'models', 'dictabert')
if os.path.isdir(dictabert_src_dir):
    for root, dirs, files in os.walk(dictabert_src_dir):
        rel_root = os.path.relpath(root, dictabert_src_dir)
        dest_dir = os.path.join('models', 'dictabert') if rel_root == '.' else os.path.join('models', 'dictabert', rel_root)
        for fname in files:
            dictabert_datas.append((os.path.join(root, fname), dest_dir))

# Bundle the Hebrew sans-serif font files (Rubik primary, Heebo fallback - see
# PREFERRED_HEBREW_FONTS in app.py) checked into the project's own fonts/ folder, so
# ensure_hebrew_font_dir() finds them in the packaged exe's fonts/ dir on first run with no
# internet access or system-wide install needed. Also bundles each font's OFL.txt license text
# for proper SIL Open Font License attribution. Safe if the folder only has the Arial fallback
# in it (or is empty) - this simply contributes nothing extra in that case.
font_datas = []
fonts_src_dir = os.path.join(os.path.dirname(os.path.abspath(SPEC)), 'fonts')
if os.path.isdir(fonts_src_dir):
    for fname in os.listdir(fonts_src_dir):
        if fname.lower().endswith(('.ttf', '.otf', '.txt')):
            font_datas.append((os.path.join(fonts_src_dir, fname), 'fonts'))

a = Analysis(
    ['app.py'],
    pathex=[],
    binaries=nvidia_dll_paths + ct2_dll_paths + psutil_binaries + customtkinter_binaries + tkdnd_binaries + av_binaries + transformers_binaries,
    datas=[('ffmpeg.exe', '.'), ('icon.ico', '.'), ('icon.png', '.')] + psutil_datas + customtkinter_datas + tkdnd_datas + font_datas + vlc_datas + av_datas + transformers_datas + dictabert_datas,
    hiddenimports=[
        'customtkinter',
        'faster_whisper',
        'requests',
        'site',
        'PIL',
        'PIL._tkinter_finder',
        'ctranslate2',
        'numpy',
        'av',
        'vlc',
        'psutil',
        'ass',
        'torch',
        'huggingface_hub',
        'transformers',
        'safetensors',
        'soundfile',
        'tkinter.filedialog',
        'tkinter.messagebox',
        'pystray',
        'pystray._win32',
        'plyer',
        'plyer.platforms.win.notification',
        'tkinterdnd2',
        'winsound',
        'sqlite3',
        '_sqlite3',
        'bidi',
        'bidi.algorithm',
        'arabic_reshaper',
    ] + psutil_hiddenimports + customtkinter_hiddenimports + tkdnd_hiddenimports + av_hiddenimports + transformers_hiddenimports,
    hookspath=[],
    hooksconfig={},
    runtime_hooks=[],
    excludes=[],
    noarchive=False,
)

pyz = PYZ(a.pure)

# Bootloader-native splash screen: shown by the EXE itself the instant it's double-clicked,
# entirely BEFORE Python starts executing app.py - this is what covers the multi-second gap
# while torch/ctranslate2 (imported synchronously at the top of the __main__ block, for
# HardwareProfile.detect()/validate_dependencies()) load their CUDA/cuDNN DLLs. A splash built
# out of app.py's own CTk widgets could not appear until AFTER that import finishes, which would
# defeat the purpose - see the close_splash() call added near the end of __main__ in app.py.
splash = Splash(
    'splash.png',
    binaries=a.binaries,
    datas=a.datas,
    text_pos=None,
    always_on_top=True,
)

exe = EXE(
    pyz,
    a.scripts,
    splash,
    splash.binaries,
    [],
    exclude_binaries=True,
    name='AnimeTranslatorPro',
    debug=False,
    bootloader_ignore_signals=False,
    strip=False,
    upx=True,
    upx_exclude=[],
    runtime_tmpdir=None,
    console=False,
    disable_windowed_traceback=False,
    argv_emulation=False,
    target_arch=None,
    codesign_identity=None,
    entitlements_file=None,
    icon='icon.ico',
    version='version_info.txt'
)

coll = COLLECT(
    exe,
    a.binaries,
    a.zipfiles,
    a.datas,
    splash.binaries,
    strip=False,
    upx=True,
    name='AnimeTranslatorPro'
)
