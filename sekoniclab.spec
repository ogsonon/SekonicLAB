# -*- mode: python ; coding: utf-8 -*-
# Konfiguracja PyInstaller dla SekonicLAB (Windows, tryb folderowy: SekonicLAB.exe + _internal).
# Uruchamia ją kompiluj.py. Numer wersji pochodzi z APP_VERSION w sekoniclab.py.
import importlib.util
import re
from pathlib import Path

from PyInstaller.utils.hooks import collect_data_files, copy_metadata
from PyInstaller.utils.win32.versioninfo import (
    FixedFileInfo, StringFileInfo, StringStruct, StringTable, VarFileInfo, VarStruct, VSVersionInfo,
)

HERE = Path(SPECPATH)
VERSION = re.search(r'^APP_VERSION\s*=\s*"([\d.]+)"', (HERE / "sekoniclab.py").read_text(encoding="utf-8"), re.M).group(1)
NUMBERS = tuple((list(map(int, VERSION.split("."))) + [0, 0, 0, 0])[:4])

version_info = VSVersionInfo(
    ffi=FixedFileInfo(filevers=NUMBERS, prodvers=NUMBERS),
    kids=[
        StringFileInfo([StringTable("040904B0", [
            StringStruct("CompanyName", "SekonicLAB"),
            StringStruct("FileDescription", "SekonicLAB"),
            StringStruct("FileVersion", VERSION),
            StringStruct("InternalName", "SekonicLAB"),
            StringStruct("OriginalFilename", "SekonicLAB.exe"),
            StringStruct("ProductName", "SekonicLAB"),
            StringStruct("ProductVersion", VERSION),
        ])]),
        VarFileInfo([VarStruct("Translation", [1033, 1200])]),
    ],
)

datas = [(str(HERE / "sekoniclab.ico"), ".")]
datas += collect_data_files("colour", excludes=["examples/**", "**/examples/**", "htmlcov/**", "**/tests/**"])
datas += copy_metadata("skreader")

# Program szuka tej biblioteki w _internal\libusb\_platform\windows\<architektura>
LIBUSB_DIR = Path(importlib.util.find_spec("libusb").origin).parent / "_platform" / "windows" / "x86_64"
binaries = [(str(LIBUSB_DIR / "libusb-1.0.dll"), "libusb/_platform/windows/x86_64")]

a = Analysis(
    [str(HERE / "sekoniclab.py")],
    pathex=[str(HERE)],
    binaries=binaries,
    datas=datas,
    hiddenimports=[
        "skreader", "skreader.measurement",
        "usb.backend.libusb1",
        "matplotlib.backends.backend_pdf", "matplotlib.backends.backend_agg",
    ],
    excludes=["tkinter", "PyQt5", "PyQt6", "PySide2", "IPython", "pytest", "scipy", "pandas"],
    noarchive=False,
)

# Hook pyusb dokłada też biblioteki USB znalezione w systemie komputera, na którym trwa kompilacja.
# Do wydania ma trafić tylko libusb z requirements.txt.
a.binaries = [b for b in a.binaries if Path(b[0]).name.lower() not in ("libusb0.dll", "libusb-1.0.dll")
              or "_platform" in b[0].replace("\\", "/")]

pyz = PYZ(a.pure)

exe = EXE(
    pyz,
    a.scripts,
    [],
    exclude_binaries=True,
    name="SekonicLAB",
    icon=str(HERE / "sekoniclab.ico"),
    version=version_info,
    console=False,
    upx=False,
    disable_windowed_traceback=False,
)
coll = COLLECT(exe, a.binaries, a.datas, upx=False, name="SekonicLAB")
