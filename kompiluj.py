"""
Kompilacja SekonicLAB na Windows: program .exe (PyInstaller), test, instalator (Inno Setup) i suma SHA-256.

Zwykle uruchamia go build.bat. Ręcznie: python kompiluj.py [--bez-instalatora]
Plik nie może nazywać się build.py, bo przesłoniłby bibliotekę `build`, której używa pakiet libusb.
"""
import argparse
import hashlib
import os
import re
import shutil
import struct
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
APP_DIR = HERE / "dist" / "SekonicLAB"
OUTPUT = HERE / "output"
INNO_URL = "https://jrsoftware.org/isdl.php"


def stop(message: str) -> None:
    print(f"\n*** BŁĄD: {message}")
    sys.exit(1)


def read_version() -> str:
    source = (HERE / "sekoniclab.py").read_text(encoding="utf-8")
    match = re.search(r'^APP_VERSION\s*=\s*"(\d+(?:\.\d+)+)"', source, re.M)
    if not match:
        stop("nie znaleziono APP_VERSION w sekoniclab.py")
    return match.group(1)


def check_environment() -> None:
    if sys.platform != "win32":
        stop("program .exe można zbudować tylko w Windows.")
    if struct.calcsize("P") != 8:
        stop("potrzebny jest 64-bitowy Python.")
    if not (3, 12) <= sys.version_info[:2] <= (3, 14):
        stop(f"potrzebny jest Python 3.12, 3.13 albo 3.14 (jest {sys.version.split()[0]}).")


def build_exe() -> Path:
    for folder in (HERE / "build", HERE / "dist"):
        if folder.exists():
            shutil.rmtree(folder)
    subprocess.run(
        [sys.executable, "-m", "PyInstaller", "--noconfirm", "--clean", str(HERE / "sekoniclab.spec")],
        cwd=HERE, check=True,
    )
    exe = APP_DIR / "SekonicLAB.exe"
    if not exe.exists():
        stop("PyInstaller nie utworzył SekonicLAB.exe")
    return exe


def test_exe(exe: Path) -> None:
    """Uruchamia gotowy program w trybie testowym: biblioteka USB, pomiar z symulatora, raport PDF i HTML."""
    report = HERE / "build" / "test_programu.txt"
    try:
        result = subprocess.run(
            [str(exe), "--test-build", str(report)],
            cwd=HERE, env={**os.environ, "QT_QPA_PLATFORM": "offscreen"}, timeout=300,
            stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
        )
    except subprocess.TimeoutExpired:
        stop("test skompilowanego programu nie skończył się w 5 minut. Uruchom dist\\SekonicLAB\\SekonicLAB.exe "
             "i sprawdź, czy pokazuje okno z błędem.")
    print(report.read_text(encoding="utf-8") if report.exists() else "(brak wyniku testu)")
    backup = APP_DIR / "driver_backup"  # program tworzy ten folder przy starcie poza instalacją
    if backup.is_dir() and not any(backup.iterdir()):
        backup.rmdir()
    if result.returncode != 0:
        stop(f"test skompilowanego programu nie przeszedł (kod {result.returncode}).")


def find_inno() -> Path | None:
    roots = [os.environ.get(name) for name in ("ProgramFiles(x86)", "ProgramFiles")]
    if os.environ.get("LOCALAPPDATA"):
        roots.append(os.path.join(os.environ["LOCALAPPDATA"], "Programs"))
    for root in filter(None, roots):
        candidate = Path(root) / "Inno Setup 6" / "ISCC.exe"
        if candidate.exists():
            return candidate
    found = shutil.which("ISCC.exe")
    return Path(found) if found else None


def build_installer(version: str) -> Path | None:
    iscc = find_inno()
    if iscc is None:
        print(f"\nNie znaleziono Inno Setup 6, więc instalator nie powstał. Zainstaluj go ze strony {INNO_URL}")
        print("i uruchom build.bat ponownie. Sam program jest gotowy w folderze dist\\SekonicLAB.")
        return None
    OUTPUT.mkdir(exist_ok=True)
    subprocess.run([str(iscc), "/Qp", f"/DAppVersion={version}", str(HERE / "sekoniclab.iss")], cwd=HERE, check=True)
    setup = OUTPUT / f"SekonicLAB_Setup_v{version}.exe"
    if not setup.exists():
        stop("Inno Setup nie utworzył instalatora")
    digest = hashlib.sha256(setup.read_bytes()).hexdigest()
    (OUTPUT / "SHA256SUMS.txt").write_text(f"{digest}  {setup.name}\n", encoding="ascii", newline="\n")
    return setup


def main() -> None:
    parser = argparse.ArgumentParser(description="Kompilacja SekonicLAB")
    parser.add_argument("--bez-instalatora", action="store_true", help="zbuduj tylko program w dist\\SekonicLAB")
    args = parser.parse_args()

    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(errors="replace")
    check_environment()
    version = read_version()
    print(f"=== SekonicLAB {version} | Python {sys.version.split()[0]} ===\n")

    print("[1/3] Kompilacja programu (kilka minut)...")
    exe = build_exe()
    print("\n[2/3] Test skompilowanego programu...")
    test_exe(exe)
    if args.bez_instalatora:
        print(f"Gotowe: {exe}")
        return
    print("[3/3] Instalator...")
    setup = build_installer(version)
    if setup is None:
        sys.exit(2)
    print(f"\nGotowe:\n  {setup}\n  {OUTPUT / 'SHA256SUMS.txt'}")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as exc:
        stop(f"polecenie zakończyło się kodem {exc.returncode}: {exc.cmd[0]}")
