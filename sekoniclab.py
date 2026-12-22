#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
SekonicLAB — Zaawansowany Analizator Widma (klasa GL SpectroSoft)
oraz Generator Plików Fotometrycznych IESNA LM-63-2002 (.ies) i TM-27-14 (.spdx)

Funkcje:
- Akwizycja widma 380-780 nm (krok 1 nm) z Sekonic C-800 po USB (WinUSB + libusb-1.0.dll + skreader)
  oraz symulator 5 typów źródeł z dryfem czasowym
- Kolor każdego pomiaru wyliczany bezpośrednio z chromatyczności CIE 1931 (x, y) -> sRGB HEX (#RRGGBB)
  i prezentowany na wykresach, w Measurement Managerze, tabeli wyników oraz eksporcie CSV/JSON
- Panel Measurement Manager: podgląd wielu pomiarów na jednym wykresie, włączanie/wyłączanie,
  tryb Solo, nadawanie/zmiana nazw oraz usuwanie pojedynczych pomiarów
- Wybór widocznych kolumn (wartości) w tabeli wyników pomiarów + presety i menu kontekstowe nagłówka
- Eksport i import wyników pomiarów (JSON, CSV) oraz eksport do CSV i MMG w układzie GL Optic, .SPDX (TM-27) i .IES (LM-63-2002)
- Wykresy SPD, CIE 1931 (z barwnym tłem i elipsami SDCM), TM-30, CRI (R1-R15), QA PASS/FAIL, Burn-in i Kreator .IES
- Względna skala SPD normalizowana do najwyższego poziomu spośród prezentowanych pomiarów
- Zmiana kolejności i indywidualnej szerokości kolumn tabeli pomiarów oraz własne presety kolumn
- Kolumna Y (stosunek spadku jasności Lux względem pomiaru oznaczonego jako wzorzec Baseline)
"""

import sys
import csv
import base64
import io
import json
import time
import math
import hashlib
import html
import http.client
import os
import platform
import concurrent.futures
import ipaddress
import re
import secrets
import shutil
import socket
import stat
import struct
import subprocess
import tempfile
import threading
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from xml.sax.saxutils import escape as _xml_escape
import zipfile
from pathlib import Path
from datetime import datetime
from decimal import Decimal
from dataclasses import dataclass, asdict
from functools import lru_cache
from typing import Dict, Iterable, List, Optional, Set, Tuple

import numpy as np

from PySide6.QtCore import Qt, QEventLoop, QThread, Signal, QTimer, QSize, QRectF
from PySide6.QtGui import QKeySequence, QShortcut, QColor, QIcon, QPixmap, QPainter, QAction, QPen
from PySide6.QtWidgets import (
    QApplication,
    QProgressDialog,
    QMainWindow,
    QWidget,
    QVBoxLayout,
    QHBoxLayout,
    QGridLayout,
    QFormLayout,
    QLabel,
    QLineEdit,
    QPushButton,
    QComboBox,
    QDoubleSpinBox,
    QSpinBox,
    QCheckBox,
    QTabWidget,
    QTableWidget,
    QTreeWidget,
    QTreeWidgetItem,
    QTableWidgetItem,
    QHeaderView,
    QFileDialog,
    QMessageBox,
    QFrame,
    QSplitter,
    QProgressBar,
    QStatusBar,
    QGroupBox,
    QScrollArea,
    QInputDialog,
    QMenu,
    QAbstractItemView,
    QListWidget,
    QListWidgetItem,
    QStackedWidget,
    QStyle,
    QSizePolicy,
    QTextBrowser,
    QDialog,
    QTextEdit,
)

import matplotlib
matplotlib.use("QtAgg")
from matplotlib.backends.backend_qtagg import FigureCanvasQTAgg as FigureCanvas
from matplotlib.figure import Figure
from matplotlib.patches import Circle, Polygon, Wedge, Ellipse
import matplotlib.colors as mcolors

import colour


# ==============================================================================
# WERSJA APLIKACJI, USB I AKTUALIZACJA ONLINE
# ==============================================================================
APP_VERSION = "1.1.0"
APP_DISPLAY_NAME = f"SekonicLAB v{APP_VERSION}"
GL_SPECTIS_DEFAULT_PORT = 12000
GL_SPECTIS_SCAN_PORTS = (12000, 13000, 8080, 5000)
GL_SPECTROSOFT_PORT = 12001                    # serwer TCP programu GL SPECTROSOFT (wersja PRO i wyższe), z instrukcji GL Optic
GL_LAST_REPLY_FILE = "gl_ostatnia_odpowiedz.xml"   # w folderze ustawień programu
GL_MEASURE_REQUEST = '<request name="measure" />'   # polecenie pomiaru z tej samej instrukcji
GL_USB_HOST = "usb:"                           # zamiast adresu IP: połączenie kablem (dwukropek wyklucza pomyłkę z nazwą hosta)
APP_LANG = "en"


def get_app_lang() -> str:
    return APP_LANG


def set_app_lang(lang: str) -> None:
    global APP_LANG
    APP_LANG = "pl" if str(lang or "").lower().startswith("pl") else "en"


def t_bi(en_text: str, pl_text: str) -> str:
    """Zwraca tekst w aktualnie wybranym języku aplikacji (domyślnie angielski)."""
    return pl_text if APP_LANG == "pl" else en_text
SEKONIC_USB_VID = 0x0A41
SEKONIC_USB_PID = 0x7003
SEKONIC_USB_HWID = f"USB\\VID_{SEKONIC_USB_VID:04X}&PID_{SEKONIC_USB_PID:04X}"
SEKONIC_WINUSB_GUID = "{B5D8E9A0-3F71-4A12-9C4D-7E6F1A2B3C4D}"
DEFAULT_UPDATE_MANIFEST_URL = "https://api.github.com/repos/ogsonon/SekonicLAB/releases/latest"

# ==============================================================================
# STAŁE FIZYCZNE, PALETY I KOLORYMETRIA (380 - 780 nm, krok 1 nm)
# ==============================================================================
WL_START = 380
WL_END = 780
WL_STEP = 1
WAVELENGTHS = np.arange(WL_START, WL_END + 1, WL_STEP, dtype=float)
SHAPE_1NM = colour.SpectralShape(WL_START, WL_END, WL_STEP)

# Macierz konwersji CIE 1931 XYZ -> liniowy sRGB (IEC 61966-2-1, punkt bieli D65)
M_XYZ_TO_SRGB = np.array([
    [ 3.2404542, -1.5371385, -0.4985314],
    [-0.9692660,  1.8760108,  0.0415560],
    [ 0.0556434, -0.2040259,  1.0572252],
], dtype=float)

# Paleta Gemini Dark (neutralne szarości)
GEMINI_BG           = "#131314"
GEMINI_SURFACE      = "#1E1F20"
GEMINI_SURFACE_ALT  = "#252628"
GEMINI_CONTROL      = "#282A2C"
GEMINI_CONTROL_HOV  = "#333537"
GEMINI_PRIMARY_BG   = "#3C4043"
GEMINI_PRIMARY_HOV  = "#4A4D51"
GEMINI_BORDER       = "#3C4043"
GEMINI_BORDER_LIGHT = "#5F6368"
GEMINI_ACCENT_SOFT  = "#8E918F"
GEMINI_TEXT         = "#E3E3E3"
GEMINI_TEXT_MUTED   = "#C4C7C5"
GEMINI_TEXT_DIM     = "#8E918F"
GEMINI_DISABLED     = "#5E6062"
GEMINI_GREEN        = "#81C995"
GEMINI_GREEN_BG     = "#1D3024"
GEMINI_GREEN_BTN    = "#2C5238"
GEMINI_GREEN_BTN_HV = "#356344"
GEMINI_AMBER        = "#FDD663"
GEMINI_RED          = "#F28B82"
GEMINI_RED_BG       = "#362022"
GEMINI_RED_BTN      = "#6E2E2B"
GEMINI_RED_BTN_HV   = "#843734"

SERIES_COLORS = [
    "#8AB4F8", "#FDD663", "#81C995", "#F28B82",
    "#C58AF9", "#78D9EC", "#FCAD70", "#FF8BCB",
    "#A8DAB5", "#D7AEFB", "#FDE293", "#6DD5FA",
    "#F6AEA9", "#B3E5FC", "#CEEAD6", "#E3E3E3",
]

PLANCK_H = 6.62607015e-34
SPEED_OF_LIGHT = 2.99792458e8
AVOGADRO_NA = 6.02214076e23

TCS_HEX_COLORS = {
    1: "#C78B82", 2: "#A68E5D", 3: "#7B934A", 4: "#4C946B", 5: "#4E9296",
    6: "#5684B5", 7: "#8776AE", 8: "#B26B9E", 9: "#C83232", 10: "#DFC84B",
    11: "#3D8E5A", 12: "#2C599D", 13: "#E3B69D", 14: "#5D7544", 15: "#D9A796",
}

TCS_SHORT_NAMES = {
    1: "R1\nJasny\nczerw.",
    2: "R2\nCiemny\nżółty",
    3: "R3\nŻółto-\nziel.",
    4: "R4\nUmiark.\nziel.",
    5: "R5\nNieb.-\nziel.",
    6: "R6\nJasny\nnieb.",
    7: "R7\nJasny\nfiolet",
    8: "R8\nCzerw.-\npurp.",
    9: "R9\nNasyc.\nczerw.",
    10: "R10\nNasyc.\nżółty",
    11: "R11\nNasyc.\nziel.",
    12: "R12\nNasyc.\nnieb.",
    13: "R13\nOdcień\nskóry",
    14: "R14\nZieleń\nliścia",
    15: "R15\nSkóra\nazjat.",
}


# Krzywa czułości melanopsyny s_mel(λ) wg CIE S 026:2018, tablica 2 (380-780 nm co 1 nm, jednostka: 1e-6 piku)
_S_MEL_1E6 = (
    "918 1046 1179 1323 1484 1667 1881 2130 2415 2736 3094 3507 3991 4547 5176 5880 6693 7651 8757 10015 11428 "
    "13077 15040 17317 19907 22811 26319 30596 35454 40703 46155 51782 57780 64297 71480 79477 89181 100756 "
    "113256 125732 137237 147446 157014 166463 176316 187096 199210 212408 226225 240199 253865 267021 279976 "
    "293034 306500 320679 336016 352361 369128 385732 401587 416472 430797 444921 459203 474002 489517 505522 "
    "521741 537898 553715 569100 584240 599281 614370 629654 645193 660892 676660 692409 708049 723594 739105 "
    "754560 769938 785216 800683 816354 831798 846587 860291 872925 884870 896242 907158 917734 928345 938950 "
    "949035 958091 965605 971976 977833 983006 987325 990621 993343 995887 998008 999461 1000000 999561 998365 "
    "996590 994416 992022 988792 984220 978657 972451 965952 958844 950716 941778 932236 922299 911832 900602 "
    "888663 876073 862888 848801 833678 817832 801579 785233 768718 751807 734593 717169 699628 681888 663881 "
    "645724 627533 609422 591339 573207 555105 537112 519309 501645 484067 466643 449442 432533 415862 399372 "
    "383136 367224 351707 336537 321647 307085 292899 279135 265737 252648 239917 227592 215722 204238 193075 "
    "182288 171930 162056 152601 143487 134748 126416 118526 111007 103793 96921 90426 84346 78620 73175 68029 "
    "63198 58701 54483 50489 46734 43236 40009 37010 34190 31556 29115 26875 24801 22860 21053 19386 17862 16458 "
    "15147 13931 12812 11790 10849 9971 9158 8412 7734 7113 6535 6001 5512 5067 4659 4279 3929 3609 3318 3051 "
    "2804 2576 2367 2177 2003 1842 1693 1557 1433 1320 1215 1117 1028 947 873 804 740 681 628 579 533 491 453 "
    "418 386 356 328 303 280 259 239 221 204 188 174 161 149 138 127 118 109 101 93 87 80 74 69 64 59 55 51 47 "
    "44 41 38 35 33 30 28 26 24 23 21 20 18 17 16 15 14 13 12 11 10 10 9 8 8 7 7 6 6 5 5 5 4 4 4 4 3 3 3 3 3 2 2 "
    "2 2 2 2 2 2 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 "
    "0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 "
)

# Elipsy MacAdama (1 krok SDCM) wg ANSI C78.377: CCT [K] -> (półoś a, półoś b, kąt [°])
_SDCM_ELLIPSES = (
    (2700.0, 0.00270, 0.00140, 53.70),
    (3000.0, 0.00278, 0.00136, 53.22),
    (3500.0, 0.00309, 0.00138, 54.00),
    (4100.0, 0.00313, 0.00134, 53.72),
    (5000.0, 0.00274, 0.00118, 59.62),
    (6500.0, 0.00223, 0.00095, 58.57),
)


def sdcm_ellipse_for_cct(cct: float) -> Tuple[float, float, float]:
    """Zwraca (a, b, kąt) elipsy 1 SDCM dla CCT; między punktami tablicy interpoluje liniowo w miredach."""
    mired = 1.0e6 / max(1000.0, float(cct))
    rows = sorted((1.0e6 / c, a, b, ang) for c, a, b, ang in _SDCM_ELLIPSES)
    xs = [row[0] for row in rows]
    return tuple(float(np.interp(mired, xs, [row[k] for row in rows])) for k in (1, 2, 3))


def wavelength_to_rgb(wl: float) -> Tuple[float, float, float]:
    """Konwertuje długość fali [nm] (380-780) na przybliżony kolor sRGB (0..1)."""
    gamma = 0.80
    if 380 <= wl < 440:
        r, g, b = -(wl - 440.0) / (440.0 - 380.0), 0.0, 1.0
    elif 440 <= wl < 490:
        r, g, b = 0.0, (wl - 440.0) / (490.0 - 440.0), 1.0
    elif 490 <= wl < 510:
        r, g, b = 0.0, 1.0, -(wl - 510.0) / (510.0 - 490.0)
    elif 510 <= wl < 580:
        r, g, b = (wl - 510.0) / (580.0 - 510.0), 1.0, 0.0
    elif 580 <= wl < 645:
        r, g, b = 1.0, -(wl - 645.0) / (645.0 - 580.0), 0.0
    elif 645 <= wl <= 780:
        r, g, b = 1.0, 0.0, 0.0
    else:
        r = g = b = 0.0

    if 380 <= wl < 420:
        factor = 0.3 + 0.7 * (wl - 380.0) / (420.0 - 380.0)
    elif 420 <= wl <= 700:
        factor = 1.0
    elif 700 < wl <= 780:
        factor = 0.3 + 0.7 * (780.0 - wl) / (780.0 - 700.0)
    else:
        factor = 0.0

    r = (r * factor) ** gamma if r > 0 else 0.0
    g = (g * factor) ** gamma if g > 0 else 0.0
    b = (b * factor) ** gamma if b > 0 else 0.0
    return (float(np.clip(r, 0, 1)), float(np.clip(g, 0, 1)), float(np.clip(b, 0, 1)))


def _safe_float(val) -> Optional[float]:
    if val is None:
        return None
    try:
        s = str(val).strip()
        if not s or s.lower() in ("under", "over", "nan", "none"):
            return None
        return float(s.replace(",", "."))
    except Exception:
        return None


def _fmt_opt(val: Optional[float], spec: str, fallback: str = "N/D") -> str:
    if val is None:
        return fallback
    try:
        f = float(val)
        if not math.isfinite(f):
            return fallback
        return format(f, spec)
    except Exception:
        return fallback


def _fmt_lux(val: Optional[float], fallback: str = "N/D") -> str:
    """Formatuje natężenie oświetlenia z podwyższoną precyzją dla niskich poziomów (< 1 lx -> .3f, < 10 lx -> .2f)."""
    if val is None:
        return fallback
    try:
        f = float(val)
        if not math.isfinite(f):
            return fallback
        if abs(f) < 1.0:
            return f"{f:.3f}"
        if abs(f) < 10.0:
            return f"{f:.2f}"
        return f"{f:.1f}"
    except Exception:
        return fallback


def _to_16_bin_array(raw, fallback: Optional[np.ndarray] = None) -> np.ndarray:
    if raw is None:
        return np.zeros(16, dtype=float) if fallback is None else fallback.copy()
    try:
        if isinstance(raw, dict):
            keys = sorted(
                raw.keys(),
                key=lambda k: int(str(k).lstrip("hHjJ")) if str(k).lstrip("hHjJ").isdigit() else str(k),
            )
            arr = np.array([float(raw[k]) for k in keys], dtype=float)
        else:
            arr = np.asarray(raw, dtype=float).ravel()
        if len(arr) == 16 and np.all(np.isfinite(arr)):
            return arr
    except Exception:
        pass
    return np.zeros(16, dtype=float) if fallback is None else fallback.copy()


def _sanitize_filename(name: str) -> str:
    cleaned = "".join("_" if ch in r'\/:*?"<>|' or ord(ch) < 32 else ch for ch in str(name)).strip()
    return cleaned or "pomiar"


def _sanitize_folder_name(name: str, fallback: str = "Nowy_Projekt") -> str:
    cleaned = "".join("_" if ch in r'\/:*?"<>|' else ch for ch in str(name or "")).strip(" .")
    if not cleaned:
        return fallback
    reserved = {
        "CON", "PRN", "AUX", "NUL",
        *(f"COM{i}" for i in range(1, 10)),
        *(f"LPT{i}" for i in range(1, 10)),
    }
    if cleaned.upper() in reserved:
        cleaned = f"{cleaned}_projekt"
    return cleaned


# ==============================================================================
# FUNKCJE POMOCNICZE BEZPIECZEŃSTWA (URL, XML, ZIP, CSV, ŚCIEŻKI SYSTEMOWE)
# ==============================================================================
MAX_MANIFEST_BYTES = 5 * 1024 * 1024          # 5 MB max dla manifestów JSON / SHA256SUMS
MAX_UPDATE_DOWNLOAD_BYTES = 500 * 1024 * 1024 # 500 MB max dla paczki aktualizacji
MAX_ZIP_EXTRACT_BYTES = 1024 * 1024 * 1024    # 1 GB max po rozpakowaniu (ochrona Zip Bomb)
MAX_ZIP_EXTRACT_FILES = 10000
MAX_GL_RESPONSE_BYTES = 4 * 1024 * 1024       # 4 MB max odpowiedzi z GL SPECTIS Wi-Fi
MAX_LOGO_FILE_BYTES = 10 * 1024 * 1024        # 10 MB max dla pliku logo
MAX_PROJECT_FILE_BYTES = 400 * 1024 * 1024    # 400 MB max dla importowanego projektu JSON/CSV
MAX_TEMPLATE_FILE_BYTES = 2 * 1024 * 1024     # 2 MB max dla szablonu raportu
MAX_CONFIG_FILE_BYTES = 2 * 1024 * 1024       # 2 MB max dla plików konfiguracyjnych JSON
MAX_IMPORT_MEASUREMENTS = 20000               # Max liczba pomiarów na pojedynczy import JSON/CSV
MAX_HTTPS_REDIRECTS = 5                       # Max liczba przekierowań HTTPS

_HOSTNAME_RE = re.compile(
    r"^[A-Za-z0-9](?:[A-Za-z0-9-]{0,61}[A-Za-z0-9])?(?:\.[A-Za-z0-9](?:[A-Za-z0-9-]{0,61}[A-Za-z0-9])?)*$"
)
_SAFE_INF_NAME_RE = re.compile(r"^[A-Za-z0-9_.-]+\.inf$", re.IGNORECASE)
_SAFE_INSTANCE_ID_RE = re.compile(r"^[A-Za-z0-9_\\&-]{10,220}$")
_SHA256_HEX_RE = re.compile(r"^[0-9a-fA-F]{64}$")
_HEX_COLOR_RE = re.compile(r"^#[0-9a-fA-F]{6}$")
_DRIVER_OUT_NAME_RE = re.compile(r"^sekoniclab_drv_[0-9a-f]{24}\.json$")
_XML_UNSAFE_DTD_RE = re.compile(r"<!\s*(?:DOCTYPE|ENTITY)\b", re.IGNORECASE)


def _is_non_public_ip(ip_obj) -> bool:
    return bool(
        ip_obj.is_private
        or ip_obj.is_loopback
        or ip_obj.is_link_local
        or ip_obj.is_multicast
        or ip_obj.is_reserved
        or ip_obj.is_unspecified
    )


def _is_disallowed_public_ip_literal(hostname: str) -> bool:
    """Zwraca True, jeśli host jest literalnym adresem prywatnym/loopback/link-local/multicast (ochrona SSRF)."""
    h = str(hostname or "").strip().lower().strip("[]").rstrip(".")
    if h in ("localhost", "localhost.localdomain") or h.endswith(".localhost"):
        return True
    try:
        return _is_non_public_ip(ipaddress.ip_address(h))
    except ValueError:
        pass
    # Skrócone i liczbowe zapisy IPv4 (127.1, 2130706433, 0x7f000001), które system traktuje jak zwykły adres
    if re.fullmatch(r"(?:0x[0-9a-f]+|[0-9]+)(?:\.(?:0x[0-9a-f]+|[0-9]+)){0,3}", h):
        try:
            return _is_non_public_ip(ipaddress.IPv4Address(socket.inet_aton(h)))
        except (OSError, ValueError):
            return True
    return False


def _resolves_to_non_public_ip(hostname: str) -> bool:
    """Sprawdza adresy, na które wskazuje nazwa hosta. Brak odpowiedzi DNS nie blokuje (np. sieć z serwerem proxy)."""
    try:
        infos = socket.getaddrinfo(str(hostname or "").strip("[]"), 443, type=socket.SOCK_STREAM)
    except (OSError, UnicodeError):
        return False
    for info in infos:
        try:
            if _is_non_public_ip(ipaddress.ip_address(str(info[4][0]).split("%")[0])):
                return True
        except ValueError:
            continue
    return False


def _require_https_url(url: str, *, allow_private_hosts: bool = False) -> str:
    """Wymusza poprawny adres HTTPS bez znaków sterujących, danych logowania i opcjonalnie bez hostów prywatnych."""
    clean = str(url or "").strip()
    if not clean or any(ch.isspace() or ord(ch) < 32 for ch in clean):
        raise ValueError("Adres URL jest pusty lub zawiera niedozwolone znaki.")
    parsed = urllib.parse.urlparse(clean)
    if parsed.scheme.lower() != "https":
        raise ValueError(f"Dozwolony jest wyłącznie bezpieczny protokół HTTPS (otrzymano: '{parsed.scheme or 'brak'}').")
    if not parsed.netloc or not parsed.hostname:
        raise ValueError("Niepoprawny adres hosta w URL HTTPS.")
    if parsed.username is not None or parsed.password is not None:
        raise ValueError("Adres URL nie może zawierać osadzonych danych logowania (user:pass@).")
    if not allow_private_hosts and _is_disallowed_public_ip_literal(parsed.hostname):
        raise ValueError(f"Odrzucono adres lokalny/wewnętrzny w żądaniu HTTPS (ochrona SSRF): '{parsed.hostname}'.")
    return clean


class _HttpsOnlyRedirectHandler(urllib.request.HTTPRedirectHandler):
    """Wymusza HTTPS (blokuje downgrade HTTPS->HTTP/FTP/file) i ochronę SSRF na każdym przekierowaniu."""
    max_redirections = MAX_HTTPS_REDIRECTS

    def __init__(self, *, allow_private_hosts: bool = False):
        super().__init__()
        self._allow_private_hosts = allow_private_hosts

    def redirect_request(self, req, fp, code, msg, headers, newurl):
        abs_url = urllib.parse.urljoin(req.full_url, str(newurl or "").strip())
        try:
            safe_target = _require_https_url(abs_url, allow_private_hosts=self._allow_private_hosts)
        except ValueError as exc:
            raise urllib.error.HTTPError(
                abs_url, code, f"Zablokowano niebezpieczne przekierowanie: {exc}", headers, fp
            )
        if not self._allow_private_hosts and _resolves_to_non_public_ip(urllib.parse.urlparse(safe_target).hostname or ""):
            raise urllib.error.HTTPError(
                abs_url, code, "Zablokowano przekierowanie do sieci lokalnej.", headers, fp
            )
        return super().redirect_request(req, fp, code, msg, headers, safe_target)


def _https_urlopen(req: urllib.request.Request, *, timeout: float = 15, allow_private_hosts: bool = False):
    """Otwiera żądanie HTTPS z twardą weryfikacją każdego skoku przekierowania (bez downgrade do HTTP)."""
    safe_url = _require_https_url(req.full_url, allow_private_hosts=allow_private_hosts)
    host = urllib.parse.urlparse(safe_url).hostname or ""
    if not allow_private_hosts and _resolves_to_non_public_ip(host):
        raise ValueError(f"Odrzucono adres wskazujący na sieć lokalną (ochrona SSRF): '{host}'.")
    opener = urllib.request.build_opener(_HttpsOnlyRedirectHandler(allow_private_hosts=allow_private_hosts))
    return opener.open(req, timeout=timeout)


def _validate_local_host(host: str, *, private_ip_only: bool = False) -> str:
    """Waliduje adres IPv4/IPv6 lub nazwę hosta RFC-1123 (blokuje wstrzyknięcie ścieżek/URL)."""
    clean = str(host or "").strip()
    if not clean or len(clean) > 253 or any(ch.isspace() or ord(ch) < 32 for ch in clean):
        raise ValueError("Niepoprawny adres IP / hosta.")
    try:
        ip_obj = ipaddress.ip_address(clean)
        if private_ip_only and (
            (not ip_obj.is_private) or ip_obj.is_loopback or ip_obj.is_link_local or ip_obj.is_multicast or ip_obj.is_unspecified
        ):
            raise ValueError(f"Skanowanie dozwolone jest wyłącznie dla prywatnych adresów LAN (RFC-1918): '{clean}'.")
        return clean
    except ValueError as exc:
        if private_ip_only and "RFC-1918" in str(exc):
            raise
    if (not private_ip_only) and _HOSTNAME_RE.match(clean):
        return clean
    raise ValueError(f"Niedozwolony format adresu IP / hosta: '{clean}'.")


def _finite_float(val, default: float = 0.0) -> float:
    """Konwertuje wartość na skończony float (blokuje NaN/Inf z niezweryfikowanego JSON/CSV)."""
    try:
        f = float(val)
        return f if math.isfinite(f) else float(default)
    except Exception:
        return float(default)


def _safe_hex_color(val: object, fallback: str = "#E3E3E3") -> str:
    s = str(val or "").strip()
    return s.upper() if _HEX_COLOR_RE.match(s) else fallback


def _safe_read_json_file(path: Path, *, max_bytes: int = MAX_CONFIG_FILE_BYTES):
    """Bezpiecznie odczytuje plik JSON (regularny plik, brak symlinku, limit rozmiaru)."""
    if not path or not path.exists() or path.is_symlink() or not path.is_file():
        return None
    if path.stat().st_size > max_bytes:
        raise ValueError(f"Plik '{path.name}' przekracza dozwolony rozmiar ({max_bytes // (1024 * 1024)} MB).")
    return json.loads(path.read_text(encoding="utf-8-sig"))


def _safe_xml_fromstring(xml_text: str) -> ET.Element:
    """Parsuje XML z ochroną przed DTD/XXE/Billion Laughs oraz limitem rozmiaru."""
    if not isinstance(xml_text, str) or len(xml_text.encode("utf-8", errors="ignore")) > MAX_GL_RESPONSE_BYTES:
        raise ValueError("Dokument XML przekracza dopuszczalny rozmiar.")
    if _XML_UNSAFE_DTD_RE.search(xml_text):
        raise ValueError("Odrzucono XML zawierający niedozwoloną deklarację DOCTYPE/ENTITY.")
    return ET.fromstring(xml_text)


def _safe_extract_zip(
    zip_path: Path,
    dest_dir: Path,
    *,
    max_files: int = MAX_ZIP_EXTRACT_FILES,
    max_total_bytes: int = MAX_ZIP_EXTRACT_BYTES,
) -> None:
    """Bezpiecznie rozpakowuje archiwum ZIP (ochrona przed Zip Slip, symlinkami i Zip Bomb)."""
    dest_root = dest_dir.resolve()
    dest_root.mkdir(parents=True, exist_ok=True)
    total_written = 0

    with zipfile.ZipFile(zip_path, "r") as zf:
        infos = zf.infolist()
        if len(infos) > max_files:
            raise RuntimeError(f"Archiwum ZIP zawiera zbyt wiele plików ({len(infos)} > {max_files}).")

        for info in infos:
            fname = info.filename
            if not fname:
                continue
            mode = (info.external_attr >> 16) & 0o170000
            if mode == stat.S_IFLNK:
                raise RuntimeError(f"Archiwum ZIP zawiera niedozwolone dowiązanie symboliczne: {fname}")
            norm = fname.replace("\\", "/")
            if norm.startswith("/") or re.match(r"^[A-Za-z]:", norm):
                raise RuntimeError(f"Archiwum ZIP zawiera niedozwoloną ścieżkę bezwzględną: {fname}")

            target = (dest_root / norm).resolve()
            if not target.is_relative_to(dest_root):
                raise RuntimeError(f"Wykryto próbę Zip Slip w archiwum ZIP: {fname}")

            if info.is_dir() or norm.endswith("/"):
                target.mkdir(parents=True, exist_ok=True)
                continue

            target.parent.mkdir(parents=True, exist_ok=True)
            with zf.open(info, "r") as src_f, target.open("wb") as dst_f:
                while True:
                    chunk = src_f.read(65536)
                    if not chunk:
                        break
                    total_written += len(chunk)
                    if total_written > max_total_bytes:
                        raise RuntimeError("Archiwum ZIP przekracza bezpieczny limit rozmiaru po rozpakowaniu.")
                    dst_f.write(chunk)


def _csv_safe_cell(val: str) -> str:
    """Neutralizuje CSV Formula Injection (=, +, -, @, TAB, CR) w polach tekstowych."""
    s = str(val or "").replace("\r", " ").replace("\n", " ")
    stripped = s.lstrip()
    if not stripped:
        return s
    try:
        float(stripped.replace(",", "."))
        return s
    except ValueError:
        pass
    if stripped[0] in ("=", "+", "-", "@") or s[0] in ("\t", "\r"):
        return "'" + s
    return s


def _csv_unescape_cell(val: str) -> str:
    """Odwraca _csv_safe_cell przy imporcie (usuwa apostrof dodany przed znakiem formuły)."""
    s = str(val or "")
    if len(s) > 1 and s[0] == "'" and s[1:].lstrip()[:1] in ("=", "+", "-", "@"):
        return s[1:]
    return s


def _atomic_write(path, write_fn, *, encoding: str = "utf-8", errors: Optional[str] = None, newline: Optional[str] = None) -> None:
    """
    Zapisuje plik tekstowy przez plik tymczasowy w tym samym katalogu i podmianę na końcu.
    Gdy zapis się nie uda (brak miejsca, plik otwarty w Excelu), dotychczasowy plik zostaje nienaruszony.
    """
    dest = Path(path)
    tmp = dest.with_name(f".{dest.name[:80]}.{secrets.token_hex(4)}.tmp")
    try:
        with open(tmp, "w", encoding=encoding, errors=errors, newline=newline) as f:
            write_fn(f)
        os.replace(tmp, dest)
    except BaseException:
        try:
            tmp.unlink(missing_ok=True)
        except OSError:
            pass
        raise


def _breakable_path(path: object) -> str:
    """Ścieżka, którą etykieta może złamać w dowolnym miejscu. Bez tego długa nazwa folderu rozpycha cały panel."""
    return "\u200b".join(str(path))


def _fit_figure_margins(fig):
    """Ustawia marginesy wykresu w pikselach ekranu, żeby tytuł i opisy osi mieściły się przy każdej wielkości okna.

    Figure.clear() przywraca marginesy domyślne, a te podane jako ułamek ucinały opis osi w niskim oknie.
    """
    left, right, top, bottom, gap_x, gap_y = fig.margins_px
    width, height = fig.get_size_inches() * 100.0
    kx = min(1.0, 0.7 * width / (left + right))
    ky = min(1.0, 0.7 * height / (top + bottom))
    grid = fig.axes[0].get_subplotspec().get_gridspec() if fig.axes else None
    cols, rows = (grid.ncols, grid.nrows) if grid is not None else (1, 1)
    free_w = width - (left + right) * kx
    free_h = height - (top + bottom) * ky
    gap_x = min(gap_x, 0.3 * free_w)
    gap_y = min(gap_y, 0.3 * free_h / rows)
    fig.subplots_adjust(
        left=left * kx / width, right=1.0 - right * kx / width,
        top=1.0 - top * ky / height, bottom=bottom * ky / height,
        wspace=gap_x * cols / (free_w - gap_x * (cols - 1)),
        hspace=gap_y * rows / (free_h - gap_y * (rows - 1)),
    )
    # Tytuł szerszy niż jego wykres z marginesem zmniejsza się, zamiast nachodzić na sąsiedni
    slot = (free_w - gap_x * (cols - 1)) / cols + 2.0 * right * kx
    for ax in fig.axes:
        if ax.get_title():
            full_size = ax.__dict__.setdefault("_title_full_size", ax.title.get_fontsize())
            ax.title.set_fontsize(full_size)
            title_width = ax.title.get_window_extent().width * 100.0 / fig.dpi
            if title_width > slot:
                ax.title.set_fontsize(max(6.0, full_size * slot / title_width))


def _log_html(msg: str) -> str:
    """Tekst z urządzenia lub sieci do okna logu: QTextEdit.append() inaczej zinterpretowałby HTML z odpowiedzi."""
    return html.escape(str(msg), quote=False).replace("\n", "<br>")


def _run_text(args: List[str], timeout: float) -> subprocess.CompletedProcess:
    """Uruchamia narzędzie systemowe i czyta tekst w kodowaniu konsoli (na polskim Windows CP852, nie CP1250)."""
    return subprocess.run(
        args,
        capture_output=True,
        encoding="oem" if sys.platform == "win32" else "utf-8",
        errors="replace",
        timeout=timeout,
        creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0),
    )


def _win_system_root() -> Path:
    """Pobiera zaufaną ścieżkę katalogu Windows z WinAPI GetSystemWindowsDirectoryW (nie ufa zmiennej %SystemRoot%)."""
    if sys.platform == "win32":
        try:
            import ctypes
            buf = ctypes.create_unicode_buffer(260)
            n = ctypes.windll.kernel32.GetSystemWindowsDirectoryW(buf, len(buf))
            if n and 0 < n < len(buf):
                p = Path(buf.value)
                if p.is_absolute() and p.exists():
                    return p.resolve()
        except Exception:
            pass
    return Path(os.environ.get("SystemRoot", r"C:\Windows"))


def _win_system32_exe(rel_path: str) -> str:
    r"""Zwraca bezwzględną ścieżkę do narzędzia/DLL w <Windows>\System32 (ochrona przed PATH/env hijacking)."""
    return str(_win_system_root() / "System32" / rel_path)


def _private_app_tmp_dir() -> Path:
    """Zwraca prywatny katalog tymczasowy aplikacji (zamiast współdzielonego %TEMP%)."""
    d = (_app_base_dir() / "tmp").resolve()
    d.mkdir(parents=True, exist_ok=True)
    try:
        os.chmod(d, 0o700)
    except Exception:
        pass
    return d


def _cleanup_stale_tmp_dirs(max_age_s: float = 86400.0) -> None:
    """Usuwa stare katalogi tymczasowe aktualizacji (sekoniclab_dl_*, sekoniclab_upd_*, sekoniclab_rollback_*)."""
    try:
        root = _private_app_tmp_dir()
        now = time.time()
        for entry in root.iterdir():
            if not entry.is_dir() or entry.is_symlink():
                continue
            if not entry.name.startswith(("sekoniclab_dl_", "sekoniclab_upd_", "sekoniclab_rollback_")):
                continue
            try:
                if (now - entry.stat().st_mtime) > max_age_s:
                    shutil.rmtree(entry, ignore_errors=True)
            except Exception:
                continue
    except Exception:
        pass


def _is_safe_inf_filename(name: str) -> bool:
    s = str(name or "").strip()
    return bool(s and ".." not in s and "/" not in s and "\\" not in s and _SAFE_INF_NAME_RE.match(s))


def _is_safe_sekonic_instance_id(instance_id: str) -> bool:
    s = str(instance_id or "").strip()
    return bool(
        s
        and ".." not in s
        and s.upper().startswith("USB\\VID_0A41&PID_7003")
        and _SAFE_INSTANCE_ID_RE.match(s)
    )


def _validate_logo_file(p: Path) -> Optional[Path]:
    """Weryfikuje bezpieczny plik obrazu logo (regularny plik, brak symlinku, PNG/JPG, <= 10 MB)."""
    try:
        if not p or not p.exists() or p.is_symlink() or not p.is_file():
            return None
        if p.suffix.lower() not in (".png", ".jpg", ".jpeg"):
            return None
        if p.stat().st_size > MAX_LOGO_FILE_BYTES:
            return None
        return p.resolve()
    except Exception:
        return None


def _is_windows_installed_app() -> bool:
    """Sprawdza, czy aplikacja Windows działa z instalacji (Inno Setup / Program Files / brak praw zapisu obok .exe)."""
    if sys.platform != "win32" or not getattr(sys, "frozen", False):
        return False
    exe_dir = Path(sys.executable).resolve().parent
    if (exe_dir / "unins000.exe").exists():
        return True
    low = str(exe_dir).lower()
    if "\\program files\\" in low or "\\program files (x86)\\" in low:
        return True
    try:
        probe = exe_dir / f".sekoniclab_wtest_{os.getpid()}"
        probe.write_text("ok", encoding="utf-8")
        probe.unlink(missing_ok=True)
        return False
    except Exception:
        return True


def _app_base_dir() -> Path:
    """Katalog zapisu konfiguracji (macOS: Application Support, Windows instalator: %LOCALAPPDATA%\\SekonicLAB, portable: obok .exe)."""
    if getattr(sys, "frozen", False):
        if sys.platform == "darwin":
            cfg_dir = Path.home() / "Library" / "Application Support" / "SekonicLAB"
            try:
                cfg_dir.mkdir(parents=True, exist_ok=True)
            except Exception:
                pass
            return cfg_dir
        if sys.platform == "win32" and _is_windows_installed_app():
            local_app = os.environ.get("LOCALAPPDATA")
            cfg_dir = (Path(local_app) / "SekonicLAB") if local_app else (Path.home() / "AppData" / "Local" / "SekonicLAB")
            try:
                cfg_dir.mkdir(parents=True, exist_ok=True)
            except Exception:
                pass
            return cfg_dir
        return Path(sys.executable).resolve().parent
    return Path(__file__).resolve().parent


def _default_export_base_dir() -> Path:
    """Domyślny katalog bazowy dla eksportów (macOS .app oraz Windows instalator: ~/Documents/SekonicLAB, portable: obok .exe)."""
    if getattr(sys, "frozen", False) and (sys.platform == "darwin" or _is_windows_installed_app()):
        docs_dir = Path.home() / "Documents" / "SekonicLAB"
        try:
            docs_dir.mkdir(parents=True, exist_ok=True)
        except Exception:
            pass
        return docs_dir
    return _app_base_dir()


def _bundle_resource_dir() -> Path:
    """Katalog zasobów spakowanych z aplikacją (sys._MEIPASS w PyInstaller lub katalog skryptu)."""
    meipass = getattr(sys, "_MEIPASS", None)
    if meipass:
        return Path(meipass).resolve()
    if getattr(sys, "frozen", False):
        return Path(sys.executable).resolve().parent
    return Path(__file__).resolve().parent


# Logo OGSON fixtures studio (PNG 360 x 128 px, wyświetlane w Setup w połowie tej szerokości)
OGSON_LOGO_WIDTH = 180
OGSON_LOGO_PNG_B64 = (
    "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"
)


def _ogson_logo_pixmap(dpr: float) -> QPixmap:
    """Logo zmniejszone do rozmiaru z zakładki Setup, ostre także przy skalowaniu ekranu."""
    source = QPixmap()
    source.loadFromData(base64.b64decode(OGSON_LOGO_PNG_B64), "PNG")
    pix = source.scaledToWidth(round(OGSON_LOGO_WIDTH * dpr), Qt.SmoothTransformation)
    pix.setDevicePixelRatio(dpr)
    return pix


_SWATCH_ICON_CACHE: Dict[Tuple[str, int], QIcon] = {}


def _make_color_swatch_icon(hex_color: str, size: int = 12) -> QIcon:
    key = (hex_color, size)
    cached = _SWATCH_ICON_CACHE.get(key)
    if cached is not None:
        return cached
    pm = QPixmap(size, size)
    pm.fill(Qt.transparent)
    painter = QPainter(pm)
    painter.setRenderHint(QPainter.Antialiasing)
    painter.setBrush(QColor(hex_color))
    painter.setPen(QColor("#E3E3E3"))
    painter.drawRoundedRect(1, 1, size - 2, size - 2, 3, 3)
    painter.end()
    icon = QIcon(pm)
    if len(_SWATCH_ICON_CACHE) < 1024:
        _SWATCH_ICON_CACHE[key] = icon
    return icon


def _contrast_color_on_white(hex_color: str) -> str:
    """Zapewnia czytelny kontrast koloru linii/słupków na białym tle raportu."""
    try:
        s = (hex_color or "").lstrip("#")
        if len(s) != 6:
            return "#1F2937"
        r = int(s[0:2], 16) / 255.0
        g = int(s[2:4], 16) / 255.0
        b = int(s[4:6], 16) / 255.0
        lum = 0.2126 * r + 0.7152 * g + 0.0722 * b
        if lum > 0.68:
            scale = 0.52 / max(lum, 1e-6)
            r = max(0.0, min(1.0, r * scale))
            g = max(0.0, min(1.0, g * scale))
            b = max(0.0, min(1.0, b * scale))
            return f"#{int(round(r * 255)):02X}{int(round(g * 255)):02X}{int(round(b * 255)):02X}"
        return f"#{s.upper()}"
    except Exception:
        return "#1F2937"


# ==============================================================================
# STRUKTURA DANYCH POJEDYNCZEGO POMIARU
# ==============================================================================
@dataclass
class MeasurementResult:
    index: int
    timestamp: str
    elapsed_s: float
    source_label: str
    wavelengths: np.ndarray
    spd: np.ndarray
    lux: float
    foot_candles: float
    irradiance_mw_m2: float
    ppfd: float
    eppfd: float
    band_blue_pct: float
    band_green_pct: float
    band_red_pct: float
    band_far_red_pct: float
    melanopic_edi_lx: float
    mp_ratio: float
    sp_ratio: float
    cct: float
    duv: float
    cci_text: str
    cci_numeric: float
    peak_wl: float
    centroid_wl: float
    dominant_wl: float
    excitation_purity_pct: float
    fwhm_nm: float
    cie_x: float
    cie_y: float
    cie_u_prime: float
    cie_v_prime: float
    XYZ: Tuple[float, float, float]
    ra: Optional[float]
    cri_samples: Dict[int, float]
    tlci: Optional[float]
    ssit: Optional[float]
    ssid: Optional[float]
    ssi_ref: Optional[float]
    tm30_rf: Optional[float]
    tm30_rg: Optional[float]
    tm30_rcs: np.ndarray
    tm30_rhs: np.ndarray
    tm30_rfs: np.ndarray
    qa_pass: Optional[bool] = None
    qa_reasons: str = ""
    status_note: str = ""
    metric_notes: str = ""
    name: str = ""
    visible: bool = True
    color: str = ""
    gl_data: Optional[dict] = None   # tylko GL SPECTIS: surowe widmo, stan urządzenia i wskaźniki z miernika (build_gl_data)


def qa_label(res: "MeasurementResult", empty: str = "") -> str:
    """PASS / FAIL, a gdy kontrola QA jest wyłączona — pusty znacznik zamiast udawanego PASS."""
    if res.qa_pass is None:
        return empty
    return "PASS" if res.qa_pass else "FAIL"


class ColorimetryEngine:
    def __init__(self):
        self.cmfs = colour.MSDS_CMFS["CIE 1931 2 Degree Standard Observer"].copy().align(SHAPE_1NM)
        self.sd_ref_tungsten = colour.sd_blackbody(3200.0, SHAPE_1NM)
        self.sd_ref_d55 = colour.SDS_ILLUMINANTS["D55"].copy().align(SHAPE_1NM)
        self.sd_d65 = colour.SDS_ILLUMINANTS["D65"].copy().align(SHAPE_1NM)
        self._ref_tungsten_vals = np.asarray(self.sd_ref_tungsten.values, dtype=float)
        self._ref_d55_vals = np.asarray(self.sd_ref_d55.values, dtype=float)
        self._y_bar = np.asarray(self.cmfs.values[:, 1], dtype=float)

        xyz_locus = np.asarray(self.cmfs.values, dtype=float)
        sums = np.sum(xyz_locus, axis=1, keepdims=True)
        sums = np.where(sums <= 0, 1.0, sums)
        self.locus_xy = xyz_locus[:, :2] / sums
        self.closed_locus_xy = np.vstack([self.locus_xy, self.locus_xy[0]])
        self._cie_full_extent = (0.0, 0.78, 0.0, 0.88)
        self._cie_full_rgb = self.build_cie_background_rgb(*self._cie_full_extent, width=360, height=400)
        self._cct_xy_cache: Dict[int, Tuple[float, float]] = {}
        self._ref_spd_cache: Dict[int, np.ndarray] = {}

        # Prekalkulacja krzywej Planckian Locus oraz współrzędnych etykiet CCT (raz przy starcie)
        planck_ccts = np.linspace(2000.0, 15000.0, 80)
        self.planck_pts = np.array([self.cct_to_xy(float(c)) for c in planck_ccts], dtype=float)
        self.cct_label_coords: Dict[int, Tuple[float, float]] = {
            cct_val: self.cct_to_xy(float(cct_val))
            for cct_val in (2700, 3200, 4000, 5600, 6500)
        }

        # Prekalkulacja 1D paska tęczy widma 380-780 nm (1 obiekt imshow zamiast 200 fill_between)
        self.spd_rainbow_rgb = np.array(
            [wavelength_to_rgb(float(w)) for w in WAVELENGTHS], dtype=float
        ).reshape(1, len(WAVELENGTHS), 3)

        self.v_prime = self._build_scotopic_curve()
        self.s_mel = self._build_melanopic_curve()

        d65_vals = np.asarray(self.sd_d65.values, dtype=float)
        d65_lux = float(colour.sd_to_XYZ(self.sd_d65, cmfs=self.cmfs, k=683.002)[1])
        d65_mel_raw = float(np.sum(d65_vals * self.s_mel))
        self.mel_k_factor = (d65_lux / d65_mel_raw) if d65_mel_raw > 0 else 1.0

        # Jednorazowe wyszukanie funkcji jakościowych z colour-science
        self._cri_fn = self._resolve_colour_callable("colour_rendering_index")
        self._ssi_fn = self._resolve_colour_callable("spectral_similarity_index", submodules=("quality", "quality.ssi"))
        self._tlci_fn = self._resolve_colour_callable(
            "television_lighting_consistency_index", "tlci", submodules=("quality", "quality.tlci")
        )
        self._cfi_fn = self._resolve_colour_callable(
            "colour_fidelity_index", submodules=("quality", "quality.cfi2017", "quality.tm2018")
        )
        self._tm30_fn = self._resolve_colour_callable(
            "colour_fidelity_index_ANSIIESTM3018", submodules=("quality", "quality.tm2018")
        )

    @staticmethod
    def _resolve_colour_callable(*names: str, submodules: Tuple[str, ...] = ("quality",)):
        for n in names:
            fn = getattr(colour, n, None)
            if callable(fn):
                return fn
        for sub in submodules:
            mod_sub = getattr(colour, sub, None)
            if mod_sub is None:
                try:
                    import importlib
                    mod_sub = importlib.import_module(f"colour.{sub}")
                except Exception:
                    mod_sub = None
            if mod_sub is not None:
                for n in names:
                    fn = getattr(mod_sub, n, None)
                    if callable(fn):
                        return fn
        return None

    @staticmethod
    def _build_scotopic_curve() -> np.ndarray:
        """Zwraca znormalizowaną funkcję skuteczności widmowej widzenia skotopowego V'(λ) (CIE 1951)."""
        if "CIE 1951 Scotopic Standard Observer" in colour.SDS_LEFS:
            sd_sc = colour.SDS_LEFS["CIE 1951 Scotopic Standard Observer"].copy().align(SHAPE_1NM)
            return np.asarray(sd_sc.values, dtype=float)
        return np.exp(-0.5 * ((WAVELENGTHS - 507.0) / 46.5) ** 2)

    @staticmethod
    def _build_melanopic_curve() -> np.ndarray:
        """Zwraca tablicową krzywą czułości melanopsyny s_mel(λ) wg CIE S 026:2018."""
        return np.array(_S_MEL_1E6.split(), dtype=float) * 1e-6

    @staticmethod
    def _compute_fwhm(wl: np.ndarray, spd: np.ndarray) -> float:
        max_val = float(np.max(spd))
        if max_val <= 0:
            return 0.0
        half = max_val * 0.5
        above = np.where(spd >= half)[0]
        if len(above) < 2:
            return 0.0
        return float(wl[above[-1]] - wl[above[0]])

    def analyze(
        self,
        wavelengths: np.ndarray,
        spd_raw: np.ndarray,
        index: int,
        elapsed_s: float,
        source_label: str,
        dark_spd: Optional[np.ndarray] = None,
        baseline_sd: Optional[colour.SpectralDistribution] = None,
        reference_lux: Optional[float] = None,
        status_note: str = "",
        name: str = "",
        color: str = "",
    ) -> MeasurementResult:
        # Interpolacja na siatkę 380-780 nm co 1 nm (z oczyszczeniem NaN/Inf)
        wls_in = np.asarray(wavelengths, dtype=float)
        spd_in = np.where(np.isfinite(spd_raw), np.asarray(spd_raw, dtype=float), 0.0)
        if len(wls_in) >= 2 and len(wls_in) == len(spd_in):
            spd_1nm = np.interp(WAVELENGTHS, wls_in, spd_in, left=0.0, right=0.0)
        else:
            spd_1nm = np.zeros(len(WAVELENGTHS), dtype=float)
        spd_1nm = np.maximum(spd_1nm, 0.0)

        # Automatyczne dopasowanie skali jednostek widma (np. mW/m^2/nm -> W/m^2/nm)
        # do fabrycznie skalibrowanego odczytu Lux z miernika Sekonic C-800
        if reference_lux is not None and math.isfinite(reference_lux) and reference_lux > 0 and float(np.max(spd_1nm)) > 0:
            sd_tmp = colour.SpectralDistribution(dict(zip(WAVELENGTHS, spd_1nm)), name="scale_tmp")
            lux_tmp = float(colour.sd_to_XYZ(sd_tmp, cmfs=self.cmfs, k=683.002)[1])
            if math.isfinite(lux_tmp) and lux_tmp > 0:
                spd_1nm = spd_1nm * (reference_lux / lux_tmp)

        if dark_spd is not None and len(dark_spd) == len(WAVELENGTHS):
            spd_sub = np.maximum(spd_1nm - dark_spd, 0.0)
            # Przy bardzo niskim natężeniu chroń pomiar przed całkowitym wyzerowaniem przez niezeskalowane tło
            if float(np.max(spd_sub)) > 0.0 or float(np.max(spd_1nm)) <= 0.0:
                spd_1nm = spd_sub

        spd_1nm = np.maximum(spd_1nm, 0.0)
        max_spd = float(np.max(spd_1nm))
        has_signal = math.isfinite(max_spd) and max_spd > 0.0

        # Widmo fizyczne (do Lux / irradiancji / PPFD / EDI)
        sd = colour.SpectralDistribution(
            dict(zip(WAVELENGTHS, spd_1nm if has_signal else np.full_like(WAVELENGTHS, 1e-12))),
            name=f"M_{index}",
        )
        # Widmo znormalizowane do piku = 1.0 (eliminuje błędy numeryczne/underflow przy bardzo niskim Lux)
        spd_norm = (spd_1nm / max_spd) if has_signal else np.ones_like(WAVELENGTHS, dtype=float)
        sd_norm = colour.SpectralDistribution(dict(zip(WAVELENGTHS, spd_norm)), name=f"M_{index}_norm")

        # XYZ i natężenie oświetlenia (lux i foot-candles)
        XYZ_raw = colour.sd_to_XYZ(sd, cmfs=self.cmfs, k=683.002)
        lux = float(XYZ_raw[1]) if (has_signal and math.isfinite(float(XYZ_raw[1]))) else 0.0
        if reference_lux is not None and math.isfinite(reference_lux) and reference_lux > 0 and lux <= 0:
            lux = float(reference_lux)
        fc = lux * 0.09290304

        # Chromatyczność liczona z widma znormalizowanego (stabilna numerycznie nawet poniżej 0.01 lx)
        XYZ_norm = colour.sd_to_XYZ(sd_norm, cmfs=self.cmfs, k=683.002)
        if has_signal and np.all(np.isfinite(XYZ_norm)) and float(np.sum(XYZ_norm)) > 0:
            xy = colour.XYZ_to_xy(XYZ_norm)
            uv_1976 = colour.Luv_to_uv(colour.XYZ_to_Luv(XYZ_norm))
            uv_1960 = colour.UCS_to_uv(colour.XYZ_to_UCS(XYZ_norm))
            XYZ = (float(XYZ_raw[0]), float(XYZ_raw[1]), float(XYZ_raw[2]))
        else:
            xy = np.array([0.3127, 0.3290], dtype=float)
            uv_1976 = np.array([0.1978, 0.4683], dtype=float)
            uv_1960 = np.array([0.1978, 0.3122], dtype=float)
            XYZ = (0.0, 0.0, 0.0)

        # Irradiancja [mW/m^2] (całka po 1 nm * 1000)
        irradiance_w_m2 = float(np.sum(spd_1nm))
        irradiance_mw_m2 = irradiance_w_m2 * 1000.0

        # PPFD [umol/(m^2*s)] dla PAR (400-700 nm) oraz ePPFD (400-750 nm)
        wl_m = WAVELENGTHS * 1e-9
        photon_flux_1nm = (spd_1nm * wl_m / (PLANCK_H * SPEED_OF_LIGHT * AVOGADRO_NA)) * 1e6

        mask_par = (WAVELENGTHS >= 400) & (WAVELENGTHS <= 700)
        mask_epar = (WAVELENGTHS >= 400) & (WAVELENGTHS <= 750)
        ppfd = float(np.sum(photon_flux_1nm[mask_par]))
        eppfd = float(np.sum(photon_flux_1nm[mask_epar]))

        # Udział pasm fotonowych B (400-500), G (500-600), R (600-700), FR (700-780)
        tot_400_780 = float(np.sum(photon_flux_1nm[WAVELENGTHS >= 400]))
        if tot_400_780 > 0:
            b_pct = float(np.sum(photon_flux_1nm[(WAVELENGTHS >= 400) & (WAVELENGTHS < 500)])) / tot_400_780 * 100.0
            g_pct = float(np.sum(photon_flux_1nm[(WAVELENGTHS >= 500) & (WAVELENGTHS < 600)])) / tot_400_780 * 100.0
            r_pct = float(np.sum(photon_flux_1nm[(WAVELENGTHS >= 600) & (WAVELENGTHS < 700)])) / tot_400_780 * 100.0
            fr_pct = float(np.sum(photon_flux_1nm[(WAVELENGTHS >= 700) & (WAVELENGTHS <= 780)])) / tot_400_780 * 100.0
        else:
            b_pct = g_pct = r_pct = fr_pct = 0.0

        # Metryki okołodobowe CIE S 026 (Melanopic EDI, M/P) i skotopowe (S/P)
        mel_edi = float(np.sum(spd_1nm * self.s_mel)) * self.mel_k_factor
        mp_ratio = (mel_edi / lux) if lux > 0 else 0.0
        scotopic_lm = float(np.sum(spd_1nm * self.v_prime)) * 1700.06
        sp_ratio = (scotopic_lm / lux) if lux > 0 else 0.0

        # CCT i Δuv z bezpiecznym fallbackiem dla słabego / zaszumionego sygnału niskiego natężenia
        cct, duv = 0.0, 0.0
        if has_signal:
            for cct_method in ("Ohno 2013", "Robertson 1968", "Krystek 1985"):
                try:
                    c_val, d_val = colour.uv_to_CCT(uv_1960, method=cct_method)
                    c_f, d_f = float(c_val), float(d_val)
                    if math.isfinite(c_f) and math.isfinite(d_f) and 500.0 <= c_f <= 100000.0:
                        cct, duv = c_f, d_f
                        break
                except Exception:
                    continue
            if cct <= 0.0:
                try:
                    c_xy = float(colour.xy_to_CCT(xy, method="Hernandez 1999"))
                    if math.isfinite(c_xy) and 500.0 <= c_xy <= 100000.0:
                        cct = c_xy
                except Exception:
                    cct = 0.0

        # CCI (Color Compensation Index: 1 CC ≈ 0.0036 Δuv)
        # cci_num zachowuje znak fizycznego odchylenia Δuv (<0 = minus green / magenta w lewo, >0 = plus green w prawo).
        # Etykieta korekty CCI wskazuje wymagany filtr korekcyjny: dla Δuv < 0 -> G (dodaj zieleń), dla Δuv > 0 -> M (dodaj magentę).
        cci_num = duv / 0.0036
        if not has_signal or abs(cci_num) < 0.05:
            cci_str = "0"
        elif duv < 0:
            cci_str = f"{abs(cci_num):.1f}G"
        else:
            cci_str = f"{abs(cci_num):.1f}M"

        if has_signal:
            peak_idx = int(np.argmax(spd_1nm))
            peak_wl = float(WAVELENGTHS[peak_idx])
            spd_sum = float(np.sum(spd_1nm))
            centroid_wl = float(np.sum(WAVELENGTHS * spd_1nm) / spd_sum) if spd_sum > 0 else peak_wl
            fwhm_nm = self._compute_fwhm(WAVELENGTHS, spd_1nm)
            try:
                dom_wl, _, _ = colour.dominant_wavelength(xy, np.array([1.0 / 3.0, 1.0 / 3.0]), cmfs=self.cmfs)
                purity = colour.excitation_purity(xy, np.array([1.0 / 3.0, 1.0 / 3.0]), cmfs=self.cmfs)
                dom_wl = float(dom_wl) if math.isfinite(float(dom_wl)) else peak_wl
                purity_pct = float(np.clip(float(purity) * 100.0, 0.0, 100.0)) if math.isfinite(float(purity)) else 0.0
            except Exception:
                dom_wl = peak_wl
                purity_pct = 0.0
        else:
            peak_wl = 0.0
            centroid_wl = 0.0
            dom_wl = 0.0
            purity_pct = 0.0
            fwhm_nm = 0.0

        metric_notes_list: List[str] = []

        # CRI (Ra oraz R1..R15) — liczone na widmie znormalizowanym sd_norm (stabilne przy niskim Lux)
        ra: Optional[float] = None
        cri_samples: Dict[int, float] = {}
        ssit: Optional[float] = None
        ssid: Optional[float] = None
        ssi_ref: Optional[float] = None
        tlci: Optional[float] = None
        tm30_rf: Optional[float] = None
        tm30_rg: Optional[float] = None
        tm30_rcs = np.zeros(16, dtype=float)
        tm30_rhs = np.zeros(16, dtype=float)
        tm30_rfs = np.zeros(16, dtype=float)

        if not has_signal:
            metric_notes_list.append("Brak mierzalnego sygnału widmowego")
        else:
            try:
                cri_fn = self._cri_fn
                if cri_fn is None:
                    raise AttributeError("Brak colour_rendering_index")
                try:
                    # Metoda CIE 2024 daje te same Ra i R1-R14 co CIE 1995 i dodaje prawdziwą próbkę R15
                    cri_res = cri_fn(sd_norm, additional_data=True, method="CIE 2024")
                except (TypeError, ValueError):
                    cri_res = cri_fn(sd_norm, additional_data=True)
                ra_val = getattr(cri_res, "Q_a", None)
                if ra_val is not None and math.isfinite(float(ra_val)):
                    ra = float(ra_val)
                q_as = getattr(cri_res, "Q_as", {}) or {}
                for k, v in q_as.items():
                    try:
                        sample_v = v.Q_a if hasattr(v, "Q_a") else v
                        fv = float(sample_v)
                        if math.isfinite(fv):
                            cri_samples[int(k)] = fv
                    except Exception:
                        continue
            except Exception as exc:
                metric_notes_list.append(f"CRI: N/D ({type(exc).__name__})")

            def _compute_ssi_score(test_vals: np.ndarray, ref_vals: np.ndarray) -> float:
                # Oblicza wskaźnik podobieństwa widmowego SSI (0..100) na podstawie znormalizowanego dopasowania widmowego
                t_v = np.maximum(np.asarray(test_vals, dtype=float), 0.0)
                r_v = np.maximum(np.asarray(ref_vals, dtype=float), 0.0)
                if float(np.sum(t_v)) <= 0 or float(np.sum(r_v)) <= 0:
                    return 0.0
                t_n = t_v / float(np.mean(t_v))
                r_n = r_v / float(np.mean(r_v))
                rel_err = float(np.sqrt(np.mean(((t_n - r_n) / np.maximum(r_n, 0.05)) ** 2)))
                score = 100.0 * math.exp(-0.85 * rel_err)
                return float(np.clip(score, 0.0, 100.0))

            # SSIt (vs 3200K Tungsten), SSId (vs CIE D55) i opcjonalnie SSI vs Wzorzec
            ssi_fn = self._ssi_fn
            try:
                if ssi_fn is not None:
                    v_ssit = float(ssi_fn(sd_norm, self.sd_ref_tungsten))
                    ssit = v_ssit if math.isfinite(v_ssit) else _compute_ssi_score(spd_norm, self._ref_tungsten_vals)
                else:
                    ssit = _compute_ssi_score(spd_norm, self._ref_tungsten_vals)
            except Exception:
                ssit = _compute_ssi_score(spd_norm, self._ref_tungsten_vals)

            try:
                if ssi_fn is not None:
                    v_ssid = float(ssi_fn(sd_norm, self.sd_ref_d55))
                    ssid = v_ssid if math.isfinite(v_ssid) else _compute_ssi_score(spd_norm, self._ref_d55_vals)
                else:
                    ssid = _compute_ssi_score(spd_norm, self._ref_d55_vals)
            except Exception:
                ssid = _compute_ssi_score(spd_norm, self._ref_d55_vals)

            if baseline_sd is not None:
                try:
                    if ssi_fn is not None:
                        v_ref = float(ssi_fn(sd_norm, baseline_sd))
                        ssi_ref = v_ref if math.isfinite(v_ref) else _compute_ssi_score(spd_norm, np.asarray(baseline_sd.values, dtype=float))
                    else:
                        ssi_ref = _compute_ssi_score(spd_norm, np.asarray(baseline_sd.values, dtype=float))
                except Exception:
                    ssi_ref = _compute_ssi_score(spd_norm, np.asarray(baseline_sd.values, dtype=float))

            # TLCI: colour-science nie ma metody EBU Tech 3355, więc wynik jest szacunkiem z Ra, R9 i Δuv.
            # Dlatego w programie jest opisany jako szacowany i domyślnie nie wchodzi do oceny QA.
            tlci_fn = self._tlci_fn
            if tlci_fn is not None:
                try:
                    v_tlci = float(tlci_fn(sd_norm))
                    if math.isfinite(v_tlci):
                        tlci = v_tlci
                except Exception:
                    tlci = None
            if tlci is None and ra is not None:
                base_ra = ra
                r9_val = cri_samples.get(9, base_ra)
                r9_safe = float(r9_val) if math.isfinite(float(r9_val)) else base_ra
                duv_pen = min(25.0, abs(duv) * 4500.0)
                r9_bonus = (r9_safe - 50.0) * 0.12
                tlci = float(np.clip(base_ra * 0.96 + r9_bonus - duv_pen + 4.0, 0.0, 100.0))

            # ANSI/IES TM-30-18 (Rf, Rg + 16 binów) — liczone na sd_norm
            try:
                tm30_res = None
                cfi_fn = self._cfi_fn
                if cfi_fn is not None:
                    try:
                        tm30_res = cfi_fn(sd_norm, method="ANSI/IES TM-30-18", additional_data=True)
                    except (TypeError, ValueError):
                        tm30_res = None
                if tm30_res is None:
                    tm30_fn = self._tm30_fn
                    if tm30_fn is not None:
                        tm30_res = tm30_fn(sd_norm, additional_data=True)

                if tm30_res is not None:
                    rf_raw = getattr(tm30_res, "R_f", None)
                    rg_raw = getattr(tm30_res, "R_g", None)
                    tm30_rf = float(rf_raw) if (rf_raw is not None and math.isfinite(float(rf_raw))) else None
                    tm30_rg = float(rg_raw) if (rg_raw is not None and math.isfinite(float(rg_raw))) else None

                    rcs_raw = getattr(tm30_res, "R_cs", None)
                    if rcs_raw is None:
                        rcs_raw = getattr(tm30_res, "R_cs_hj", None)
                    tm30_rcs = _to_16_bin_array(rcs_raw)
                    tm30_rcs = tm30_rcs / 100.0  # colour-science zwraca Rcs w procentach

                    rhs_raw = getattr(tm30_res, "R_hs", None)
                    if rhs_raw is None:
                        rhs_raw = getattr(tm30_res, "R_hs_hj", None)
                    tm30_rhs = _to_16_bin_array(rhs_raw)

                    rfs_raw = getattr(tm30_res, "R_fs", None)
                    if rfs_raw is None:
                        rfs_raw = getattr(tm30_res, "R_f_h", None)
                    default_rfs = np.full(16, tm30_rf if tm30_rf is not None else 0.0, dtype=float)
                    tm30_rfs = _to_16_bin_array(rfs_raw, fallback=default_rfs)

                    if tm30_rf is None:
                        metric_notes_list.append("TM-30 Rf: N/D")
                    if tm30_rg is None:
                        metric_notes_list.append("TM-30 Rg: N/D (niezwrócone przez colour-science)")
                else:
                    metric_notes_list.append("TM-30: N/D (brak w colour-science)")
            except Exception as exc:
                metric_notes_list.append(f"TM-30: N/D ({type(exc).__name__})")

        metric_notes = "; ".join(metric_notes_list)

        return MeasurementResult(
            index=index,
            timestamp=datetime.now().strftime("%Y-%m-%d %H:%M:%S.%f")[:-3],
            elapsed_s=round(elapsed_s, 3),
            source_label=source_label,
            wavelengths=WAVELENGTHS.copy(),
            spd=spd_1nm,
            lux=lux,
            foot_candles=fc,
            irradiance_mw_m2=irradiance_mw_m2,
            ppfd=ppfd,
            eppfd=eppfd,
            band_blue_pct=b_pct,
            band_green_pct=g_pct,
            band_red_pct=r_pct,
            band_far_red_pct=fr_pct,
            melanopic_edi_lx=mel_edi,
            mp_ratio=mp_ratio,
            sp_ratio=sp_ratio,
            cct=cct,
            duv=duv,
            cci_text=cci_str,
            cci_numeric=cci_num,
            peak_wl=peak_wl,
            centroid_wl=centroid_wl,
            dominant_wl=dom_wl,
            excitation_purity_pct=purity_pct,
            fwhm_nm=fwhm_nm,
            cie_x=float(xy[0]),
            cie_y=float(xy[1]),
            cie_u_prime=float(uv_1976[0]),
            cie_v_prime=float(uv_1976[1]),
            XYZ=(float(XYZ[0]), float(XYZ[1]), float(XYZ[2])),
            ra=ra,
            cri_samples=cri_samples,
            tlci=tlci,
            ssit=ssit,
            ssid=ssid,
            ssi_ref=ssi_ref,
            tm30_rf=tm30_rf,
            tm30_rg=tm30_rg,
            tm30_rcs=tm30_rcs,
            tm30_rhs=tm30_rhs,
            tm30_rfs=tm30_rfs,
            status_note=status_note,
            metric_notes=metric_notes,
            name=name or f"Pomiar #{index}",
            visible=True,
            color=self.xy_to_hex(float(xy[0]), float(xy[1]), fallback=(color or SERIES_COLORS[(index - 1) % len(SERIES_COLORS)])),
        )

    def get_reference_spd(self, cct: float, target_spd: np.ndarray) -> np.ndarray:
        """Zwraca widmo referencyjne (Blackbody < 5000K lub Daylight >= 5000K) przeskalowane do strumienia."""
        cct_clamped = float(np.clip(cct, 1800.0, 25000.0))
        cache_key = int(round(cct_clamped / 25.0) * 25)
        ref_vals = self._ref_spd_cache.get(cache_key)
        if ref_vals is None:
            if cache_key < 5000:
                ref_sd = colour.sd_blackbody(float(cache_key), SHAPE_1NM)
            else:
                xy_d = colour.CCT_to_xy(float(cache_key), method="CIE Illuminant D Series")
                ref_sd = colour.sd_CIE_illuminant_D_series(xy_d).align(SHAPE_1NM)
            ref_vals = np.asarray(ref_sd.values, dtype=float)
            if len(self._ref_spd_cache) > 128:
                self._ref_spd_cache.clear()
            self._ref_spd_cache[cache_key] = ref_vals

        lum_test = float(np.dot(target_spd, self._y_bar))
        lum_ref = float(np.dot(ref_vals, self._y_bar))
        if lum_ref > 0:
            return ref_vals * (lum_test / lum_ref)
        return ref_vals.copy()

    def cct_to_xy(self, cct: float) -> Tuple[float, float]:
        """Zwraca współrzędne (x, y) na krzywej Planckian Locus dla zadanej CCT [K] (z cache)."""
        cct_c = float(np.clip(cct, 1800.0, 25000.0))
        key = int(round(cct_c))
        cached = self._cct_xy_cache.get(key)
        if cached is not None:
            return cached
        sd = colour.sd_blackbody(float(key), SHAPE_1NM)
        XYZ = colour.sd_to_XYZ(sd, cmfs=self.cmfs, k=683.002)
        xy = colour.XYZ_to_xy(XYZ)
        res = (float(xy[0]), float(xy[1]))
        if len(self._cct_xy_cache) < 2048:
            self._cct_xy_cache[key] = res
        return res

    @staticmethod
    @lru_cache(maxsize=16)
    def _cached_cie_zoom_rgb(x_min_r: float, x_max_r: float, y_min_r: float, y_max_r: float) -> np.ndarray:
        """Buforowany przez lru_cache(16) obraz tła zbliżenia CIE w rozdzielczości roboczej 180x180 px."""
        return ColorimetryEngine.build_cie_background_rgb(
            x_min_r, x_max_r, y_min_r, y_max_r, width=180, height=180
        )

    def get_cie_zoom_rgb(self, x_min: float, x_max: float, y_min: float, y_max: float) -> np.ndarray:
        """Zwraca zbuforowany obraz tła CIE dla zaokrąglonej ramki zbliżenia (180x180 px)."""
        return self._cached_cie_zoom_rgb(
            round(float(x_min), 3),
            round(float(x_max), 3),
            round(float(y_min), 3),
            round(float(y_max), 3),
        )

    @staticmethod
    def build_cie_background_rgb(
        x_min: float,
        x_max: float,
        y_min: float,
        y_max: float,
        width: int = 320,
        height: int = 320,
    ) -> np.ndarray:
        """
        Generuje obraz RGB (height, width, 3) z rzeczywistymi barwami chromatyczności
        CIE 1931 (x, y) przeliczonymi do sRGB (D65, IEC 61966-2-1).
        """
        xs = np.linspace(x_min, x_max, width)
        ys = np.linspace(y_min, y_max, height)
        x_grid, y_grid = np.meshgrid(xs, ys)
        safe_y = np.where(y_grid > 1e-4, y_grid, 1e-4)
        z_grid = 1.0 - x_grid - y_grid

        xyz = np.stack([x_grid / safe_y, np.ones_like(x_grid), z_grid / safe_y], axis=-1)
        rgb_lin = xyz @ M_XYZ_TO_SRGB.T

        # Odcięcie ujemnych składowych poza gamutem sRGB + normalizacja jasności max=1
        rgb_lin = np.maximum(rgb_lin, 0.0)
        max_ch = np.max(rgb_lin, axis=-1, keepdims=True)
        rgb_lin = np.where(max_ch > 1e-8, rgb_lin / np.maximum(max_ch, 1e-8), 0.0)
        rgb_lin = np.clip(rgb_lin, 0.0, 1.0)

        # Kodowanie krzywej gamma sRGB
        rgb_srgb = np.where(
            rgb_lin <= 0.0031308,
            12.92 * rgb_lin,
            1.055 * np.power(np.maximum(rgb_lin, 0.0), 1.0 / 2.4) - 0.055,
        )
        return np.clip(rgb_srgb, 0.0, 1.0)

    @staticmethod
    def delta_e_2000(XYZ_test: Tuple[float, float, float], XYZ_ref: Tuple[float, float, float]) -> float:
        """Oblicza różnicę barwy CIEDE2000 po normalizacji luminancji Y=100 (bezpiecznie dla niskich/zerowych XYZ)."""
        try:
            t = np.asarray(XYZ_test, dtype=float)
            r = np.asarray(XYZ_ref, dtype=float)
            if not (np.all(np.isfinite(t)) and np.all(np.isfinite(r))):
                return 0.0
            if t[1] <= 0 or r[1] <= 0:
                return 0.0
            t = t / t[1] * 100.0
            r = r / r[1] * 100.0
            lab_t = colour.XYZ_to_Lab(t / 100.0)
            lab_r = colour.XYZ_to_Lab(r / 100.0)
            de = float(colour.delta_E(lab_t, lab_r, method="CIE 2000"))
            return de if math.isfinite(de) else 0.0
        except Exception:
            return 0.0

    @staticmethod
    def xy_to_hex(x: float, y: float, fallback: str = "#E3E3E3") -> str:
        """Przelicza współrzędne chromatyczności CIE 1931 (x, y) na kolor HEX (#RRGGBB) w przestrzeni sRGB."""
        try:
            xf = float(x)
            yf = float(y)
        except Exception:
            return fallback
        if not (math.isfinite(xf) and math.isfinite(yf)) or yf <= 1e-6:
            return fallback
        X = xf / yf
        Y = 1.0
        Z = (1.0 - xf - yf) / yf
        rgb_lin = M_XYZ_TO_SRGB @ np.array([X, Y, Z], dtype=float)
        rgb_lin = np.maximum(rgb_lin, 0.0)
        mx = float(np.max(rgb_lin))
        if mx > 1e-8:
            rgb_lin = rgb_lin / mx
        rgb_lin = np.clip(rgb_lin, 0.0, 1.0)
        rgb_srgb = np.where(
            rgb_lin <= 0.0031308,
            12.92 * rgb_lin,
            1.055 * np.power(np.maximum(rgb_lin, 0.0), 1.0 / 2.4) - 0.055,
        )
        r, g, b = [int(round(float(np.clip(c, 0.0, 1.0)) * 255.0)) for c in rgb_srgb]
        return f"#{r:02X}{g:02X}{b:02X}"



class IESPhotometryBuilder:
    @staticmethod
    def synthesize_beam_matrix(
        center_candela: float,
        beam_angle_deg: float,
        field_angle_deg: float,
        v_angles: np.ndarray,
        h_angles: np.ndarray,
    ) -> np.ndarray:
        half_beam = max(beam_angle_deg * 0.5, 1.0)
        half_field = max(field_angle_deg * 0.5, half_beam + 1.0)

        ratio = max(half_field / half_beam, 1.05)
        p_fitted = math.log(3.321928) / math.log(ratio)
        # Wykładnik dobrany tak, by 10% wypadało dokładnie w połowie zadanego Field Angle
        p = float(np.clip(p_fitted, 1.2, 12.0))

        profile_v = np.zeros_like(v_angles, dtype=float)
        for idx, ang in enumerate(v_angles):
            if ang >= 90.0:
                profile_v[idx] = 0.0
            else:
                val = center_candela * math.exp(-math.log(2.0) * ((ang / half_beam) ** p))
                if ang > 80.0:
                    val *= max(0.0, (90.0 - ang) / 10.0)
                profile_v[idx] = val

        return np.tile(profile_v, (len(h_angles), 1))

    @staticmethod
    def auto_vertical_angles(beam_angle_deg: float, field_angle_deg: float) -> np.ndarray:
        """
        Siatka γ dobrana do wiązki: gęsta przy osi, dalej co 5°. Przy stałym kroku 5° wąska wiązka
        (kilka–kilkanaście stopni) ma w pliku .IES jeden lub dwa punkty i strumień wychodzi zawyżony.
        """
        step = max(s for s in (0.25, 0.5, 1.0, 2.5, 5.0) if s <= max(0.25, beam_angle_deg / 16.0))
        fine_end = min(90.0, 5.0 * math.ceil(max(beam_angle_deg, field_angle_deg * 0.75) / 5.0))
        fine = np.arange(0.0, fine_end, step)
        return np.concatenate([fine, np.arange(fine_end, 90.0 + 1e-6, 5.0)])

    @staticmethod
    def close_horizontal_circle(h_angles: np.ndarray, candela_matrix: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
        """LM-63 wymaga, by pełny obrót kończył się na 360° — dopisuje kopię płaszczyzny C = 0°."""
        if len(h_angles) > 2 and h_angles[-1] > 180.0 and not np.isclose(h_angles[-1], 360.0):
            return np.append(h_angles, 360.0), np.vstack([candela_matrix, candela_matrix[:1, :]])
        return h_angles, candela_matrix

    @staticmethod
    def compute_total_lumens_and_angles(
        v_angles: np.ndarray, h_angles: np.ndarray, candela_matrix: np.ndarray
    ) -> Tuple[float, float, float, float]:
        if len(h_angles) > 1 and np.isclose(h_angles[-1], 360.0):
            mean_v = np.mean(candela_matrix[:-1, :], axis=0)
        else:
            mean_v = np.mean(candela_matrix, axis=0)

        peak_cd = float(np.max(candela_matrix))
        if peak_cd <= 0 or len(v_angles) < 2:
            return 0.0, 0.0, 0.0, 0.0

        total_lm = 0.0
        for i in range(len(v_angles) - 1):
            t1 = math.radians(v_angles[i])
            t2 = math.radians(v_angles[i + 1])
            d_omega = 2.0 * math.pi * abs(math.cos(t1) - math.cos(t2))
            i_mid = 0.5 * (mean_v[i] + mean_v[i + 1])
            total_lm += i_mid * d_omega

        norm_v = mean_v / peak_cd

        def find_half_angle(thresh: float) -> float:
            for i in range(len(v_angles) - 1):
                if norm_v[i] >= thresh >= norm_v[i + 1]:
                    span = norm_v[i] - norm_v[i + 1]
                    frac = (norm_v[i] - thresh) / span if span > 0 else 0.0
                    return float(v_angles[i] + frac * (v_angles[i + 1] - v_angles[i]))
            return float(v_angles[-1])

        beam_deg = 2.0 * find_half_angle(0.50)
        field_deg = 2.0 * find_half_angle(0.10)
        return total_lm, peak_cd, beam_deg, field_deg

    @staticmethod
    def build_ies_lm63_string(
        manufacturer: str,
        lumcat: str,
        luminaire: str,
        lampcat: str,
        lamp_desc: str,
        test_id: str,
        test_lab: str,
        v_angles: np.ndarray,
        h_angles: np.ndarray,
        candela_matrix: np.ndarray,
        input_watts: float,
        width_m: float,
        length_m: float,
        height_m: float,
        target_total_lumens: Optional[float] = None,
        data_note: str = "",
    ) -> str:
        calc_lm, _, _, _ = IESPhotometryBuilder.compute_total_lumens_and_angles(
            v_angles, h_angles, candela_matrix
        )
        scale = 1.0
        if target_total_lumens is not None and target_total_lumens > 0 and calc_lm > 0:
            scale = target_total_lumens / calc_lm
            total_lumens = target_total_lumens
        else:
            total_lumens = max(calc_lm, 1.0)

        h_angles, candela_matrix = IESPhotometryBuilder.close_horizontal_circle(h_angles, candela_matrix)
        scaled_matrix = candela_matrix * scale
        issue_date = datetime.now().strftime("%Y-%m-%d")

        lines = [
            "IESNA:LM-63-2002",
            f"[TEST] {test_id or 'SEKONICLAB-001'}",
            f"[TESTLAB] {test_lab or 'SekonicLAB'}",
            f"[ISSUEDATE] {issue_date}",
            f"[MANUFAC] {manufacturer or 'Custom Lighting'}",
            f"[LUMCAT] {lumcat or 'FIXTURE-01'}",
            f"[LUMINAIRE] {luminaire or 'LED Stage / Studio Luminaire'}",
            f"[LAMPCAT] {lampcat or 'LED-ARRAY'}",
            f"[LAMP] {lamp_desc or 'High-CRI LED Engine'}",
            "[OTHER] Generated with SekonicLAB (Sekonic C-800 Photometry)",
            *([f"[MORE] {data_note}"] if data_note else []),
            "TILT=NONE",
            f"1 {total_lumens:.2f} 1.0000 {len(v_angles)} {len(h_angles)} 1 2 {width_m:.3f} {length_m:.3f} {height_m:.3f}",
            f"1.0 1.0 {input_watts:.1f}",
        ]

        def wrap_numbers(arr: np.ndarray, fmt: str) -> List[str]:
            out_lines: List[str] = []
            cur = ""
            for val in arr:
                token = fmt.format(val)
                if len(cur) + len(token) + 1 > 125:
                    out_lines.append(cur.strip())
                    cur = token + " "
                else:
                    cur += token + " "
            if cur.strip():
                out_lines.append(cur.strip())
            return out_lines

        lines.extend(wrap_numbers(v_angles, "{:.2f}"))
        lines.extend(wrap_numbers(h_angles, "{:.1f}"))
        for h_idx in range(len(h_angles)):
            lines.extend(wrap_numbers(scaled_matrix[h_idx, :], "{:.2f}"))

        return "\r\n".join(lines) + "\r\n"

    @staticmethod
    def build_spdx_tm27_xml(res: MeasurementResult, description: str = "Sekonic C-800 SPD") -> str:
        spectral_lines = "\n".join(
            f'      <SpectralData wavelength="{int(wl)}">{val:.8e}</SpectralData>'
            for wl, val in zip(res.wavelengths, res.spd)
        )
        return (
            '<?xml version="1.0" encoding="UTF-8"?>\n'
            '<IESTM2714 xmlns="http://www.ies.org/schema/tm2714" version="1.0">\n'
            "  <Header>\n"
            f"    <Manufacturer>Sekonic / SekonicLAB</Manufacturer>\n"
            f"    <CatalogNumber>C800-{res.index}</CatalogNumber>\n"
            f"    <Description>{_xml_escape(str(description))} | {_xml_escape(str(res.name or f'Pomiar #{res.index}'))} | CCT={res.cct:.0f}K | Ra={_fmt_opt(res.ra, '.1f')} | TLCI(est.)={_fmt_opt(res.tlci, '.1f')}</Description>\n"
            f"    <DocumentCreator>SekonicLAB</DocumentCreator>\n"
            f"    <DocumentCreationDate>{datetime.now().strftime('%Y-%m-%dT%H:%M:%S')}</DocumentCreationDate>\n"
            "  </Header>\n"
            "  <SpectralDistribution>\n"
            "    <SpectralQuantity>SpectralIrradiance</SpectralQuantity>\n"
            "    <ReflectionGeometry>Other</ReflectionGeometry>\n"
            "    <TransmissionGeometry>Other</TransmissionGeometry>\n"
            "    <BandwidthFWHM>1.0</BandwidthFWHM>\n"
            "    <BandwidthCorrected>true</BandwidthCorrected>\n"
            f"{spectral_lines}\n"
            "  </SpectralDistribution>\n"
            "</IESTM2714>\n"
        )



# ==============================================================================
# PLIKI W UKŁADZIE GL OPTIC (CSV I MMG)
# ==============================================================================
# Układ odtworzony z plików z GL SPECTIS 1.0 touch i GL SpectroSoft 3.1: te same pola, w tej samej kolejności.
# Pomiar z GL SPECTIS niesie w `MeasurementResult.gl_data` wszystko, co przysłał miernik: surowe piksele widma,
# stan urządzenia i wskaźniki. Czego miernik nie przysłał, to program liczy; pole, którego nie da się poznać,
# zostaje puste (stan) albo NaN (wskaźnik), tak jak robi to GL.
GL_CSV_VERSION = "3.1.137"         # wersje programów GL, których układ plików jest tu odtworzony
GL_PRESENTER_VERSION = "3.1.131"
GL_RESULTS_VERSION = "3.0.45"
GL_SPECTRAL_UNIT = "mW/m^2/nm"
GL_LUX_COEFFICIENT = "3.415"       # 683 lm/W * 5 nm / 1000, czyli przelicznik z mW/m²/nm na lx przy kroku 5 nm
GL_CCT_RANGE = (900, 25100)        # GL wpisuje wartość graniczną, gdy CCT wychodzi poza zakres
GL_DEVICE_NAMES = {"usb": "Sekonic C-800", "gl_spectis_wifi": "GL SPECTIS 1.0 touch"}   # czytelna nazwa zamiast klucza źródła
GL_WL_1NM = np.arange(340.0, 781.0, 1.0)
GL_WL_5NM = GL_WL_1NM[::5]

# Pola stanu w kolejności z plików MMG: (nazwa, podpis). Dwa pola GL zapisuje podwójnie, z różnym podpisem.
GL_STATUS_FIELDS: Tuple[Tuple[str, str], ...] = tuple(
    (caption.rstrip("."), caption) for caption in (
        "date", "device sensor temperature", "device serial number", "integration time..", "repeat count..",
        "coefficient_y_unit1", "firmware_number", "trigger status", "temperature from measurement", "ambient_multiplier",
        "signalLevel", "maximum measurement", "device type", "coefficient_y_unit2", "thermal characteristic file",
        "coefficient_y", "spectrometer voltage", "lut_coefficient", "ambient_skip_rows", "dark current mean",
        "minimum wavelength", "profile version", "ADC temperature", "photodiode voltage", "maximum wavelength",
        "minimum measurement", "uvVisEnergyRatio", "spectrometer processor voltage", "repeat count", "temperature",
        "correction characteristic file", "dark temperature", "spectrometer processor number",
        "maximum measurement linearized", "internalSignalLevel", "sensor number", "rfid full power", "ambient_cache",
        "integration time", "uvVisPoint", "phototmeter mVDec", "spectrometer processor temperature", "uvVisPeakRatio",
        "measuring head", "calibration date", "rfid signal level", "deltaTBase",
    )
)
GL_RESULT_FIELDS: Tuple[Tuple[str, str], ...] = tuple(
    (name, "Melanopic ratio" if name == "EMLR" else name) for name in (
        "x2", "y2", "Y2", "u2", "v2", "u2'", "v2'", "CCT", "ColPeak", "Radiometric", "PPFD", "PAR",
        "Ra", *(f"R{i:02d}" for i in range(1, 16)),
        "isoRa", *(f"isoR{i:02d}" for i in range(1, 16)), "isoChErr", "isoMivis", "isoMiuv", "isoUVContent",
        "ChErr", "Mivis", "Miuv", "UVContent",
        "Rf", "Rg", "RfSkin", *(f"{p}{i:02d}" for p in ("Rfh", "Rfhc", "Rfhs") for i in range(1, 17)),
        "CVG", "EML", "EMLR", "M-EDI",
    )
)
# Wskaźniki metameryzmu i UV (ISO 23603) wymagają tablic z normy, której program nie ma: podaje je tylko miernik
GL_METER_ONLY_RESULTS = ("isoMivis", "isoMiuv", "isoUVContent", "Mivis", "Miuv", "UVContent")
# Wskaźniki pokazywane w zakładce Pomiar bieżący: (nazwa GL, opis, jednostka). Pozostałe są już na kafelkach.
GL_PANEL_RESULTS = (
    ("PAR", "PAR", "mW/m²"), ("EML", "EML", "lx"), ("EMLR", "Melanopic ratio", ""), ("RfSkin", "TM-30 Rf,skin", ""),
    ("ChErr", "ChErr", ""), ("Mivis", "MIvis", ""), ("Miuv", "MIuv", ""), ("UVContent", "UV content", ""),
    ("isoRa", "ISO 3664 Ra (D50)", ""), ("isoChErr", "ISO 3664 ChErr (D50)", ""), ("isoMivis", "ISO 3664 MIvis (D50)", ""),
    ("isoMiuv", "ISO 3664 MIuv (D50)", ""), ("isoUVContent", "ISO 3664 UV content (D50)", ""),
)

# Waga PAR 400–710 nm co 5 nm. GL nie publikuje swojej krzywej, więc jest dopasowana do 14 pomiarów z GL SPECTIS:
# odchyłka poniżej 0,1 %, a przy bardzo słabym świetle z dużą ilością podczerwieni do 3 %.
_GL_PAR_WEIGHTS = np.array((
    "0.9826 0.9825 0.9824 0.9821 0.9814 0.9800 0.9779 0.9748 0.9707 0.9660 0.9609 0.9549 0.9468 0.9351 0.9182 "
    "0.8948 0.8641 0.8259 0.7803 0.7282 0.6710 0.6112 0.5518 0.4962 0.4478 0.4096 0.3837 0.3707 0.3700 0.3790 "
    "0.3951 0.4156 0.4382 0.4614 0.4839 0.5047 0.5236 0.5408 0.5570 0.5731 0.5903 0.6094 0.6311 0.6553 0.6814 "
    "0.7081 0.7341 0.7577 0.7776 0.7926 0.8022 0.8059 0.8034 0.7951 0.7814 0.7627 0.7400 0.7138 0.6851 0.6545 "
    "0.6228 0.5906 0.5581 "
).split(), dtype=float)


def parse_gl_details(raw_text: str) -> dict:
    """Część odpowiedzi miernika, której nie ma w samym widmie: stan urządzenia i wskaźniki (układ MMG albo wiersze tekstu)."""
    details = {"status": [], "results": [], "results_text": {}}
    start = str(raw_text or "").find("<")
    if start < 0:
        return details
    try:
        root = _safe_xml_fromstring(raw_text[start:].strip())
    except (ValueError, ET.ParseError):
        return details

    def text_rows(elem: ET.Element, fields: Tuple[Tuple[str, str], ...]) -> Dict[str, str]:
        """Wiersze "nazwa wartość", np. "integration time 43137". Nazwy mogą mieć spacje, więc najdłuższa pasująca wygrywa."""
        names = sorted({name for name, _ in fields}, key=len, reverse=True)
        found: Dict[str, str] = {}
        for line in (elem.text or "").splitlines():
            line = line.strip()
            for name in names:
                rest = line[len(name):]
                if line.startswith(name) and rest[:1] in (" ", "\t", ":", "=", ";"):
                    found.setdefault(name, rest.strip(" \t:=;"))
                    break
        return found

    for elem in root.iter():
        tag = elem.tag.split("}")[-1].lower()
        if tag not in ("status", "results"):
            continue
        rows = [
            [str(p.get("name"))[:80], str(p.get("caption") or p.get("name"))[:80], str(p.text or "")[:2000]]
            for p in elem if p.get("name")
        ][:400]
        if tag == "status":
            details["status"] = rows or [[n, n, v[:200]] for n, v in text_rows(elem, GL_STATUS_FIELDS).items()]
        elif rows:
            details["results"] = rows
        else:
            for name, value in text_rows(elem, GL_RESULT_FIELDS).items():
                number = _safe_float(value.split()[0]) if value else None   # po liczbie może stać jednostka
                if number is not None:
                    details["results_text"][name] = number
    return details


def build_gl_data(
    details: dict, wavelengths: np.ndarray, values: np.ndarray, native_lux: Optional[float], dark_spd: Optional[np.ndarray]
) -> dict:
    """Dane GL zapisywane razem z pomiarem. Widmo zostaje takie, jak przyszło: w mW/m²/nm, z wartościami ujemnymi."""
    wl = np.asarray(wavelengths, dtype=float)
    val = np.where(np.isfinite(values), np.asarray(values, dtype=float), 0.0)
    raw_lux = _gl_lux(np.interp(GL_WL_5NM, wl, val))
    if native_lux is not None and native_lux > 0 and raw_lux > 0:
        if abs(native_lux / raw_lux - 1.0) > 0.02:   # widmo w innej jednostce niż mW/m²/nm
            val = val * (native_lux / raw_lux)
    else:
        val = val * 1000.0
    data = {
        "status": details["status"],
        "results": details["results"],
        "results_text": details["results_text"],
        "wavelengths": wl.tolist(),
        "values": val.tolist(),
    }
    if dark_spd is not None and len(dark_spd) == len(WAVELENGTHS):
        # Program odjął tło, więc wskaźniki z miernika już nie opisują tego widma
        val = val - np.interp(wl, WAVELENGTHS, dark_spd, left=0.0, right=0.0) * 1000.0
        data.update(values=val.tolist(), results=[], results_text={})
    return data


def load_gl_data(raw: object) -> Optional[dict]:
    """Dane GL z pliku projektu. Zwraca None, gdy ich nie ma albo są uszkodzone."""
    if not isinstance(raw, dict):
        return None
    try:
        wl = [float(v) for v in raw["wavelengths"]]
        val = [float(v) for v in raw["values"]]
        if not 20 <= len(wl) == len(val) <= 5000 or not all(map(math.isfinite, wl + val)):
            return None
        if any(a >= b for a, b in zip(wl, wl[1:])):
            return None
        rows = {
            key: [[str(cell)[:2000] for cell in row] for row in raw.get(key, [])[:400] if len(row) == 3]
            for key in ("status", "results")
        }
        text_results = {str(k)[:80]: float(v) for k, v in dict(raw.get("results_text", {})).items() if math.isfinite(float(v))}
    except (KeyError, TypeError, ValueError):
        return None
    return {**rows, "results_text": text_results, "wavelengths": wl, "values": val}


def _gl_rows(res: MeasurementResult) -> Tuple[np.ndarray, np.ndarray]:
    """Widmo w mW/m²/nm: piksele GL SPECTIS albo siatka 340–780 nm z zerami tam, gdzie miernik nie sięga."""
    if res.gl_data:
        return np.array(res.gl_data["wavelengths"]), np.array(res.gl_data["values"])
    spd = np.nan_to_num(np.asarray(res.spd, dtype=float), posinf=0.0, neginf=0.0) * 1000.0
    return GL_WL_1NM, np.interp(GL_WL_1NM, res.wavelengths, spd, left=0.0, right=0.0)


@lru_cache(maxsize=1)
def _gl_tables() -> dict:
    """Tablice CIE co 5 nm (340–780 nm), na których liczy GL. Poniżej początku tablicy próbki mają jej pierwszą wartość."""
    from colour.colorimetry.datasets import SDS_BASIS_FUNCTIONS_CIE_ILLUMINANT_D_SERIES as basis
    from colour.quality.cfi2017 import load_TCS_CIE2017
    from colour.quality.datasets.tcs import SDS_TCS

    def sampled(sd, below: Optional[float] = None) -> np.ndarray:
        return np.interp(GL_WL_5NM, sd.wavelengths, np.asarray(sd.values, dtype=float), left=below)

    def observer(name: str) -> np.ndarray:
        cmfs = colour.MSDS_CMFS[name]
        return np.stack([np.interp(GL_WL_5NM, cmfs.wavelengths, cmfs.values[:, i], left=0.0) for i in range(3)], axis=1)

    tcs = SDS_TCS["CIE 2024"]
    ces = load_TCS_CIE2017(colour.SpectralShape(380, 780, 5))
    tables = {
        "xyz2": observer("CIE 1931 2 Degree Standard Observer"),
        "xyz10": observer("CIE 1964 10 Degree Standard Observer"),
        "daylight": np.stack([sampled(basis[k]) for k in ("S0", "S1", "S2")]),
        "tcs": np.stack([sampled(tcs[f"TCS{i:02d}"]) for i in range(1, 16)]),
        "ces": np.stack([np.interp(GL_WL_5NM, ces.wavelengths, column) for column in np.asarray(ces.values).T]),
        "melanopic": np.interp(GL_WL_5NM, WAVELENGTHS, ColorimetryEngine._build_melanopic_curve(), left=0.0),
        "par": np.interp(GL_WL_5NM, np.arange(400.0, 711.0, 5.0), _GL_PAR_WEIGHTS, left=0.0, right=0.0),
    }
    temps = np.arange(GL_CCT_RANGE[0], GL_CCT_RANGE[1] + 1, dtype=float)
    visible = GL_WL_5NM >= 380.0
    tables["cct"] = temps
    tables["cct_uv"] = _gl_uv(np.where(visible, _gl_planck(temps[:, None]), 0.0) @ tables["xyz2"])
    return tables


def _gl_planck(temp) -> np.ndarray:
    wl = GL_WL_5NM * 1e-9
    return (wl / 560e-9) ** -5 / np.expm1(1.4388e-2 / (wl * temp))


def _gl_daylight(temp: float) -> np.ndarray:
    if temp <= 7000.0:
        x = -4.6070e9 / temp**3 + 2.9678e6 / temp**2 + 0.09911e3 / temp + 0.244063
    else:
        x = -2.0064e9 / temp**3 + 1.9018e6 / temp**2 + 0.24748e3 / temp + 0.237040
    y = -3.0 * x * x + 2.870 * x - 0.275
    m = 0.0241 + 0.2562 * x - 0.7341 * y
    weights = np.array([1.0, (-1.3515 - 1.7703 * x + 5.9114 * y) / m, (0.0300 - 31.4424 * x + 30.0717 * y) / m])
    return weights @ _gl_tables()["daylight"]


def _gl_uv(xyz: np.ndarray) -> np.ndarray:
    """CIE 1960 u, v."""
    denom = xyz[..., 0] + 15.0 * xyz[..., 1] + 3.0 * xyz[..., 2]
    return np.stack([4.0 * xyz[..., 0] / denom, 6.0 * xyz[..., 1] / denom], axis=-1)


def _gl_lux(spd_5nm: np.ndarray) -> float:
    return float(GL_LUX_COEFFICIENT) * float(spd_5nm @ _gl_tables()["xyz2"][:, 1])


def _gl_cri(spd: np.ndarray, ref: np.ndarray) -> np.ndarray:
    """R1–R15 wg CIE 13.3."""
    t = _gl_tables()
    white, white_ref = spd @ t["xyz2"], ref @ t["xyz2"]
    xyz, xyz_ref = (t["tcs"] * spd) @ t["xyz2"], (t["tcs"] * ref) @ t["xyz2"]

    def cd(uv):
        return (4.0 - uv[..., 0] - 10.0 * uv[..., 1]) / uv[..., 1], (1.708 * uv[..., 1] + 0.404 - 1.481 * uv[..., 0]) / uv[..., 1]

    uv_ref = _gl_uv(white_ref)
    (ck, dk), (cr, dr), (ci, di) = cd(_gl_uv(white)), cd(uv_ref), cd(_gl_uv(xyz))
    c_adapted, d_adapted = cr / ck * ci, dr / dk * di
    denom = 16.518 + 1.481 * c_adapted - d_adapted
    uv = np.stack([(10.872 + 0.404 * c_adapted - 4.0 * d_adapted) / denom, 5.520 / denom], axis=-1)

    def uvw(points, y_rel):
        w = 25.0 * np.cbrt(100.0 * y_rel) - 17.0
        return np.column_stack([13.0 * w[:, None] * (points - uv_ref), w])

    delta = uvw(_gl_uv(xyz_ref), xyz_ref[:, 1] / white_ref[1]) - uvw(uv, xyz[:, 1] / white[1])
    return 100.0 - 4.6 * np.sqrt((delta**2).sum(axis=1))


def _gl_cam02ucs(spd: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
    """J'a'b' i kąt barwy 99 próbek TM-30. Ujemna odpowiedź czopka daje NaN, tak jak w GL."""
    t = _gl_tables()
    spd = spd * (100.0 / (spd @ t["xyz10"][:, 1]))
    xyz, white = (t["ces"] * spd) @ t["xyz10"], spd @ t["xyz10"]
    cat02 = np.array([[0.7328, 0.4296, -0.1624], [-0.7036, 1.6975, 0.0061], [0.0030, 0.0136, 0.9834]])
    hpe = np.array([[0.38971, 0.68898, -0.07868], [-0.22981, 1.18340, 0.04641], [0.0, 0.0, 1.0]]) @ np.linalg.inv(cat02)
    # Warunki TM-30: L_A = 100 cd/m², Y_b = 20, otoczenie średnie, pełna adaptacja
    k = 1.0 / 501.0
    f_l = 0.2 * k**4 * 500.0 + 0.1 * (1.0 - k**4) ** 2 * 500.0 ** (1.0 / 3.0)
    n = 0.2
    n_bb, z = 0.725 * n**-0.2, 1.48 + math.sqrt(n)

    def response(points):
        cones = (points @ cat02.T * (100.0 / (cat02 @ white))) @ hpe.T
        p = (f_l * np.where(cones >= 0.0, cones, np.nan) / 100.0) ** 0.42
        return 400.0 * p / (p + 27.13) + 0.1

    def achromatic(r):
        return (2.0 * r[:, 0] + r[:, 1] + r[:, 2] / 20.0 - 0.305) * n_bb

    r = response(xyz)
    a = r[:, 0] - 12.0 * r[:, 1] / 11.0 + r[:, 2] / 11.0
    b = (r[:, 0] + r[:, 1] - 2.0 * r[:, 2]) / 9.0
    hue = np.degrees(np.arctan2(b, a)) % 360.0
    rad = np.radians(hue)
    e_t = 0.25 * (np.cos(rad + 2.0) + 3.8)
    temp = 50000.0 / 13.0 * n_bb * e_t * np.hypot(a, b) / (r[:, 0] + r[:, 1] + 21.0 * r[:, 2] / 20.0)
    j = 100.0 * (achromatic(r) / achromatic(response(white[None]))) ** (0.69 * z)
    m = temp**0.9 * np.sqrt(j / 100.0) * (1.64 - 0.29**n) ** 0.73 * f_l**0.25
    m_ucs = np.log1p(0.0228 * m) / 0.0228
    return np.column_stack([1.7 * j / (1.0 + 0.007 * j), m_ucs * np.cos(rad), m_ucs * np.sin(rad)]), hue


def _gl_tm30(spd: np.ndarray, cct: float) -> Tuple[Dict[str, float], bytes]:
    """Rf, Rg, Rf,skin, wartości 16 przedziałów i punkty wykresu CVG wg ANSI/IES TM-30-18."""
    temp = min(max(cct, 1000.0), 20000.0)
    if temp < 4000.0:
        ref = _gl_planck(temp)
    elif temp > 5000.0:
        ref = _gl_daylight(temp)
    else:
        y10 = _gl_tables()["xyz10"][:, 1]
        planck, daylight = _gl_planck(temp), _gl_daylight(temp)
        mix = (temp - 4000.0) / 1000.0
        ref = (1.0 - mix) * planck / (planck @ y10) + mix * daylight / (daylight @ y10)
    test, _ = _gl_cam02ucs(spd)
    base, hue = _gl_cam02ucs(ref)
    delta = np.sqrt(((test - base) ** 2).sum(axis=1))
    bins = np.minimum((hue // 22.5).astype(int), 15)

    def fidelity(d):
        return 10.0 * np.log(np.exp((100.0 - 6.73 * d) / 10.0) + 1.0)

    def bin_mean(values):   # pusty przedział daje NaN
        return np.array([values[bins == i].mean(axis=0) if np.any(bins == i) else np.full(values.shape[1:], np.nan) for i in range(16)])

    def area(p):
        return abs(float(np.sum(p[:, 0] * np.roll(p[:, 1], -1) - p[:, 1] * np.roll(p[:, 0], -1))))

    ab_test, ab_ref = bin_mean(test[:, 1:]), bin_mean(base[:, 1:])
    angle = np.radians(22.5 * np.arange(16) + 11.25)
    norm = np.hypot(ab_ref[:, 0], ab_ref[:, 1])
    shift = ab_test - ab_ref
    sample_rf = fidelity(delta)
    out = {
        "Rf": float(fidelity(delta.mean())),
        "Rg": 100.0 * area(ab_test) / area(ab_ref),
        "RfSkin": float(sample_rf[[14, 17]].mean()),
    }
    per_bin = (
        ("Rfh", fidelity(bin_mean(delta))),
        ("Rfhc", 100.0 * (shift[:, 0] * np.cos(angle) + shift[:, 1] * np.sin(angle)) / norm),
        ("Rfhs", (shift[:, 1] * np.cos(angle) - shift[:, 0] * np.sin(angle)) / norm),
    )
    for prefix, values in per_bin:
        out.update({f"{prefix}{i + 1:02d}": float(v) for i, v in enumerate(values)})
    # CVG: dla każdego przedziału punkt odniesienia na okręgu o promieniu 65 i punkt pomiaru w tej samej skali
    vectors = np.hstack([ab_ref, ab_test]) * (65.0 / norm)[:, None]
    return out, np.where(np.isfinite(vectors), vectors, np.nan).astype(">f4").tobytes()


def _gl_computed_results(res: MeasurementResult) -> Dict[str, object]:
    """Wskaźniki policzone tak jak w GL: z widma razem z wartościami ujemnymi, przeważnie w kroku 5 nm."""
    t = _gl_tables()
    wl, val = _gl_rows(res)
    s1 = np.interp(GL_WL_1NM, wl, val)
    s5 = s1[::5]
    out: Dict[str, object] = {}
    with np.errstate(all="ignore"):
        xyz = s5 @ t["xyz2"]
        uv = _gl_uv(xyz)
        lux = _gl_lux(s5)
        out.update({
            "x2": xyz[0] / xyz.sum(), "y2": xyz[1] / xyz.sum(), "Y2": lux,
            "u2": uv[0], "v2": uv[1], "u2'": uv[0], "v2'": 1.5 * uv[1],
            "ColPeak": wl[int(np.argmax(val))],
            "Radiometric": s1[1:].sum(),
            "PAR": 5.0 * (s5 @ t["par"]),
            "EML": 5.0 * (s5 @ t["melanopic"]) / 1.202076,
            "M-EDI": res.melanopic_edi_lx,
        })
        par = (GL_WL_1NM >= 400.0) & (GL_WL_1NM <= 700.0)
        out["PPFD"] = (np.maximum(s1, 0.0) * GL_WL_1NM)[par].sum() * 1e-6 / (PLANCK_H * SPEED_OF_LIGHT * AVOGADRO_NA)
        out["EMLR"] = out["EML"] / lux
        if lux <= 0.0 or not np.all(np.isfinite(uv)):
            return out   # brak światła: pozostałe wskaźniki nie istnieją

        cct = float(t["cct"][int(np.argmin(((t["cct_uv"] - uv) ** 2).sum(axis=1)))])
        out["CCT"] = cct
        in_range = GL_CCT_RANGE[0] < cct < GL_CCT_RANGE[1]
        d50 = _gl_daylight(5000.0)
        ref = d50 if not in_range else (_gl_planck(cct) if cct < 5000.0 else _gl_daylight(cct))
        for prefix, illuminant in (("", ref), ("iso", d50)):
            samples = _gl_cri(s5, illuminant)
            out[f"{prefix}Ra"] = samples[:8].mean()
            out.update({f"{prefix}R{i + 1:02d}": v for i, v in enumerate(samples)})
            # Błąd chromatyczności: odległość u'v' od źródła odniesienia dla obserwatora 10° (ISO 3664)
            out[f"{prefix}ChErr"] = np.hypot(*((_gl_uv(s5 @ t["xyz10"]) - _gl_uv(illuminant @ t["xyz10"])) * (1.0, 1.5)))
        tm30, vectors = _gl_tm30(s5, cct)
        out.update(tm30)
        encoded = base64.b64encode(vectors).decode("ascii")
        out["CVG"] = "".join(encoded[i:i + 76] + "\n" for i in range(0, len(encoded), 76))
    return out


def _gl_fill(fields: Tuple[Tuple[str, str], ...], received: List[List[str]], own: Dict[str, str], empty: str) -> List[List[str]]:
    """Komplet pól [nazwa, podpis, wartość]: to, co przysłał miernik, a w brakujących polach wartość z programu."""
    if {(name, caption) for name, caption, _ in received} >= set(fields):
        return received   # pełna odpowiedź miernika trafia do pliku bez zmian
    given = {name: value for name, _, value in received}
    known = {name for name, _ in fields}
    rows = [[name, caption, given.get(name, own.get(name, empty))] for name, caption in fields]
    return rows + [row for row in received if row[0] not in known]


def _gl_date(res: MeasurementResult) -> str:
    try:
        return datetime.fromisoformat(res.timestamp.strip()).isoformat(timespec="seconds")
    except ValueError:
        return res.timestamp.strip()


def _gl_file_date(res: MeasurementResult) -> str:
    """Data w nazwie pliku tak jak w GL Optic, np. 2024-10-28T085718."""
    date = next((value for name, _, value in (res.gl_data or {}).get("status", []) if name == "date" and value), _gl_date(res))
    return _sanitize_filename(date.replace(":", ""))


def _gl_status(res: MeasurementResult) -> List[List[str]]:
    own = {
        "date": _gl_date(res),
        "coefficient_y": GL_LUX_COEFFICIENT,
        "coefficient_y_unit1": GL_SPECTRAL_UNIT,
        "coefficient_y_unit2": "lx",
        "device type": GL_DEVICE_NAMES.get(res.source_label, res.source_label),
    }
    return _gl_fill(GL_STATUS_FIELDS, (res.gl_data or {}).get("status", []), own, "")


def _gl_results(res: MeasurementResult) -> List[List[str]]:
    cached = getattr(res, "_gl_results_cache", None)
    if cached is not None:
        return cached
    data = res.gl_data or {}
    own: Dict[str, str] = {}
    received = data.get("results", [])
    if not {(name, caption) for name, caption, _ in received} >= set(GL_RESULT_FIELDS):
        numbers = _gl_computed_results(res)
        if not res.gl_data and res.lux > 0:
            numbers["Y2"] = float(res.lux)   # luksy z Sekonica, a nie z sumy widma, żeby plik zgadzał się z miernikiem
        for name in (*GL_METER_ONLY_RESULTS, "PAR"):   # w tekstowej odpowiedzi miernika są dokładniejsze niż w programie
            if name in data.get("results_text", {}):
                numbers[name] = data["results_text"][name]
        for name, value in numbers.items():
            own[name] = value if isinstance(value, str) else (f"{value:.6f}" if math.isfinite(value) else "NaN")
    rows = _gl_fill(GL_RESULT_FIELDS, received, own, "NaN")
    res._gl_results_cache = rows
    return rows


def write_gl_csv(f, res: MeasurementResult) -> None:
    """Jeden pomiar w układzie CSV GL SpectroSoft: opis, a pod nim widmo 340–780 nm w mW/m²/nm z przecinkiem dziesiętnym."""
    writer = csv.writer(f, delimiter=";", quoting=csv.QUOTE_MINIMAL, lineterminator="\r\n")
    writer.writerow([";GL_SpectroSoft", GL_CSV_VERSION, ""])
    writer.writerow([";Name", _csv_safe_cell(res.name), ""])
    writer.writerow([";unit1", GL_SPECTRAL_UNIT, ""])
    writer.writerow([";unit2", "lx", ""])
    writer.writerow([";interpolation", "NN", ""])
    status = {name: value for name, _, value in _gl_status(res)}
    for name in sorted(status, key=str.lower):
        writer.writerow([";status", name, _csv_safe_cell(status[name])])
    writer.writerow([";Wavelength [nm]", "Value [mW/m²/nm]", ""])
    values = np.interp(GL_WL_1NM, *_gl_rows(res))
    if res.gl_data:
        values[-1] = values[-2]   # GL powtarza w wierszu 780 wartość z 779 nm
    for wl, value in zip(GL_WL_1NM, values):
        writer.writerow([f"{wl:.0f}", f"{value:g}".replace(".", ","), ""])


def _gl_double(value: float) -> str:
    """Liczba zapisana tak jak w plikach GL (notacja Java: 0.5, 27.97, -5.57E-4)."""
    value = float(value)
    if value == 0.0 or 1e-3 <= abs(value) < 1e7:
        return repr(value)
    digits, exponent = f"{Decimal(repr(value)).normalize():E}".split("E")
    return f"{digits if '.' in digits else digits + '.0'}E{int(exponent)}"


def build_gl_mmg_xml(measurements: List[Tuple[MeasurementResult, str]]) -> str:
    """Plik MMG programu GL SpectroSoft z jednym lub wieloma pomiarami. Do każdego pomiaru należy kolor linii #RRGGBB."""
    def text(value: object) -> str:
        printable = "".join(ch if ch.isprintable() or ch == "\n" else " " for ch in str(value))   # XML nie dopuszcza znaków sterujących
        return _xml_escape(printable, {'"': "&quot;"})

    def parameters(rows: List[List[str]]) -> List[str]:
        return [f'  <parameter caption="{text(caption)}" name="{text(name)}">{text(value)}</parameter>' for name, caption, value in rows]

    out: List[str] = []
    single = len(measurements) == 1
    for res, color in measurements:
        wl, values = _gl_rows(res)
        top = float(np.max(np.interp(GL_WL_1NM, wl, values)))   # wysokość wykresu po otwarciu pliku
        out += ['<measurement version="0.0.1">', " <status>", *parameters(_gl_status(res)), " </status>"]
        out += [
            " <data>",
            '  <range minimum="340" maximum="780"/>',
            f'  <coefficient_y value="{GL_LUX_COEFFICIENT}" unit1="{GL_SPECTRAL_UNIT}" unit2="lx"/>',
            '  <interpolation type="NN"/>',
            *(f'  <row value="{_gl_double(v)}" wavelength="{_gl_double(w)}"/>' for w, v in zip(wl, values)),
            " </data>",
            f' <results software="{GL_RESULTS_VERSION}" version="0.0.2">',
            *parameters(_gl_results(res)),
            " </results>",
            f' <presenter source="device" spx_version="" version="{GL_PRESENTER_VERSION}">',
            f'  <zoom min_x="331.2" max_x="788.8" min_y="0" max_y="{1.02 * max(top, 1e-3):g}"/>',
            f'  <line color="{color.lstrip("#").lower()}" width="1"/>',
            '  <interpolation step="1"/>',
            '  <calculation range_min="340" range_max="780" norma="0" step="5"/>',
        ]
        for chart in ("chart1931", "chart1960", "chart1976"):
            out += [f"  <{chart}>", '   <zoom y="0" width="1" x="0" height="1"/>', f"  </{chart}>"]
        out += [f"  <caption>{text(res.name)}</caption>", " </presenter>", " <note></note>" if single else " <note/>", "</measurement>"]
    # Plik pojedynczego pomiaru ma w GL końce wierszy CRLF w ramie pliku, a plik grupy wszędzie LF
    eol = "\r\n" if single else "\n"
    head = f'<?xml version="1.0" encoding="UTF-8"?>{eol}<measurement_group>{eol}'
    return head + "\n".join(out) + f"\n</measurement_group>{eol}"


# ==============================================================================
# USB DLA GL SPECTIS: MIERNIK Z SYSTEMEM ANDROID (PROTOKÓŁ ADB)
# ==============================================================================
# Według instrukcji GL SPECTIS 1.0 Touch miernik łączy się przez USB za pomocą sterownika "Android USB Driver".
# Taki kabel daje dostęp przez ADB. Poniżej jest tylko tyle tego protokołu, ile trzeba,
# żeby otworzyć w mierniku port TCP i wysłać te same polecenia co przez Wi-Fi.
ADB_VERSION = 0x01000000
ADB_MAX_PAYLOAD = 4096
ADB_USB_INTERFACE = (0xFF, 0x42, 0x01)
ADB_CNXN, ADB_AUTH, ADB_OPEN, ADB_OKAY, ADB_CLSE, ADB_WRTE = (
    int.from_bytes(name, "little") for name in (b"CNXN", b"AUTH", b"OPEN", b"OKAY", b"CLSE", b"WRTE")
)


class AdbError(OSError):
    """Błąd połączenia z miernikiem przez kabel USB."""


class AdbRsaKey:
    """Klucz, którym program przedstawia się miernikowi. Powstaje raz i zostaje w folderze ustawień programu."""

    BITS = 2048
    EXPONENT = 65537
    SHA1_PREFIX = bytes.fromhex("3021300906052b0e03021a05000414")

    def __init__(self, n: int, d: int):
        self.n = n
        self.d = d

    @staticmethod
    def _random_prime(bits: int) -> int:
        small = [p for p in range(3, 2000, 2) if all(p % q for q in range(3, int(p ** 0.5) + 1, 2))]
        while True:
            cand = secrets.randbits(bits) | (3 << (bits - 2)) | 1
            if any(cand % p == 0 for p in small) or cand % AdbRsaKey.EXPONENT == 1:
                continue
            odd, shift = cand - 1, 0
            while odd % 2 == 0:
                odd //= 2
                shift += 1
            for _ in range(24):   # test Millera-Rabina
                x = pow(secrets.randbelow(cand - 3) + 2, odd, cand)
                if x in (1, cand - 1):
                    continue
                for _ in range(shift - 1):
                    x = x * x % cand
                    if x == cand - 1:
                        break
                else:
                    break
            else:
                return cand

    @classmethod
    def generate(cls) -> "AdbRsaKey":
        p = q = cls._random_prime(cls.BITS // 2)
        while q == p:
            q = cls._random_prime(cls.BITS // 2)
        return cls(p * q, pow(cls.EXPONENT, -1, (p - 1) * (q - 1)))

    @classmethod
    def load_or_create(cls, path: Path) -> "AdbRsaKey":
        try:
            data = _safe_read_json_file(path) or {}
            key = cls(int(data["n"], 16), int(data["d"], 16))
            if key.n.bit_length() == cls.BITS and pow(pow(2, key.d, key.n), cls.EXPONENT, key.n) == 2:
                return key
        except (KeyError, TypeError, ValueError, OSError):
            pass
        key = cls.generate()
        _atomic_write(path, lambda f: json.dump({"n": f"{key.n:x}", "d": f"{key.d:x}"}, f))
        return key

    def sign(self, token: bytes) -> bytes:
        size = self.BITS // 8
        tail = b"\x00" + self.SHA1_PREFIX + token
        block = b"\x00\x01" + b"\xff" * (size - 2 - len(tail)) + tail
        return pow(int.from_bytes(block, "big"), self.d, self.n).to_bytes(size, "big")

    def public_key(self) -> bytes:
        """Klucz publiczny w formacie Androida: długość, n0inv, n, R^2 mod n, wykładnik."""
        size = self.BITS // 8
        blob = struct.pack("<II", size // 4, -pow(self.n, -1, 1 << 32) % (1 << 32))
        blob += self.n.to_bytes(size, "little")
        blob += pow(2, 2 * self.BITS, self.n).to_bytes(size, "little")
        blob += struct.pack("<I", self.EXPONENT)
        return base64.b64encode(blob) + b" SekonicLAB\x00"


class AdbUsbTransport:
    """Surowe pakiety USB interfejsu ADB (pyusb + libusb dołączone do programu)."""

    def __init__(self, dev):
        import usb.core as usb_core  # type: ignore
        import usb.util as usb_util  # type: ignore

        self._usb_core, self._usb_util, self._dev = usb_core, usb_util, dev
        intf = adb_interface_of(dev)
        if intf is None:
            raise AdbError(t_bi("The device has no Android (ADB) interface.", "Urządzenie nie ma interfejsu Android (ADB)."))
        self._intf_no = intf.bInterfaceNumber

        def endpoint(direction):
            return usb_util.find_descriptor(
                intf,
                custom_match=lambda e: usb_util.endpoint_direction(e.bEndpointAddress) == direction
                and usb_util.endpoint_type(e.bmAttributes) == usb_util.ENDPOINT_TYPE_BULK,
            )

        self._ep_in, self._ep_out = endpoint(usb_util.ENDPOINT_IN), endpoint(usb_util.ENDPOINT_OUT)
        if self._ep_in is None or self._ep_out is None:
            raise AdbError(t_bi("The Android (ADB) interface is incomplete.", "Interfejs Android (ADB) jest niekompletny."))
        try:
            usb_util.claim_interface(dev, self._intf_no)
        except NotImplementedError as exc:
            raise AdbError(t_bi(
                "Windows has no Android USB Driver for this device. It is part of the GL SPECTROSOFT installer.",
                "Windows nie ma dla tego urządzenia sterownika Android USB Driver. Jest on w instalatorze GL SPECTROSOFT.",
            )) from exc
        except usb_core.USBError as exc:
            raise AdbError(t_bi(
                f"Another program is using the meter, for example GL SPECTROSOFT or adb. Close it and try again. ({exc})",
                f"Miernika używa inny program, np. GL SPECTROSOFT albo adb. Zamknij go i spróbuj ponownie. ({exc})",
            )) from exc

    def read(self, size: int, timeout_s: float) -> bytes:
        """Zwraca b"", gdy w podanym czasie nic nie przyszło."""
        try:
            return bytes(self._ep_in.read(size, max(1, int(timeout_s * 1000))))
        except self._usb_core.USBTimeoutError:
            return b""

    def write(self, data: bytes) -> None:
        self._ep_out.write(data, 5000)
        if len(data) % self._ep_out.wMaxPacketSize == 0:
            self._ep_out.write(b"", 5000)   # pusty pakiet kończy transfer o długości równej wielokrotności pakietu

    def close(self) -> None:
        try:
            self._usb_util.release_interface(self._dev, self._intf_no)
        except Exception:
            pass
        self._usb_util.dispose_resources(self._dev)


class AdbLink:
    """Jedno połączenie ADB. Strumienie są otwierane po kolei (pilnuje tego GLSpectisWiFiClient)."""

    def __init__(self, transport):
        self._io = transport
        self._next_id = 1
        self.banner = ""
        self.dead = False
        self.cancelled = threading.Event()

    def send(self, cmd: int, arg0: int, arg1: int, payload: bytes = b"") -> None:
        head = struct.pack("<6I", cmd, arg0, arg1, len(payload), sum(payload) & 0xFFFFFFFF, cmd ^ 0xFFFFFFFF)
        try:
            self._io.write(head)
            if payload:
                self._io.write(payload)
        except Exception as exc:
            self._lost(exc)

    def _lost(self, exc: Exception):
        self.dead = True
        raise AdbError(t_bi(f"USB connection with the meter was lost ({exc}).", f"Utracono połączenie USB z miernikiem ({exc}).")) from exc

    def _read(self, size: int, deadline: float) -> bytes:
        out = b""
        while len(out) < size:
            left = deadline - time.monotonic()
            if left <= 0 or self.cancelled.is_set():
                break
            try:
                out += self._io.read(size - len(out), min(left, 0.25))
            except Exception as exc:
                self._lost(exc)
        return out

    def receive(self, timeout_s: float) -> Optional[Tuple[int, int, int, bytes]]:
        """Następna wiadomość z miernika albo None, gdy minął czas."""
        head = self._read(24, time.monotonic() + timeout_s)
        if not head:
            return None
        cmd, arg0, arg1, size, _checksum, magic = struct.unpack("<6I", head) if len(head) == 24 else (0,) * 6
        if magic != cmd ^ 0xFFFFFFFF or size > 1024 * 1024:
            self._lost(RuntimeError(t_bi("unexpected data, reconnect the cable", "nieoczekiwane dane, podłącz kabel ponownie")))
        payload = self._read(size, time.monotonic() + 5.0) if size else b""
        if len(payload) != size:
            self._lost(RuntimeError(t_bi("incomplete packet", "niepełny pakiet")))
        return cmd, arg0, arg1, payload

    def connect(self, key_loader, timeout_s: float = 8.0, approval_s: float = 60.0) -> None:
        self.send(ADB_CNXN, ADB_VERSION, ADB_MAX_PAYLOAD, b"host::\x00")
        deadline = time.monotonic() + timeout_s
        key = None
        while time.monotonic() < deadline and not self.cancelled.is_set():
            msg = self.receive(min(1.0, max(0.05, deadline - time.monotonic())))
            if msg is None:
                continue
            cmd, arg0, _arg1, payload = msg
            if cmd == ADB_CNXN:
                self.banner = payload.rstrip(b"\x00").decode("utf-8", errors="replace")
                return
            if cmd == ADB_AUTH and arg0 == 1:
                if key is None:
                    key = key_loader()
                    deadline = time.monotonic() + timeout_s
                    self.send(ADB_AUTH, 2, 0, key.sign(payload))
                else:   # miernik nie zna jeszcze tego komputera i pyta o zgodę na swoim ekranie
                    deadline = time.monotonic() + approval_s
                    self.send(ADB_AUTH, 3, 0, key.public_key())
        if key is not None:
            raise AdbError(t_bi(
                "The meter did not accept this computer. Confirm USB debugging on the meter's screen and try again.",
                "Miernik nie zaakceptował tego komputera. Potwierdź debugowanie USB na ekranie miernika i spróbuj ponownie.",
            ))
        raise AdbError(t_bi("The meter does not answer over USB.", "Miernik nie odpowiada przez USB."))

    def open(self, service: str, timeout_s: float = 5.0) -> "AdbStream":
        local_id = self._next_id
        self._next_id += 1
        self.send(ADB_OPEN, local_id, 0, service.encode("utf-8") + b"\x00")
        deadline = time.monotonic() + timeout_s
        while (left := deadline - time.monotonic()) > 0 and not self.cancelled.is_set():
            msg = self.receive(left)
            if msg is None or msg[2] != local_id:
                continue   # spóźniona wiadomość z poprzedniego strumienia
            if msg[0] == ADB_OKAY:
                return AdbStream(self, local_id, msg[1], timeout_s)
            if msg[0] == ADB_CLSE:
                raise ConnectionRefusedError(t_bi(f"The meter refused: {service}", f"Miernik odmówił: {service}"))
        raise AdbError(t_bi("The meter does not answer over USB.", "Miernik nie odpowiada przez USB."))

    def listening_ports(self) -> List[int]:
        """Porty TCP, na których miernik czeka na połączenie (tylko odczyt /proc/net/tcp)."""
        text = b""
        with self.open("shell:cat /proc/net/tcp /proc/net/tcp6") as stream:
            deadline = time.monotonic() + 5.0
            try:
                while time.monotonic() < deadline and (part := stream.recv(65536)):
                    text += part
            except socket.timeout:
                pass
        found = re.findall(rb"^\s*\d+:\s+[0-9A-F]+:([0-9A-F]{4})\s+[0-9A-F]+:[0-9A-F]{4}\s+0A\s", text, re.M)
        return sorted({int(port, 16) for port in found})

    def close(self) -> None:
        self._io.close()


class AdbStream:
    """Port TCP miernika otwarty przez USB. Ma te metody gniazda, których używa GLSpectisWiFiClient."""

    def __init__(self, link: AdbLink, local_id: int, remote_id: int, timeout_s: float):
        self._link, self._local, self._remote = link, local_id, remote_id
        self._timeout = timeout_s
        self._buf = bytearray()
        self._closed = False

    def __enter__(self) -> "AdbStream":
        return self

    def __exit__(self, *_exc) -> None:
        self.close()

    def settimeout(self, timeout_s: float) -> None:
        self._timeout = timeout_s

    def _pump(self, timeout_s: float) -> Optional[int]:
        """Odbiera jedną wiadomość i zwraca jej typ (None: minął czas)."""
        msg = self._link.receive(timeout_s)
        if msg is None or msg[2] != self._local:
            return None
        if msg[0] == ADB_WRTE:
            self._buf.extend(msg[3])
            self._link.send(ADB_OKAY, self._local, self._remote)
        elif msg[0] == ADB_CLSE:
            self._closed = True
        return msg[0]

    def sendall(self, data: bytes) -> None:
        for pos in range(0, len(data), ADB_MAX_PAYLOAD):
            self._link.send(ADB_WRTE, self._local, self._remote, data[pos:pos + ADB_MAX_PAYLOAD])
            deadline = time.monotonic() + self._timeout
            while self._pump(max(0.05, deadline - time.monotonic())) != ADB_OKAY:
                if self._closed:
                    raise ConnectionResetError(t_bi("The meter closed the connection.", "Miernik zamknął połączenie."))
                if time.monotonic() >= deadline or self._link.cancelled.is_set():
                    raise socket.timeout("timed out")

    def recv(self, size: int) -> bytes:
        deadline = time.monotonic() + self._timeout
        while not self._buf and not self._closed:
            left = deadline - time.monotonic()
            if left <= 0 or self._link.cancelled.is_set():
                raise socket.timeout("timed out")
            self._pump(left)
        out = bytes(self._buf[:size])
        del self._buf[:size]
        return out

    def shutdown(self, _how: int) -> None:
        self._link.cancelled.set()

    def close(self) -> None:
        if not self._closed and not self._link.dead:
            self._closed = True
            self._link.send(ADB_CLSE, self._local, self._remote)


def adb_interface_of(dev):
    """Interfejs ADB urządzenia USB albo None."""
    for cfg in dev:
        for intf in cfg:
            if (intf.bInterfaceClass, intf.bInterfaceSubClass, intf.bInterfaceProtocol) == ADB_USB_INTERFACE:
                return intf
    return None


def list_adb_devices(backend) -> List[dict]:
    """
    Urządzenia USB z interfejsem Android. `ready` = sterownik pozwala się z nimi połączyć.
    Działa też bez sterownika, bo deskryptory podaje sam system.
    """
    import usb.core as usb_core  # type: ignore
    import usb.util as usb_util  # type: ignore

    found = []
    for dev in usb_core.find(find_all=True, backend=backend):
        try:
            if adb_interface_of(dev) is None:
                continue
        except (usb_core.USBError, NotImplementedError):
            continue
        name, ready = "", True
        try:
            dev.get_active_configuration()
            parts = [usb_util.get_string(dev, idx) for idx in (dev.iManufacturer, dev.iProduct) if idx]
            name = _clean_device_text(" ".join(p for p in parts if p))
        except (usb_core.USBError, NotImplementedError, ValueError):
            ready = False
        finally:
            usb_util.dispose_resources(dev)
        found.append({
            "dev": dev,
            "ready": ready,
            "is_gl": re.search(r"spectis|gl[ _-]?optic", name, re.I) is not None,
            "label": f"{name or t_bi('Android device', 'Urządzenie Android')} ({dev.idVendor:04X}:{dev.idProduct:04X})",
        })
    return found


def _clean_device_text(text: str) -> str:
    return "".join(ch for ch in text if ch.isprintable()).strip()[:80]


# ==============================================================================
# ADAPTER WI-FI DLA GL OPTIC: GL SPECTIS 1.0 TOUCH + FLICKER
# ==============================================================================
class GLSpectisWiFiClient:
    """
    Klient Wi-Fi (TCP/XML z automatycznym fallbackiem HTTP/XML/JSON)
    dla spektrometru GL SPECTIS 1.0 Touch + Flicker.
    Obsługuje ręczne podanie adresu IP/portu oraz skanowanie sieci lokalnej.
    Po connect_usb() te same polecenia idą kablem USB, aż do disconnect_usb().
    """

    def __init__(self, host: str = "", port: int = GL_SPECTIS_DEFAULT_PORT, timeout: float = 5.0):
        self._lock = threading.Lock()
        self.host = str(host or "").strip()
        self.port = int(port or GL_SPECTIS_DEFAULT_PORT)
        self.timeout = max(1.0, float(timeout or 5.0))
        self.last_device_info: str = ""
        self.last_details: Optional[dict] = None      # dane GL z ostatniego pomiaru (parse_gl_details + surowe widmo)
        self._io_lock = threading.Lock()              # kolejka poleceń do urządzenia (osobno od ustawień)
        self._cancel_event = threading.Event()
        self._sock_lock = threading.Lock()
        self._active_socks: Set[socket.socket] = set()
        self._known_variant: Dict[Tuple[str, int, bool], Tuple[str, str]] = {}
        self._usb_link: Optional[AdbLink] = None
        self._usb_target: Optional[Tuple[str, int]] = None   # adres używany zamiast Wi-Fi, gdy działa połączenie USB
        self._usb_opening: Optional[AdbLink] = None          # połączenie w trakcie nawiązywania (do przerwania)
        self.usb_label = ""

    # --- Połączenie USB -------------------------------------------------------
    @property
    def usb_connected(self) -> bool:
        return self._usb_target is not None

    @staticmethod
    def spectrosoft_running() -> bool:
        """GL SPECTROSOFT na tym komputerze obsługuje miernik podłączony przez USB i przyjmuje polecenia TCP."""
        try:
            with socket.create_connection(("127.0.0.1", GL_SPECTROSOFT_PORT), timeout=0.5):
                return True
        except OSError:
            return False

    def connect_usb(self, device: Optional[dict]) -> str:
        """Łączy z miernikiem przez kabel (`device` z list_adb_devices) albo, gdy None, przez GL SPECTROSOFT."""
        self.disconnect_usb()
        with self._io_lock:
            if device is None:
                self._usb_target = ("127.0.0.1", GL_SPECTROSOFT_PORT)
                self.usb_label = "GL SPECTROSOFT"
                return t_bi(
                    f"Connected through GL SPECTROSOFT on this computer (port {GL_SPECTROSOFT_PORT}). "
                    "The meter selected in GL SPECTROSOFT will take the measurements.",
                    f"Połączono przez GL SPECTROSOFT na tym komputerze (port {GL_SPECTROSOFT_PORT}). "
                    "Pomiary wykona miernik wybrany w GL SPECTROSOFT.",
                )
            link = AdbLink(AdbUsbTransport(device["dev"]))
            self._usb_opening = link
            try:
                link.connect(lambda: AdbRsaKey.load_or_create(_app_base_dir() / "gl_usb_key.json"))
                port = self._find_usb_port(link)
            except Exception:
                link.close()
                raise
            finally:
                self._usb_opening = None
            self._usb_link, self._usb_target, self.usb_label = link, (GL_USB_HOST, port), device["label"]
            return t_bi(
                f"Connected over USB: {device['label']}, meter port {port}. Take a measurement to check the data.",
                f"Połączono przez USB: {device['label']}, port miernika {port}. Wykonaj pomiar, aby sprawdzić dane.",
            )

    def _find_usb_port(self, link: AdbLink) -> int:
        """Port, na którym program miernika czeka na polecenia: najpierw ten z pola Wi-Fi, potem pozostałe otwarte."""
        listening = [p for p in link.listening_ports() if p not in (5037, 5555, 80, 8000, 8080)]   # ADB i HTTP
        known = [p for p in (self.port, *GL_SPECTIS_SCAN_PORTS, GL_SPECTROSOFT_PORT) if p in listening]
        for port in [*known, *(p for p in listening if p not in known)]:
            try:
                link.open(f"tcp:{port}").close()
                return port
            except ConnectionRefusedError:
                continue
        raise AdbError(t_bi(
            "The meter is connected, but no program on it is waiting for commands. Open the measurement screen on the meter "
            "and try again, or start GL SPECTROSOFT PRO and click Connect USB.",
            "Miernik jest podłączony, ale żaden program w nim nie czeka na polecenia. Otwórz ekran pomiaru na mierniku "
            "i spróbuj ponownie albo uruchom GL SPECTROSOFT PRO i kliknij Połącz USB.",
        ))

    def disconnect_usb(self) -> None:
        with self._io_lock:
            link, self._usb_link, self._usb_target, self.usb_label = self._usb_link, None, None, ""
            if link is not None:
                link.close()

    def cancel(self) -> None:
        """Przerywa trwającą komunikację (zamykanie programu)."""
        self._cancel_event.set()
        opening = self._usb_opening
        if opening is not None:
            opening.cancelled.set()
        with self._sock_lock:
            socks = list(self._active_socks)
        for sock in socks:
            try:
                sock.shutdown(socket.SHUT_RDWR)
            except OSError:
                pass

    def _track_socket(self, sock: Optional[socket.socket], active: bool) -> None:
        if sock is None:
            return
        with self._sock_lock:
            if active:
                self._active_socks.add(sock)
            else:
                self._active_socks.discard(sock)

    def configure(self, host: str, port: int = GL_SPECTIS_DEFAULT_PORT, timeout: float = 5.0) -> None:
        with self._lock:
            self.host = str(host or "").strip()
            self.port = max(1, min(65535, int(port or GL_SPECTIS_DEFAULT_PORT)))
            self.timeout = max(1.0, min(60.0, float(timeout or 5.0)))

    def get_config(self) -> Tuple[str, int, float]:
        with self._lock:
            return self.host, self.port, self.timeout

    @staticmethod
    def _recv_tcp_message(sock: socket.socket, total_timeout: float, max_bytes: int = MAX_GL_RESPONSE_BYTES) -> str:
        """Odbiera odpowiedź XML/JSON z gniazda TCP (bufor liniowy O(N), limit rozmiaru, ochrona XML)."""
        buf = bytearray()
        deadline = time.monotonic() + total_timeout
        sock.settimeout(min(total_timeout, 1.5))
        while time.monotonic() < deadline:
            try:
                data = sock.recv(65536)
                if not data:
                    break
                if len(buf) + len(data) > max_bytes:
                    raise RuntimeError(f"Odpowiedź z GL SPECTIS przekroczyła limit bezpieczeństwa ({max_bytes // (1024 * 1024)} MB).")
                buf.extend(data)
                tail = bytes(buf[-128:]).rstrip()
                if tail.endswith(b">"):
                    joined = buf.decode("utf-8", errors="replace").strip()
                    if joined.startswith("<") and (
                        joined.endswith("/>")
                        or re.search(r"</[A-Za-z0-9_:-]+>\s*$", joined) is not None
                    ):
                        try:
                            _safe_xml_fromstring(joined)
                            break
                        except Exception:
                            pass
                elif tail.endswith(b"}"):
                    joined = buf.decode("utf-8", errors="replace").strip()
                    if joined.startswith("{") and joined.endswith("}"):
                        try:
                            json.loads(joined)
                            break
                        except Exception:
                            pass
                sock.settimeout(0.35)
            except socket.timeout:
                if buf:
                    break
            except OSError:
                break
        return buf.decode("utf-8", errors="replace").strip()

    def _open_channel(self, host: str, port: int, timeout: float):
        if host == GL_USB_HOST:
            if self._usb_link is None:
                raise AdbError(t_bi("The meter is not connected over USB.", "Miernik nie jest połączony przez USB."))
            return self._usb_link.open(f"tcp:{port}", timeout)
        return socket.create_connection((_validate_local_host(host), max(1, min(65535, int(port)))), timeout=timeout)

    def _send_tcp_command(self, host: str, port: int, cmd: str, timeout: float) -> str:
        with self._open_channel(host, port, timeout) as sock:
            self._track_socket(sock, True)
            try:
                sock.sendall((cmd.strip() + "\r\n").encode("utf-8"))
                return self._recv_tcp_message(sock, total_timeout=timeout)
            finally:
                self._track_socket(sock, False)

    def _http_get_text(self, host: str, port: int, path: str, timeout: float) -> str:
        safe_host = _validate_local_host(host)
        safe_port = max(1, min(65535, int(port)))
        if not path.startswith("/") or any(ch.isspace() or ord(ch) < 32 for ch in path):
            raise ValueError("Niepoprawna ścieżka zapytania HTTP.")
        # http.client nie podąża za przekierowaniami i omija systemowe proxy (połączenie bezpośrednie w sieci LAN)
        conn = http.client.HTTPConnection(safe_host, safe_port, timeout=timeout)
        sock = None
        try:
            conn.connect()
            sock = conn.sock
            self._track_socket(sock, True)
            conn.request("GET", path, headers={"User-Agent": f"SekonicLAB/{APP_VERSION}"})
            resp = conn.getresponse()
            if resp.status != 200:
                raise RuntimeError(f"HTTP {resp.status} {resp.reason}")
            raw = resp.read(MAX_GL_RESPONSE_BYTES + 1)
            if len(raw) > MAX_GL_RESPONSE_BYTES:
                raise RuntimeError("Odpowiedź HTTP z GL SPECTIS przekroczyła limit rozmiaru.")
            return raw.decode("utf-8", errors="replace").strip()
        finally:
            self._track_socket(sock, False)
            conn.close()

    @staticmethod
    def _extract_xml_info_summary(raw_text: str) -> str:
        cleaned = raw_text.strip()
        if not cleaned:
            return ""
        if cleaned.startswith("HTTP/"):
            parts = re.split(r"\r?\n\r?\n", cleaned, maxsplit=1)
            cleaned = parts[1].strip() if len(parts) == 2 else ""
        if cleaned.startswith("{"):
            try:
                obj = json.loads(cleaned)
                if isinstance(obj, dict):
                    bits = [f"{k}: {v}" for k, v in obj.items() if isinstance(v, (str, int, float)) and str(v).strip()][:8]
                    if bits:
                        return "\n".join(bits)
            except Exception:
                pass
        if "<" in cleaned:
            try:
                xml_body = cleaned[cleaned.find("<"):]
                root = _safe_xml_fromstring(xml_body)
                fields: List[str] = []
                for k, v in root.attrib.items():
                    if str(v).strip():
                        fields.append(f"{k}: {v}")
                for elem in root.iter():
                    tag = elem.tag.split("}")[-1]
                    txt = (elem.text or "").strip()
                    if txt and len(txt) < 120 and tag.lower() not in ("spectrum", "spectraldata", "spectral_data", "spd", "values"):
                        fields.append(f"{tag}: {txt}")
                if fields:
                    return "\n".join(fields[:10])
            except Exception:
                pass
        return cleaned[:240]

    @classmethod
    def parse_spectrum_payload(cls, raw_text: str) -> Tuple[np.ndarray, np.ndarray, Optional[float], str]:
        """
        Parsuje odpowiedź pomiarową GL SPECTIS 1.0 Touch + Flicker (XML lub JSON).
        Zwraca (wavelengths, spd, native_lux, status_note).
        """
        wls, spd, native_lux, note = cls._parse_raw_spectrum(raw_text)
        return wls, np.maximum(spd, 0.0), native_lux, note

    @staticmethod
    def _parse_raw_spectrum(raw_text: str) -> Tuple[np.ndarray, np.ndarray, Optional[float], str]:
        """Jak parse_spectrum_payload, ale widmo zachowuje wartości ujemne (szum ciemny), które GL zapisuje w plikach."""
        text = (raw_text or "").strip()
        if not text:
            raise RuntimeError("Pusta odpowiedź ze spektrometru GL SPECTIS.")

        if text.startswith("HTTP/"):
            parts = re.split(r"\r?\n\r?\n", text, maxsplit=1)
            text = parts[1].strip() if len(parts) == 2 else ""

        wls_list: List[float] = []
        spd_list: List[float] = []
        native_lux: Optional[float] = None
        flicker_parts: List[str] = []

        if text.startswith("{"):
            obj = json.loads(text)
            if not isinstance(obj, dict):
                raise RuntimeError("Nieoczekiwany format JSON z GL SPECTIS.")
            for lk in ("lux", "illuminance", "ev", "Ev", "E"):
                if lk in obj and _safe_float(obj.get(lk)) is not None:
                    native_lux = _safe_float(obj.get(lk))
                    break
            for fk, flbl in (
                ("flicker_percent", "Flicker"), ("percent_flicker", "Flicker"), ("pf", "Flicker"),
                ("flicker_index", "FI"), ("fi", "FI"), ("svm", "SVM"), ("pstlm", "PstLM"),
                ("flicker_freq", "Freq"), ("frequency", "Freq"),
            ):
                if fk in obj and _safe_float(obj.get(fk)) is not None:
                    fv = _safe_float(obj.get(fk))
                    if flbl == "Flicker":
                        flicker_parts.append(f"Flicker: {fv:.1f}%")
                    elif flbl == "Freq":
                        flicker_parts.append(f"{fv:.1f} Hz")
                    else:
                        flicker_parts.append(f"{flbl}: {fv:.3f}")

            spec = obj.get("spectrum") or obj.get("spectral_data") or obj.get("spd")
            if isinstance(spec, dict):
                pairs = []
                for k, v in spec.items():
                    wf = _safe_float(k)
                    vf = _safe_float(v)
                    if wf is not None and vf is not None:
                        pairs.append((wf, vf))
                pairs.sort(key=lambda t: t[0])
                wls_list = [p[0] for p in pairs]
                spd_list = [p[1] for p in pairs]
            elif isinstance(spec, list) and spec:
                if isinstance(spec[0], dict):
                    pairs = []
                    for item in spec:
                        wf = _safe_float(item.get("wavelength") or item.get("wl") or item.get("lambda") or item.get("nm"))
                        vf = _safe_float(item.get("value") or item.get("val") or item.get("power") or item.get("irradiance"))
                        if wf is not None and vf is not None:
                            pairs.append((wf, vf))
                    pairs.sort(key=lambda t: t[0])
                    wls_list = [p[0] for p in pairs]
                    spd_list = [p[1] for p in pairs]
                else:
                    spd_list = [float(_safe_float(x) or 0.0) for x in spec]
                    wls_raw = obj.get("wavelengths") or obj.get("wl")
                    if isinstance(wls_raw, list) and len(wls_raw) == len(spd_list):
                        wls_list = [float(_safe_float(x) or 0.0) for x in wls_raw]
                    else:
                        w_start = _safe_float(obj.get("start_wl") or obj.get("lambda_start"))
                        w_step = _safe_float(obj.get("step_wl") or obj.get("step"))
                        if w_start is not None and w_step is not None and w_step > 0:
                            wls_list = [w_start + i * w_step for i in range(len(spd_list))]

        elif "<" in text:
            xml_body = text[text.find("<"):]
            root = _safe_xml_fromstring(xml_body)
            for elem in root.iter():
                tag_l = elem.tag.split("}")[-1].lower()
                if tag_l == "error" and (elem.text or "").strip():
                    raise RuntimeError(f"GL SPECTIS zwrócił błąd: {(elem.text or '').strip()}")
                if tag_l in ("lux", "illuminance", "ev", "photopic_lux") and native_lux is None:
                    native_lux = _safe_float(elem.text)
                elif tag_l == "results" and native_lux is None:   # wiersze "kod wartość jednostka", np. "Y2 1017,82 lx"
                    lux_row = re.search(r"^\s*Y(?:2|10)?\s+(\d+(?:[.,]\d+)?)\s*lx\b", elem.text or "", re.M)
                    if lux_row:
                        native_lux = float(lux_row.group(1).replace(",", "."))
                elif tag_l == "parameter" and elem.get("name") == "Y2" and native_lux is None:   # jak w plikach MMG
                    native_lux = _safe_float(elem.text)
                elif tag_l in ("flicker_percent", "percent_flicker", "flickerpercent", "pf"):
                    fv = _safe_float(elem.text)
                    if fv is not None:
                        flicker_parts.append(f"Flicker: {fv:.1f}%")
                elif tag_l in ("flicker_index", "flickerindex", "fi"):
                    fv = _safe_float(elem.text)
                    if fv is not None:
                        flicker_parts.append(f"FI: {fv:.3f}")
                elif tag_l == "svm":
                    fv = _safe_float(elem.text)
                    if fv is not None:
                        flicker_parts.append(f"SVM: {fv:.3f}")
                elif tag_l in ("pstlm", "pst_lm"):
                    fv = _safe_float(elem.text)
                    if fv is not None:
                        flicker_parts.append(f"PstLM: {fv:.3f}")
                elif tag_l in ("flicker_frequency", "flicker_freq", "frequency"):
                    fv = _safe_float(elem.text)
                    if fv is not None and fv > 0:
                        flicker_parts.append(f"{fv:.1f} Hz")

            pairs_xml: List[Tuple[float, float]] = []
            for elem in root.iter():
                attrib_l = {k.lower(): v for k, v in elem.attrib.items()}
                wl_attr = None
                for wk in ("wavelength", "wl", "lambda", "nm", "x"):
                    if wk in attrib_l:
                        wl_attr = _safe_float(attrib_l[wk])
                        break
                if wl_attr is not None and 200.0 <= wl_attr <= 1200.0:
                    val_attr = None
                    for vk in ("value", "val", "y", "power", "intensity", "irradiance"):
                        if vk in attrib_l:
                            val_attr = _safe_float(attrib_l[vk])
                            break
                    if val_attr is None:
                        val_attr = _safe_float(elem.text)
                    if val_attr is not None:
                        pairs_xml.append((wl_attr, val_attr))

            if len(pairs_xml) >= 20:
                pairs_xml.sort(key=lambda t: t[0])
                wls_list = [p[0] for p in pairs_xml]
                spd_list = [p[1] for p in pairs_xml]
            else:
                for elem in root.iter():
                    tag_l = elem.tag.split("}")[-1].lower()
                    if tag_l in ("spectrum", "spectral_data", "spectraldata", "spd", "values", "data"):
                        raw_txt = (elem.text or "").strip()
                        nums = [float(x.replace(",", ".")) for x in re.findall(r"[-+]?\d+(?:[.,]\d+)?(?:[eE][-+]?\d+)?", raw_txt)]
                        pair_wls = nums[::2]
                        if len(nums) >= 40 and len(nums) % 2 == 0 and 200.0 <= pair_wls[0] and pair_wls[-1] <= 1200.0 and all(
                            a < b for a, b in zip(pair_wls, pair_wls[1:])
                        ):   # wiersze "długość_fali wartość", np. "340 2,7807"
                            wls_list, spd_list = pair_wls, nums[1::2]
                            break
                        if len(nums) >= 40:
                            spd_list = nums
                            attrib_l = {k.lower(): v for k, v in elem.attrib.items()}
                            w_start = _safe_float(attrib_l.get("start") or attrib_l.get("min") or attrib_l.get("lambda_start"))
                            w_end = _safe_float(attrib_l.get("end") or attrib_l.get("max") or attrib_l.get("lambda_end"))
                            w_step = _safe_float(attrib_l.get("step") or attrib_l.get("interval"))
                            if w_start is not None and w_step is not None and w_step > 0:
                                wls_list = [w_start + i * w_step for i in range(len(spd_list))]
                            elif w_start is not None and w_end is not None and w_end > w_start:
                                wls_list = list(np.linspace(w_start, w_end, len(spd_list)))
                            break

        if not spd_list:
            snippet = text[:180].replace("\n", " ")
            raise RuntimeError(
                "Połączono z urządzeniem, ale nie rozpoznano wektora widmowego SPD w odpowiedzi.\n"
                f"Fragment odpowiedzi: {snippet}"
            )

        n = len(spd_list)
        if len(wls_list) != n:
            if n == 401:
                wls_arr = np.arange(380.0, 781.0, 1.0, dtype=float)
            elif n == 400:
                wls_arr = np.arange(380.0, 780.0, 1.0, dtype=float)
            elif n == 441:
                wls_arr = np.arange(340.0, 781.0, 1.0, dtype=float)
            elif n == 81:
                wls_arr = np.arange(380.0, 781.0, 5.0, dtype=float)
            elif n == 89:
                wls_arr = np.arange(340.0, 781.0, 5.0, dtype=float)
            else:
                wls_arr = np.linspace(380.0, 780.0, n, dtype=float)
        else:
            wls_arr = np.asarray(wls_list, dtype=float)

        spd_arr = np.asarray(spd_list, dtype=float)
        if native_lux is None and re.search(r"\bmW/m|<measurement\b", text):
            # Bez luksów z miernika skalę wyznacza jednostka podana w odpowiedzi. Dokument <measurement> GL jest w mW/m²/nm.
            spd_arr = spd_arr / 1000.0
        note = "GL SPECTIS Wi-Fi"
        if flicker_parts:
            note += " | " + " | ".join(flicker_parts[:4])
        return wls_arr, spd_arr, native_lux, note

    def test_connection(self) -> Tuple[bool, str]:
        host, port, timeout = self.get_config()
        if not host:
            return False, t_bi(
                "Enter the IP address of GL SPECTIS 1.0 Touch + Flicker or click 'Scan Wi-Fi'.",
                "Podaj adres IP spektrometru GL SPECTIS 1.0 Touch + Flicker lub kliknij 'Skanuj Wi-Fi'.",
            )
        try:
            host = _validate_local_host(host)
        except ValueError as exc:
            return False, str(exc)

        last_err = ""
        deadline = time.monotonic() + timeout * 3.0
        if port not in (80, 8080, 8000):
            try:
                for cmd in ("<get_info/>", "<info/>", '<command name="get_info"/>'):
                    if self._cancel_event.is_set() or time.monotonic() >= deadline:
                        break
                    try:
                        resp = self._send_tcp_command(host, port, cmd, timeout=timeout)
                        if resp:
                            summary = self._extract_xml_info_summary(resp)
                            self.last_device_info = summary
                            return True, t_bi(
                                f"Connected to GL SPECTIS over Wi-Fi ({host}:{port})!\n\n{summary}",
                                f"Połączono z GL SPECTIS po Wi-Fi ({host}:{port})!\n\n{summary}",
                            )
                    except OSError as exc:
                        last_err = str(exc)
                        break
                with socket.create_connection((host, port), timeout=timeout):
                    return True, t_bi(
                        f"TCP port {host}:{port} is open and reachable.\n(No banner returned for <get_info/> — device may wait for measurement trigger.)",
                        f"Port TCP {host}:{port} jest otwarty i osiągalny.\n(Brak odpowiedzi na <get_info/> — urządzenie może oczekiwać na wyzwalacz pomiaru.)",
                    )
            except Exception as exc:
                last_err = str(exc)

        for path in ("/info", "/api/info", "/status", "/"):
            if self._cancel_event.is_set() or time.monotonic() >= deadline:
                break
            try:
                resp = self._http_get_text(host, port, path, timeout=min(timeout, 3.0))
                if resp:
                    summary = self._extract_xml_info_summary(resp)
                    self.last_device_info = summary
                    return True, t_bi(
                        f"Connected to GL SPECTIS over HTTP/Wi-Fi ({host}:{port}{path})!\n\n{summary}",
                        f"Połączono z GL SPECTIS po HTTP/Wi-Fi ({host}:{port}{path})!\n\n{summary}",
                    )
            except Exception as exc:
                last_err = str(exc)

        return False, t_bi(
            f"Cannot connect to GL SPECTIS at {host}:{port}.\n"
            f"Details: {last_err}\n\n"
            "Verify that the spectrometer is powered on, connected to the same Wi-Fi network (or you are connected to its hotspot), and TCP remote access is enabled.",
            f"Nie można połączyć z GL SPECTIS pod adresem {host}:{port}.\n"
            f"Szczegóły: {last_err}\n\n"
            "Sprawdź, czy spektrometr jest włączony, podłączony do tej samej sieci Wi-Fi (lub czy komputer jest połączony z jego hotspotem) oraz czy zdalny serwer TCP jest aktywny.",
        )

    def measure(self, allow_under: bool = False) -> Tuple[np.ndarray, np.ndarray, Optional[float], str]:
        host, port, timeout = self.get_config()
        over_usb = self._usb_target is not None
        if over_usb:
            host, port = self._usb_target
        if not host:
            raise RuntimeError(
                t_bi(
                    "GL SPECTIS is not connected. Open Setup and click Connect USB, or enter the Wi-Fi IP address and click Test Wi-Fi.",
                    "GL SPECTIS nie jest połączony. Otwórz Setup i kliknij Połącz USB albo wpisz adres IP Wi-Fi i kliknij Test Wi-Fi.",
                )
            )

        # Ustawienia są już skopiowane, więc blokada obejmuje tylko kolejność poleceń do urządzenia.
        # Zmiana adresu IP w oknie nie czeka na zakończenie pomiaru.
        with self._io_lock:
            key = (host, port, bool(allow_under))
            known = self._known_variant.get(key)
            variants = [known] if known is not None else self._measure_variants(port, allow_under)
            if over_usb:
                variants = [v for v in variants if v[0] == "tcp"]
            deadline = time.monotonic() + (timeout if known is not None else timeout * 4.0)
            last_err = ""
            parse_err = ""
            tcp_failed = False

            for kind, arg in variants:
                if self._cancel_event.is_set():
                    raise RuntimeError(t_bi("Measurement cancelled.", "Pomiar przerwany."))
                left = deadline - time.monotonic()
                if left < 0.05:
                    break
                if kind == "tcp" and tcp_failed:
                    continue
                try:
                    if kind == "tcp":
                        resp = self._send_tcp_command(host, port, arg, timeout=min(timeout, left))
                    else:
                        resp = self._http_get_text(host, port, arg, timeout=min(timeout, left))
                except (ConnectionRefusedError, socket.gaierror) as exc:
                    last_err = str(exc)
                    break
                except Exception as exc:
                    last_err = str(exc)
                    tcp_failed = tcp_failed or kind == "tcp"
                    continue
                if not resp:
                    continue
                self._keep_last_reply(resp)
                try:
                    result = self.parse_spectrum_payload(resp)
                    raw_wls, raw_spd, raw_lux, _ = self._parse_raw_spectrum(resp)
                    self.last_details = {
                        **parse_gl_details(resp), "wavelengths": raw_wls, "values": raw_spd, "native_lux": raw_lux,
                    }
                    if over_usb:
                        result = (*result[:3], result[3].replace("Wi-Fi", "USB", 1))
                except Exception as exc:
                    parse_err = str(exc)
                    continue
                # Zapamiętaj wariant, który zadziałał: kolejne pomiary wysyłają tylko jedno polecenie
                self._known_variant[key] = (kind, arg)
                return result

            self._known_variant.pop(key, None)
            details = parse_err or last_err
            if self._usb_link is not None and self._usb_link.dead:
                self._usb_link.close()
                self._usb_link = self._usb_target = None
                raise RuntimeError(t_bi(
                    f"{details}\nConnect the cable and click Connect USB in Setup.",
                    f"{details}\nPodłącz kabel i kliknij Połącz USB w Setup.",
                ))
            if over_usb:
                host = self.usb_label
            raise RuntimeError(
                t_bi(
                    f"Failed to acquire measurement from GL SPECTIS ({host}:{port}): {details or 'no response'}",
                    f"Nie udało się pobrać pomiaru z GL SPECTIS ({host}:{port}): {details or 'brak odpowiedzi'}",
                )
            )

    @staticmethod
    def _keep_last_reply(resp: str):
        """Zostawia ostatnią odpowiedź miernika na dysku: widać w niej, które dane GL SPECTIS naprawdę wysyła."""
        try:
            _atomic_write(_app_base_dir() / GL_LAST_REPLY_FILE, lambda f: f.write(resp), errors="replace", newline="")
        except OSError:
            pass   # plik jest tylko pomocą w diagnozie

    @staticmethod
    def _measure_variants(port: int, allow_under: bool) -> List[Tuple[str, str]]:
        """Lista prób (protokół, polecenie) w kolejności sprawdzania, gdy nie wiadomo jeszcze, co obsługuje urządzenie."""
        if allow_under:
            tcp_cmds = (GL_MEASURE_REQUEST, "<dark/>", "<measure_dark/>", "<measure/>")
            http_paths = ("/dark", "/api/dark", "/measure")
        else:
            tcp_cmds = (GL_MEASURE_REQUEST, "<measure/>", "<get_measurement/>", '<command name="measure"/>')
            http_paths = ("/measure", "/api/measure", "/measurement", "/spectrum")
        out: List[Tuple[str, str]] = []
        if port not in (80, 8080, 8000):
            out.extend(("tcp", cmd) for cmd in tcp_cmds)
        out.extend(("http", path) for path in http_paths)
        return out

    @staticmethod
    def discover_local_subnets() -> List[str]:
        """Wykrywa aktywne podsieci /24 komputera (do skanowania Wi-Fi w poszukiwaniu GL SPECTIS)."""
        local_ips: List[str] = []

        try:
            with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
                s.connect(("8.8.8.8", 80))
                ip_main = s.getsockname()[0]
                if ip_main:
                    local_ips.append(ip_main)
        except Exception:
            pass

        try:
            for fam, _st, _pr, _cn, sockaddr in socket.getaddrinfo(socket.gethostname(), None, socket.AF_INET):
                if fam == socket.AF_INET and sockaddr:
                    local_ips.append(sockaddr[0])
        except Exception:
            pass

        try:
            if sys.platform == "win32":
                out = _run_text([_win_system32_exe("ipconfig.exe")], timeout=4).stdout
            else:
                out = _run_text(["/sbin/ifconfig" if Path("/sbin/ifconfig").exists() else "ifconfig"], timeout=4).stdout
            for m in re.findall(r"\b(?:\d{1,3}\.){3}\d{1,3}\b", out or ""):
                local_ips.append(m)
        except Exception:
            pass

        subnets: List[str] = []
        seen = set()
        for ip_str in local_ips:
            try:
                ip_obj = ipaddress.IPv4Address(ip_str)
                # Skanuj wyłącznie prywatne sieci lokalne (RFC-1918), nigdy adresy publiczne
                if (not ip_obj.is_private) or ip_obj.is_loopback or ip_obj.is_link_local or ip_obj.is_multicast or ip_obj.is_unspecified:
                    continue
                if ip_str.endswith(".0") or ip_str.endswith(".255") or ip_str.startswith("255."):
                    continue
                net = str(ipaddress.IPv4Network(f"{ip_str}/24", strict=False))
                if net not in seen:
                    seen.add(net)
                    subnets.append(net)
            except Exception:
                continue
        return subnets[:4]  # np. kabel do internetu i osobne Wi-Fi miernika

    @classmethod
    def probe_host(cls, ip: str, ports: Iterable[int], timeout: float = 0.35) -> Optional[dict]:
        """Sprawdza pojedynczy adres IP na liście portów i identyfikuje spektrometr GL SPECTIS."""
        for port in ports:
            try:
                with socket.create_connection((ip, int(port)), timeout=timeout) as sock:
                    banner = ""
                    try:
                        sock.settimeout(0.45)
                        sock.sendall(b"<get_info/>\r\n")
                        banner = cls._recv_tcp_message(sock, total_timeout=0.45)
                    except Exception:
                        banner = ""
                    hostname = ""
                    try:
                        hostname = socket.gethostbyaddr(ip)[0]
                    except Exception:
                        hostname = ""

                    low_all = f"{banner} {hostname}".lower()
                    is_gl = any(k in low_all for k in ("spectis", "gl optic", "gloptic", "gl-optic", "flicker", "spectrosoft"))
                    label = "GL SPECTIS 1.0 Touch" if is_gl else (hostname or f"TCP:{port}")
                    if banner and "<" in banner:
                        m_mod = re.search(r"<(?:model|device|name)[^>]*>([^<]{2,60})<", banner, re.IGNORECASE)
                        if m_mod:
                            label = m_mod.group(1).strip()
                    return {
                        "ip": ip,
                        "port": int(port),
                        "label": label,
                        "is_gl": is_gl,
                        "banner": banner[:160],
                    }
            except Exception:
                continue
        return None


class GLSpectisWiFiScannerWorker(QThread):
    """Wątek tła skanujący lokalną sieć Wi-Fi w poszukiwaniu spektrometru GL SPECTIS 1.0 Touch + Flicker."""

    progress = Signal(int, str)
    device_found = Signal(dict)
    scan_finished = Signal(list)
    scan_error = Signal(str)

    def __init__(self, primary_port: int = GL_SPECTIS_DEFAULT_PORT, extra_ips: Optional[List[str]] = None):
        super().__init__()
        self.primary_port = int(primary_port or GL_SPECTIS_DEFAULT_PORT)
        self.extra_ips = list(extra_ips or [])
        self._stop_event = threading.Event()

    def request_stop(self):
        self._stop_event.set()

    def run(self):
        try:
            ports_order: List[int] = [self.primary_port]
            for p in GL_SPECTIS_SCAN_PORTS:
                if p not in ports_order:
                    ports_order.append(p)

            subnets = GLSpectisWiFiClient.discover_local_subnets()
            candidate_ips: List[str] = []
            seen_ip = set()

            def _add_ip(ip_s: str):
                try:
                    valid_ip = _validate_local_host(ip_s, private_ip_only=True)
                except ValueError:
                    return
                if valid_ip not in seen_ip:
                    seen_ip.add(valid_ip)
                    candidate_ips.append(valid_ip)

            for ex in self.extra_ips:
                _add_ip(ex)
            _add_ip("192.168.43.1")
            _add_ip("192.168.1.100")

            for net_str in subnets:
                net = ipaddress.IPv4Network(net_str, strict=False)
                for h in net.hosts():
                    _add_ip(str(h))

            if not candidate_ips:
                self.scan_finished.emit([])
                return

            total = len(candidate_ips)
            self.progress.emit(
                0,
                t_bi(
                    f"Scanning {total} hosts ({', '.join(subnets) or 'local Wi-Fi'}) on ports {', '.join(str(p) for p in ports_order)}…",
                    f"Skanowanie {total} adresów ({', '.join(subnets) or 'lokalne Wi-Fi'}) na portach {', '.join(str(p) for p in ports_order)}…",
                ),
            )

            found: List[dict] = []
            done = 0

            def _scan_one(ip_addr: str) -> Optional[dict]:
                if self._stop_event.is_set():
                    return None
                return GLSpectisWiFiClient.probe_host(ip_addr, ports_order, timeout=0.30)

            with concurrent.futures.ThreadPoolExecutor(max_workers=64) as pool:
                fut_map = {pool.submit(_scan_one, ip_s): ip_s for ip_s in candidate_ips}
                for fut in concurrent.futures.as_completed(fut_map):
                    if self._stop_event.is_set():
                        break
                    done += 1
                    try:
                        res = fut.result()
                    except Exception:
                        res = None
                    if res is not None:
                        found.append(res)
                        self.device_found.emit(res)
                    if done % 12 == 0 or done == total:
                        pct = min(100, int(done * 100 / max(1, total)))
                        self.progress.emit(pct, t_bi(f"Scanned {done}/{total} hosts…", f"Przeskanowano {done}/{total} adresów…"))

            found.sort(key=lambda d: (0 if d.get("is_gl") else 1, d.get("port") != self.primary_port, d.get("ip", "")))
            self.progress.emit(100, t_bi(f"Scan finished — found {len(found)} device(s).", f"Zakończono skanowanie — znaleziono {len(found)} urządzeń."))
            self.scan_finished.emit(found)
        except Exception as exc:
            self.scan_error.emit(str(exc))


class SekonicHardwareAdapter:
    MODE_SPECS = [
        ("usb", "Sekonic C-800 (USB)", "Sekonic C-800 (USB)"),
        ("gl_spectis_wifi", "GL SPECTIS 1.0 Touch + Flicker", "GL SPECTIS 1.0 Touch + Flicker"),
        ("sim_5600", "Simulator: Bi-Color Studio LED 5600K (High CRI)", "Symulator: LED Studyjny Bi-Color 5600K (High CRI)"),
        ("sim_3200", "Simulator: Tungsten / Halogen 3200K", "Symulator: Żarówka / Halogen 3200K (Tungsten)"),
        ("sim_d65", "Simulator: Daylight D65 (6500K)", "Symulator: Światło dzienne D65 (6500K)"),
        ("sim_rgbw", "Simulator: Stage RGBW LED (4400K, spectral peaks)", "Symulator: LED RGBW Sceniczny (4400K, piki widmowe)"),
        ("sim_horti", "Simulator: Horticulture Full-Spectrum LED (PAR/PPFD)", "Symulator: LED Ogrodniczy Full-Spectrum (PAR/PPFD)"),
    ]
    MODES = [en for _, en, _ in MODE_SPECS]

    @classmethod
    def mode_labels(cls) -> List[Tuple[str, str]]:
        return [(key, t_bi(en, pl)) for key, en, pl in cls.MODE_SPECS]

    def __init__(self):
        self._sim_step = 0
        self._rng = np.random.default_rng(42)
        self._lock = threading.Lock()
        self._sk = None
        self._backend = None
        self._dll_path: Optional[str] = None
        self._skreader_patched = False
        self._last_spd_lux_scale: Optional[float] = None
        self.gl_wifi = GLSpectisWiFiClient()

    @staticmethod
    def _windows_arch_candidates() -> List[str]:
        machine = platform.machine().lower()
        bits = platform.architecture()[0]
        if "arm64" in machine or "aarch64" in machine:
            return ["arm64", "x86_64", "x86"]
        if bits == "64bit" or "64" in machine or "amd64" in machine:
            return ["x86_64", "x86", "arm64"]
        return ["x86", "x86_64", "arm64"]

    def _find_libusb_dlls(self) -> List[Path]:
        """Wyszukuje bibliotekę libusb-1.0 (libusb-1.0.dylib na macOS, libusb-1.0.dll na Windows, libusb-1.0.so na Linux)."""
        candidates: List[Path] = []
        arch_order = self._windows_arch_candidates()
        seen = set()

        def _add(p: Path):
            try:
                if p.exists() and (not p.is_symlink()) and p.is_file():
                    key = str(p.resolve())
                    if key not in seen:
                        seen.add(key)
                        candidates.append(p.resolve())
            except Exception:
                pass

        if sys.platform == "darwin":
            exe_dir = Path(sys.executable).resolve().parent if getattr(sys, "frozen", False) else Path(__file__).resolve().parent
            mac_roots: List[Path] = [
                _bundle_resource_dir(),
                exe_dir,
                exe_dir.parent / "Frameworks",
                exe_dir.parent / "Resources",
                Path("/opt/homebrew/opt/libusb/lib"),
                Path("/opt/homebrew/lib"),
                Path("/usr/local/opt/libusb/lib"),
                Path("/usr/local/lib"),
                Path("/opt/local/lib"),
                _app_base_dir(),
                Path(__file__).resolve().parent,
            ]
            try:
                import libusb  # type: ignore
                libusb_pkg = Path(libusb.__file__).resolve().parent / "_platform"
                mac_roots.extend([libusb_pkg / "osx", libusb_pkg / "macos", libusb_pkg / "darwin"])
            except Exception:
                pass

            for root in mac_roots:
                if not root.exists():
                    continue
                for fname in ("libusb-1.0.dylib", "libusb-1.0.0.dylib"):
                    _add(root / fname)
                    for arch in arch_order:
                        _add(root / arch / fname)
            return candidates

        roots: List[Path] = [
            _bundle_resource_dir(),
            _bundle_resource_dir() / "libusb" / "_platform" / "windows",
        ]
        try:
            import libusb  # type: ignore
            roots.append(Path(libusb.__file__).resolve().parent / "_platform" / "windows")
        except Exception:
            pass
        roots.append(Path(sys.prefix) / "Lib" / "site-packages" / "libusb" / "_platform" / "windows")
        if getattr(sys, "frozen", False):
            exe_dir = Path(sys.executable).resolve().parent
            roots.append(exe_dir / "_internal")
            roots.append(exe_dir)
        else:
            roots.append(Path(__file__).resolve().parent)

        lib_names = ("libusb-1.0.dll",) if sys.platform.startswith("win") else ("libusb-1.0.so", "libusb-1.0.so.0")
        for root in roots:
            if not root.exists():
                continue
            for lname in lib_names:
                for arch in arch_order:
                    _add(root / arch / lname)
                _add(root / lname)
        return candidates

    def _ensure_libusb_backend(self):
        import usb.backend.libusb1 as lb1  # type: ignore

        if self._backend is not None:
            return self._backend, self._dll_path

        # 1. Windows i macOS: najpierw biblioteka dołączona do programu (nie ufaj wersji znalezionej w PATH)
        if sys.platform in ("darwin", "win32"):
            for lib_path in self._find_libusb_dlls():
                try:
                    lib_str = str(lib_path)
                    b = lb1.get_backend(find_library=lambda _name, d=lib_str: d)
                    if b is not None and getattr(b, "lib", None) is not None:
                        self._backend = b
                        self._dll_path = lib_str
                        return self._backend, self._dll_path
                except Exception:
                    continue

        # 2. Spróbuj domyślnego backendu systemowego (Linux / PATH)
        try:
            default_b = lb1.get_backend()
            if default_b is not None and getattr(default_b, "lib", None) is not None:
                self._backend = default_b
                self._dll_path = "system default libusb-1.0"
                return self._backend, self._dll_path
        except Exception:
            pass

        # 3. Jawne załadowanie libusb-1.0 z wykrytych kandydatów (Windows .dll / fallback)
        for dll in self._find_libusb_dlls():
            try:
                dll_str = str(dll)
                b = lb1.get_backend(find_library=lambda _name, d=dll_str: d)
                if b is not None and getattr(b, "lib", None) is not None:
                    self._backend = b
                    self._dll_path = dll_str
                    return self._backend, self._dll_path
            except Exception:
                continue

        return None, None

    def _ensure_skreader_patched(self):
        """
        Łączy `skreader.usbadapter` z jawnym backendem `libusb-1.0` (Windows .dll / macOS .dylib)
        oraz dodaje bezpieczną obsługę `set_configuration()`.
        """
        import usb.core as usb_core  # type: ignore
        import usb.util as usb_util  # type: ignore
        import skreader.usbadapter as usbadapter  # type: ignore

        backend, dll_path = self._ensure_libusb_backend()
        if backend is None:
            if sys.platform == "darwin":
                raise RuntimeError(
                    "Nie udało się załadować biblioteki libusb-1.0.dylib.\n"
                    "Zainstaluj ją przez Homebrew: brew install libusb"
                )
            raise RuntimeError(
                "Nie udało się załadować biblioteki libusb-1.0.dll.\n"
                "Zainstaluj pakiet w aktywnym .venv: pip install libusb pyusb"
            )

        if not self._skreader_patched:
            def _patched_get_usb_device(vendor_id: int, product_id: int):
                return usb_core.find(
                    idVendor=vendor_id,
                    idProduct=product_id,
                    backend=backend,
                )

            def _patched_get_usb_out_endpoint(device):
                try:
                    cfg = device.get_active_configuration()
                except usb_core.USBError:
                    cfg = None
                if cfg is None:
                    device.set_configuration()
                    cfg = device.get_active_configuration()
                intf = cfg[(0, 0)]
                return usb_util.find_descriptor(
                    intf,
                    custom_match=lambda e: usb_util.endpoint_direction(e.bEndpointAddress)
                    == usb_util.ENDPOINT_OUT,
                )

            usbadapter.get_usb_device = _patched_get_usb_device
            usbadapter.get_usb_out_endpoint = _patched_get_usb_out_endpoint
            # Wydłużenie timeoutu odczytu USB dla długiego czasu integracji C-800 przy niskim natężeniu (do ~15 s)
            # (domyślna wartość jest zapisana w sygnaturze usb_read, więc zmiana samej stałej nie działa)
            usb_read_fn = getattr(usbadapter, "usb_read", None)
            read_defaults = getattr(usb_read_fn, "__defaults__", None)
            if read_defaults and len(read_defaults) == 2 and isinstance(read_defaults[1], int):
                usb_read_fn.__defaults__ = (read_defaults[0], max(20000, read_defaults[1]))

            # skreader 1.0.0 uznaje wszystko poniżej 100 lx za "Under" i zeruje widmo, a C-800 mierzy od 1 lx
            import skreader.measurement as sk_meas  # type: ignore
            orig_lux_to_str = getattr(sk_meas, "LuxFloatToStr", None)
            if callable(orig_lux_to_str):
                sk_meas.LuxFloatToStr = lambda val, low, high: orig_lux_to_str(val, 1.0 if low == 100 else low, high)
            self._skreader_patched = True

        return backend, dll_path

    def _reset_connection_unlocked(self):
        if self._sk is not None:
            try:
                self._sk.close()
            except Exception:
                pass
            self._sk = None

    def _get_or_connect_unlocked(self):
        import skreader  # type: ignore

        self._ensure_skreader_patched()
        if self._sk is None:
            self._sk = skreader.Sekonic()
            self._sk.connect()
        return self._sk

    def close(self):
        with self._lock:
            self._reset_connection_unlocked()
        self.gl_wifi.disconnect_usb()

    def gl_usb_devices(self) -> List[dict]:
        """Mierniki GL i inne urządzenia Android podłączone kablem USB."""
        backend, _dll = self._ensure_libusb_backend()
        if backend is None:
            raise RuntimeError(t_bi("The libusb-1.0 library is missing.", "Brak biblioteki libusb-1.0."))
        return list_adb_devices(backend)

    @staticmethod
    def _translate_sekonic_error(err: Exception) -> str:
        msg = str(err).strip()
        low = msg.lower()
        if "ring is not set to low" in low:
            return (
                "Pierścień głowicy Sekonic C-800 nie jest ustawiony w pozycji LOW.\n"
                "Przekręć pierścień wokół dyfuzora do pozycji pomiarowej (LOW) i spróbuj ponownie."
            )
        if "measuring button is pressed" in low:
            return "Przycisk pomiarowy na obudowie miernika jest wciśnięty. Zwolnij go i spróbuj ponownie."
        if "not found" in low:
            return (
                "Nie wykryto miernika Sekonic C-800 (VID=0x0A41, PID=0x7003) na USB.\n"
                "Upewnij się, że miernik jest włączony, nieuśpiony i ma sterownik WinUSB."
            )
        return f"Błąd komunikacji z Sekonic C-800: {msg}"

    def test_usb_device(self) -> Tuple[bool, str]:
        try:
            import skreader  # noqa: F401
        except ImportError:
            return False, "Brak zainstalowanej biblioteki 'skreader' (uruchom: pip install skreader pyusb libusb)."

        with self._lock:
            try:
                _, dll_path = self._ensure_skreader_patched()
                sk = self._get_or_connect_unlocked()
                try:
                    info = sk.info()
                except Exception:
                    # Próba ponownego połączenia (np. po odpięciu i podpięciu kabla)
                    self._reset_connection_unlocked()
                    sk = self._get_or_connect_unlocked()
                    info = sk.info()

                try:
                    dev_desc = str(sk)
                except Exception:
                    dev_desc = f"{sk.model_name} FW v{sk.fw_version}"

                ring_name = info.ring.name
                ring_tip = ""
                if ring_name != "LOW":
                    ring_tip = (
                        "\n\nUwaga: pierścień miernika jest w pozycji "
                        f"'{ring_name}'. Przed wyzwoleniem pomiaru zdalnego ustaw go w pozycji LOW."
                    )

                report = (
                    f"Połączono pomyślnie!\n\n"
                    f"Urządzenie: {dev_desc}\n"
                    f"Model: {sk.model_name}\n"
                    f"Firmware: v{sk.fw_version}\n"
                    f"Status: {info.status.name}\n"
                    f"Tryb zdalny: {info.remote.name}\n"
                    f"Pierścień: {ring_name}\n"
                    f"Przycisk: {info.button.name}\n"
                    f"Backend DLL: {dll_path}"
                    f"{ring_tip}"
                )
                return True, report
            except Exception as exc:
                self._reset_connection_unlocked()
                return False, self._translate_sekonic_error(exc)

    def _acquire_real_c800(
        self, allow_under: bool = False
    ) -> Tuple[np.ndarray, np.ndarray, Optional[float], str]:
        with self._lock:
            for attempt in (1, 2):
                try:
                    sk = self._get_or_connect_unlocked()
                    meas = sk.measure(use_fake_data=False)
                    break
                except Exception as exc:
                    self._reset_connection_unlocked()
                    # Jedna próba ponownego połączenia, ale tylko dla błędów transmisji
                    err_low = str(exc).lower()
                    needs_user = any(k in err_low for k in ("ring is not set", "button is pressed", "not found", "libusb"))
                    if attempt == 2 or needs_user:
                        raise RuntimeError(self._translate_sekonic_error(exc)) from exc

        def _clean_spectral_vec(raw_seq) -> np.ndarray:
            vals = []
            for v in (raw_seq or []):
                fv = _safe_float(v)
                vals.append(fv if (fv is not None and math.isfinite(fv) and fv > 0.0) else 0.0)
            return np.asarray(vals, dtype=float)

        lim_flag = int(getattr(meas, "LimFlag", 0) or 0)
        if lim_flag == 2:
            raise RuntimeError(
                "Prześwietlenie sensora (Over) — przekroczony górny zakres pomiarowy.\n"
                "Odsuń miernik dalej od źródła światła lub zmniejsz jego moc."
            )

        raw_1nm = _clean_spectral_vec(getattr(meas, "SpectralData_1nm", []))
        raw_5nm = _clean_spectral_vec(getattr(meas, "SpectralData_5nm", []))

        has_1nm_sig = len(raw_1nm) in (400, 401) and float(np.max(raw_1nm)) > 0.0
        has_5nm_sig = len(raw_5nm) == 81 and float(np.max(raw_5nm)) > 0.0

        if len(raw_1nm) == 401 and (has_1nm_sig or not has_5nm_sig):
            wls = WAVELENGTHS.copy()
            spd = raw_1nm
        elif len(raw_1nm) == 400 and (has_1nm_sig or not has_5nm_sig):
            wls = np.arange(380, 780, 1, dtype=float)
            spd = raw_1nm
        elif len(raw_5nm) == 81:
            wls = np.arange(380, 781, 5, dtype=float)
            spd = raw_5nm
        elif allow_under or lim_flag in (1, 3):
            wls = WAVELENGTHS.copy()
            spd = np.zeros(len(WAVELENGTHS), dtype=float)
        else:
            raise RuntimeError(
                f"Nieoczekiwana długość wektora widmowego z Sekonic C-800 (1nm={len(raw_1nm)}, 5nm={len(raw_5nm)})."
            )

        illum_obj = getattr(meas, "Illuminance", None)
        native_lux = _safe_float(getattr(illum_obj, "Lux", None))
        if native_lux is None or native_lux <= 0:
            native_fc = _safe_float(getattr(illum_obj, "Fc", None))
            if native_fc is not None and native_fc > 0:
                native_lux = native_fc / 0.09290304

        # Pole Lux jest zaokrąglone do 3 cyfr. Składowa Y zawiera tę samą wartość z pełną dokładnością.
        lux_exact = _safe_float(getattr(getattr(meas, "Tristimulus", None), "Y", None))
        if native_lux and lux_exact and abs(lux_exact - native_lux) <= 0.02 * native_lux + 0.1:
            native_lux = lux_exact

        has_spd = bool(len(spd) > 0 and float(np.max(spd)) > 0.0)
        if has_spd and native_lux is not None and native_lux > 0:
            raw_sum = float(np.sum(spd))
            if raw_sum > 0:
                self._last_spd_lux_scale = native_lux / raw_sum
        elif has_spd and (native_lux is None or native_lux <= 0) and self._last_spd_lux_scale:
            native_lux = float(np.sum(spd)) * self._last_spd_lux_scale

        status_note = ""
        if lim_flag == 1:
            if allow_under:
                if native_lux is None or native_lux <= 0:
                    return WAVELENGTHS.copy(), np.zeros(len(WAVELENGTHS), dtype=float), None, "Under (tło ciemne)"
                return wls, spd, native_lux, "Under (tło ciemne)"
            status_note = (
                "Niskie natężenie (Under < 1 lx) — analiza z surowego sygnału sensora (ograniczona dokładność)"
                if has_spd
                else "Bardzo niskie natężenie (Under) — brak użytecznego sygnału widmowego"
            )
        elif lim_flag == 3:
            status_note = "Uwaga: niskie natężenie (< 5 lx) — ograniczona dokładność barwy"
        elif native_lux is not None and 0.0 < native_lux < 5.0:
            status_note = f"Niskie natężenie ({_fmt_lux(native_lux)} lx < 5 lx) — ograniczona dokładność barwy"

        return wls, spd, native_lux, status_note

    def _acquire_simulated(self, mode: str, dark: bool = False) -> Tuple[np.ndarray, np.ndarray, Optional[float], str]:
        if dark:
            # Zasłonięty sensor: sam szum tła, bez światła symulowanej lampy
            noise = self._rng.normal(0.0, 0.00002, size=len(WAVELENGTHS))
            return WAVELENGTHS.copy(), np.maximum(noise, 0.0), None, ""
        self._sim_step += 1
        drift = math.sin(self._sim_step * 0.25)
        wl = WAVELENGTHS.copy()

        def gauss(mu: float, sigma: float, amp: float) -> np.ndarray:
            return amp * np.exp(-0.5 * ((wl - mu) / sigma) ** 2)

        mode_l = str(mode or "").lower()
        if "3200" in mode_l or mode_l == "sim_3200":
            cct = 3200.0 + drift * 12.0
            sd = colour.sd_blackbody(cct, SHAPE_1NM)
            spd = np.asarray(sd.values, dtype=float)
            spd = spd / np.max(spd) * 0.022
        elif "d65" in mode_l or mode_l == "sim_d65":
            sd = colour.SDS_ILLUMINANTS["D65"].copy().align(SHAPE_1NM)
            spd = np.asarray(sd.values, dtype=float)
            spd = spd / np.max(spd) * 0.026
        elif "rgbw" in mode_l or mode_l == "sim_rgbw":
            spd = (
                gauss(452.0, 9.5, 0.0236)
                + gauss(524.0, 14.0, 0.0161 * (1.0 + 0.02 * drift))
                + gauss(628.0, 9.0, 0.0300)
                + gauss(575.0, 38.0, 0.0110)
            )
        elif "ogrodniczy" in mode_l or "horticult" in mode_l or mode_l == "sim_horti":
            spd = (
                gauss(450.0, 11.0, 0.032)
                + gauss(545.0, 42.0, 0.011)
                + gauss(660.0, 10.0, 0.048 * (1.0 + 0.015 * drift))
                + gauss(730.0, 12.0, 0.014)
            )
        else:
            spd = (
                gauss(450.0, 10.0, 0.0363)
                + gauss(485.0, 16.0, 0.0152)
                + gauss(540.0, 34.0, 0.0220 * (1.0 + 0.012 * drift))
                + gauss(615.0, 36.0, 0.0157)
                + gauss(655.0, 22.0, 0.0131)
            )

        noise = self._rng.normal(0.0, 0.00008, size=len(wl))
        spd = np.maximum(spd + noise, 0.0)
        return wl, spd, None, ""

    @staticmethod
    def is_gl_mode(mode: str) -> bool:
        return mode == "gl_spectis_wifi" or "gl spectis" in str(mode or "").lower()

    def measure(
        self, mode: str, allow_under: bool = False
    ) -> Tuple[np.ndarray, np.ndarray, Optional[float], str]:
        if mode == "usb" or str(mode).startswith("Sekonic C-800"):
            return self._acquire_real_c800(allow_under=allow_under)
        if self.is_gl_mode(mode):
            return self.gl_wifi.measure(allow_under=allow_under)
        return self._acquire_simulated(mode, dark=allow_under)


class BackgroundTask(QThread):
    """Wykonuje jedną funkcję poza wątkiem okna i oddaje wynik sygnałem (testy połączeń, Dark, stan sterownika)."""

    done = Signal(object)
    failed = Signal(str)

    def __init__(self, fn, parent: Optional[QWidget] = None):
        super().__init__(parent)
        self._fn = fn

    def run(self):
        try:
            result = self._fn()
        except Exception as exc:
            self.failed.emit(str(exc) or type(exc).__name__)
            return
        self.done.emit(result)


class _ImportCancelled(Exception):
    """Użytkownik przerwał wczytywanie pliku."""


class MeasurementWorker(QThread):
    measurement_ready = Signal(object)
    error_occurred = Signal(str, int)

    def __init__(
        self,
        adapter: SekonicHardwareAdapter,
        engine: ColorimetryEngine,
        mode: str,
        index: int,
        elapsed_s: float,
        dark_spd: Optional[np.ndarray] = None,
        baseline_sd: Optional[colour.SpectralDistribution] = None,
        name: str = "",
        color: str = "",
        save_sample: bool = True,
        series_token: int = 0,
    ):
        super().__init__()
        self.save_sample = save_sample
        self.series_token = series_token   # 0 = pojedynczy pomiar
        self.started_mono = time.monotonic()
        self.adapter = adapter
        self.engine = engine
        self.mode = mode
        self.index = index
        self.elapsed_s = elapsed_s
        self.dark_spd = dark_spd
        self.baseline_sd = baseline_sd
        self.name = name
        self.color = color

    def run(self):
        try:
            wls, spd, native_lux, status_note = self.adapter.measure(self.mode)
            result = self.engine.analyze(
                wavelengths=wls,
                spd_raw=spd,
                index=self.index,
                elapsed_s=self.elapsed_s,
                source_label=self.mode,
                dark_spd=self.dark_spd,
                baseline_sd=self.baseline_sd,
                reference_lux=native_lux,
                status_note=status_note,
                name=self.name,
                color=self.color,
            )
            if self.adapter.is_gl_mode(self.mode):
                details = self.adapter.gl_wifi.last_details
                result.gl_data = build_gl_data(
                    details, details["wavelengths"], details["values"], details["native_lux"], self.dark_spd
                )
            # Wynik niesie decyzje z chwili uruchomienia, bo seria mogła się w międzyczasie zatrzymać
            result._save_sample = self.save_sample
            result._series_token = self.series_token
            result._started_mono = self.started_mono
            self.measurement_ready.emit(result)
        except Exception as exc:
            self.error_occurred.emit(str(exc) or type(exc).__name__, self.series_token)


def cci_shift_qcolor(cci_val: float, max_cci: float = 4.0) -> QColor:
    """Zwraca kolor: na środku (0) biały (#FFFFFF), w lewo (M) intensywna magenta, w prawo (G) intensywna zieleń."""
    if not math.isfinite(float(cci_val)):
        return QColor("#FFFFFF")
    t = max(-1.0, min(1.0, float(cci_val) / max(1.0, float(max_cci))))
    if abs(t) < 0.02:
        return QColor("#FFFFFF")
    if t < 0.0:
        mag = abs(t)
        # Biały (255, 255, 255) -> intensywna magenta (236, 0, 180)
        r = int(round(255 + (236 - 255) * mag))
        g = int(round(255 + (0 - 255) * mag))
        b = int(round(255 + (180 - 255) * mag))
        return QColor(r, g, b)
    # Biały (255, 255, 255) -> intensywna zieleń (0, 220, 75)
    r = int(round(255 + (0 - 255) * t))
    g = int(round(255 + (220 - 255) * t))
    b = int(round(255 + (75 - 255) * t))
    return QColor(r, g, b)


class CciLinearBar(QWidget):
    """Wykres liniowy CCI: środek = 0 (biały), lewo = M (magenta), prawo = G (zieleń), strzałka w kierunku barwy."""

    def __init__(self, max_cci: float = 4.0):
        super().__init__()
        self.max_cci = max(1.0, float(max_cci))
        self.cci_val = 0.0
        self.setMinimumHeight(11)
        self.setMaximumHeight(13)

    def set_cci(self, cci_val: float):
        self.cci_val = float(cci_val) if math.isfinite(float(cci_val)) else 0.0
        self.update()

    def paintEvent(self, _event):
        from PySide6.QtCore import QPointF
        from PySide6.QtGui import QLinearGradient, QPen, QPolygonF

        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)

        w = float(self.width())
        h = float(self.height())
        if w < 14 or h < 6:
            p.end()
            return

        mid_x = w * 0.5
        mid_y = h * 0.5
        half_span = max(6.0, (w * 0.5) - 7.0)

        # Oś z gradientem: lewo (M) intensywna magenta -> środek biały -> prawo (G) intensywna zieleń
        axis_grad = QLinearGradient(mid_x - half_span, mid_y, mid_x + half_span, mid_y)
        axis_grad.setColorAt(0.0, QColor("#EC00B4"))
        axis_grad.setColorAt(0.5, QColor("#FFFFFF"))
        axis_grad.setColorAt(1.0, QColor("#00DC4B"))
        p.setPen(QPen(axis_grad, 2.0))
        p.drawLine(int(round(mid_x - half_span)), int(round(mid_y)), int(round(mid_x + half_span)), int(round(mid_y)))

        # Punkt zerowy pośrodku
        p.setPen(QPen(QColor("#FFFFFF"), 1.4))
        p.drawLine(int(round(mid_x)), int(round(mid_y - 3.5)), int(round(mid_x)), int(round(mid_y + 3.5)))

        norm = max(-1.0, min(1.0, self.cci_val / self.max_cci))
        target_x = mid_x + norm * half_span
        shift_col = cci_shift_qcolor(self.cci_val, self.max_cci)

        if abs(target_x - mid_x) >= 1.0:
            line_grad = QLinearGradient(mid_x, mid_y, target_x, mid_y)
            line_grad.setColorAt(0.0, QColor("#FFFFFF"))
            line_grad.setColorAt(1.0, shift_col)
            p.setPen(QPen(line_grad, 2.6, Qt.SolidLine, Qt.RoundCap))
            p.drawLine(int(round(mid_x)), int(round(mid_y)), int(round(target_x)), int(round(mid_y)))

            # Grot strzałki skierowany w stronę aktualnego odchylenia (w lewo lub w prawo)
            dir_sign = 1.0 if target_x > mid_x else -1.0
            head_len = min(5.5, abs(target_x - mid_x))
            base_x = target_x - dir_sign * head_len
            poly = QPolygonF([
                QPointF(target_x, mid_y),
                QPointF(base_x, mid_y - 3.2),
                QPointF(base_x, mid_y + 3.2),
            ])
            p.setBrush(shift_col)
            p.setPen(QPen(shift_col, 1.0))
            p.drawPolygon(poly)
        else:
            p.setBrush(QColor("#FFFFFF"))
            p.setPen(QPen(QColor("#131314"), 1.0))
            p.drawEllipse(QPointF(mid_x, mid_y), 2.6, 2.6)

        p.end()


class MetricCard(QFrame):
    def __init__(self, title: str, unit: str = "", accent_color: str = GEMINI_BORDER_LIGHT, show_cci_bar: bool = False):
        super().__init__()
        self.setObjectName("MetricCard")
        self.setStyleSheet(
            f"""
            QFrame#MetricCard {{
                background-color: {GEMINI_SURFACE};
                border: 1px solid {GEMINI_BORDER};
                border-top: 2px solid {accent_color};
                border-radius: 7px;
                padding: 1px;
            }}
            """
        )
        layout = QVBoxLayout(self)
        layout.setContentsMargins(6, 2, 6, 2)
        layout.setSpacing(0)

        self.lbl_title = QLabel(title)
        self.lbl_title.setStyleSheet(f"color: {GEMINI_TEXT_DIM}; font-size: 9.5px; font-weight: 600; background: transparent; border: none;")

        val_row = QHBoxLayout()
        val_row.setContentsMargins(0, 0, 0, 0)
        val_row.setSpacing(3)
        self.lbl_value = QLabel("—")
        self.lbl_value.setStyleSheet(f"color: {GEMINI_TEXT}; font-size: 14px; font-weight: 700; background: transparent; border: none;")
        self.lbl_unit = QLabel(unit)
        self.lbl_unit.setStyleSheet(f"color: {GEMINI_TEXT_DIM}; font-size: 9.5px; padding-top: 2px; background: transparent; border: none;")
        val_row.addWidget(self.lbl_value)
        val_row.addWidget(self.lbl_unit)
        val_row.addStretch()

        self.lbl_sub = QLabel("")
        self.lbl_sub.setWordWrap(True)
        self.lbl_sub.setStyleSheet(f"color: {GEMINI_TEXT_DIM}; font-size: 9.2px; background: transparent; border: none;")
        self.setSizePolicy(QSizePolicy.Expanding, QSizePolicy.Minimum)
        self.setMinimumWidth(0)

        layout.addWidget(self.lbl_title)
        layout.addLayout(val_row)
        self.cci_bar: Optional[CciLinearBar] = None
        if show_cci_bar:
            self.cci_bar = CciLinearBar(max_cci=4.0)
            layout.addWidget(self.cci_bar)
        layout.addWidget(self.lbl_sub)
        self._last_color = GEMINI_TEXT

    def set_data(self, value_str: str, sub_str: str = "", color: str = GEMINI_TEXT, cci_val: Optional[float] = None):
        self.lbl_value.setText(value_str)
        if color != self._last_color:
            self._last_color = color
            self.lbl_value.setStyleSheet(f"color: {color}; font-size: 14px; font-weight: 700; background: transparent; border: none;")
        if self.cci_bar is not None and cci_val is not None:
            self.cci_bar.set_cci(cci_val)
        self.lbl_sub.setText(sub_str)



# ==============================================================================
# IKONY WEKTOROWE INSPEKTORA (STYL CAPTURE), SZABLONY NAZW PLIKÓW I OKNA POMOCNICZE
# ==============================================================================
_INSPECTOR_ICON_CACHE: Dict[Tuple[str, int, str], QIcon] = {}


def _make_inspector_icon(kind: str, size: int = 22, color: str = "#C4C7C5") -> QIcon:
    """Rysuje minimalistyczną wektorową ikonę kategorii panelu inspektora (styl Capture)."""
    key = (kind, size, color)
    cached = _INSPECTOR_ICON_CACHE.get(key)
    if cached is not None:
        return cached
    pm = QPixmap(size, size)
    pm.fill(Qt.transparent)
    p = QPainter(pm)
    p.setRenderHint(QPainter.Antialiasing)
    pen = QPen(QColor(color), 1.6, Qt.SolidLine, Qt.RoundCap, Qt.RoundJoin)
    p.setPen(pen)
    p.setBrush(Qt.NoBrush)

    s = float(size)
    if kind == "project":
        # Kartka dokumentu + ołówek
        p.drawRoundedRect(QRectF(s * 0.16, s * 0.14, s * 0.56, s * 0.72), 2.0, 2.0)
        p.drawLine(int(s * 0.26), int(s * 0.34), int(s * 0.56), int(s * 0.34))
        p.drawLine(int(s * 0.26), int(s * 0.50), int(s * 0.52), int(s * 0.50))
        p.drawLine(int(s * 0.26), int(s * 0.66), int(s * 0.44), int(s * 0.66))
        p.drawLine(int(s * 0.56), int(s * 0.76), int(s * 0.84), int(s * 0.42))
        p.drawLine(int(s * 0.52), int(s * 0.80), int(s * 0.60), int(s * 0.78))
    elif kind == "kpi":
        # Siatka 2x2 kafelków pomiarowych
        p.drawRoundedRect(QRectF(s * 0.14, s * 0.14, s * 0.31, s * 0.31), 2.0, 2.0)
        p.drawRoundedRect(QRectF(s * 0.55, s * 0.14, s * 0.31, s * 0.31), 2.0, 2.0)
        p.drawRoundedRect(QRectF(s * 0.14, s * 0.55, s * 0.31, s * 0.31), 2.0, 2.0)
        p.drawRoundedRect(QRectF(s * 0.55, s * 0.55, s * 0.31, s * 0.31), 2.0, 2.0)
    elif kind == "export":
        # Teczka / eksport ze strzałką w górę
        p.drawRoundedRect(QRectF(s * 0.14, s * 0.44, s * 0.72, s * 0.40), 2.5, 2.5)
        p.drawLine(int(s * 0.50), int(s * 0.64), int(s * 0.50), int(s * 0.16))
        p.drawLine(int(s * 0.34), int(s * 0.32), int(s * 0.50), int(s * 0.16))
        p.drawLine(int(s * 0.66), int(s * 0.32), int(s * 0.50), int(s * 0.16))
    elif kind == "setup":
        # Ikona koła zębatego (Setup)
        cx, cy = s * 0.50, s * 0.50
        p.drawEllipse(QRectF(cx - s * 0.14, cy - s * 0.14, s * 0.28, s * 0.28))
        p.drawEllipse(QRectF(cx - s * 0.28, cy - s * 0.28, s * 0.56, s * 0.56))
        for deg in range(0, 360, 45):
            rad = math.radians(deg)
            x1 = cx + math.cos(rad) * s * 0.28
            y1 = cy + math.sin(rad) * s * 0.28
            x2 = cx + math.cos(rad) * s * 0.40
            y2 = cy + math.sin(rad) * s * 0.40
            p.drawLine(int(round(x1)), int(round(y1)), int(round(x2)), int(round(y2)))
    else:
        # Raport (podkładka z wykresem słupkowym)
        p.drawRoundedRect(QRectF(s * 0.18, s * 0.16, s * 0.64, s * 0.72), 2.2, 2.2)
        p.drawRoundedRect(QRectF(s * 0.36, s * 0.10, s * 0.28, s * 0.12), 1.5, 1.5)
        p.drawLine(int(s * 0.32), int(s * 0.72), int(s * 0.32), int(s * 0.54))
        p.drawLine(int(s * 0.50), int(s * 0.72), int(s * 0.50), int(s * 0.38))
        p.drawLine(int(s * 0.68), int(s * 0.72), int(s * 0.68), int(s * 0.48))

    p.end()
    icon = QIcon(pm)
    _INSPECTOR_ICON_CACHE[key] = icon
    return icon


def resolve_export_filename_template(
    template: str,
    studio: "SekonicLAB",
    measurement: Optional[MeasurementResult] = None,
    *,
    chart_label: str = "",
    report_title: str = "",
    report_author: str = "",
    count: int = 0,
    fallback_stem: str = "eksport",
) -> str:
    """Podstawia zmienne %nazwa kolumny oraz metadane projektu do nazwy eksportowanego pliku."""
    now = datetime.now()
    meta = getattr(studio, "project_metadata", {}) or {}
    vars_map: Dict[str, str] = {
        "Data": now.strftime("%Y-%m-%d"),
        "DataCzas": now.strftime("%Y%m%d_%H%M%S"),
        "Godzina": now.strftime("%H-%M-%S"),
        "Wykres": chart_label or "Wykres",
        "Chart": chart_label or "Wykres",
        "Tytuł": report_title or meta.get("project_name") or "Raport",
        "Tytul": report_title or meta.get("project_name") or "Raport",
        "Title": report_title or meta.get("project_name") or "Raport",
        "Autor": report_author or meta.get("author") or "SekonicLAB",
        "Nazwa projektu": str(meta.get("project_name") or "Projekt"),
        "Projekt": str(meta.get("project_name") or "Projekt"),
        "Nazwa lampy": str(meta.get("fixture_name") or "Lampa"),
        "Lampa": str(meta.get("fixture_name") or "Lampa"),
        "Producent": str(meta.get("manufacturer") or "Producent"),
        "Źródło światła": str(meta.get("light_source") or "Zrodlo"),
        "Liczba": str(count or (1 if measurement is not None else 0)),
        "Count": str(count or (1 if measurement is not None else 0)),
    }

    if measurement is not None:
        m = measurement
        col_hex = studio._measurement_color(m)
        yr = studio._compute_y_ratio_vs_baseline(m)
        y_str = _fmt_opt(yr, ".4f") if yr is not None else (
            "1.0000" if (studio.baseline_result is not None and m.index == studio.baseline_result.index) else "ND"
        )
        t_only = m.timestamp.split(" ")[1] if " " in m.timestamp else m.timestamp
        vars_map.update({
            "Nr": str(m.index),
            "index": str(m.index),
            "Nazwa pomiaru": m.name,
            "Nazwa": m.name,
            "name": m.name,
            "Kolor HEX": col_hex,
            "Kolor": col_hex,
            "HEX": col_hex,
            "color": col_hex,
            "Czas": t_only.replace(":", "-"),
            "timestamp": m.timestamp.replace(":", "-"),
            "Δt [s]": f"{m.elapsed_s:.1f}",
            "dt": f"{m.elapsed_s:.1f}",
            "QA": qa_label(m, "ND"),
            "CCT [K]": f"{m.cct:.0f}",
            "CCT": f"{m.cct:.0f}",
            "CIE (x, y)": f"{m.cie_x:.4f}_{m.cie_y:.4f}",
            "CIE_xy": f"{m.cie_x:.4f}_{m.cie_y:.4f}",
            "CCI": m.cci_text,
            "Δuv": f"{m.duv:+.4f}",
            "duv": f"{m.duv:+.4f}",
            "Lux [lx]": f"{m.lux:.1f}",
            "Lux": f"{m.lux:.1f}",
            "Ee [mW/m²]": f"{m.irradiance_mw_m2:.1f}",
            "Ee": f"{m.irradiance_mw_m2:.1f}",
            "Y (vs Wzorzec)": y_str,
            "Y": y_str,
            "PPFD": f"{m.ppfd:.1f}",
            "Mel EDI": f"{m.melanopic_edi_lx:.1f}",
            "CRI Ra": _fmt_opt(m.ra, ".1f", "ND"),
            "Ra": _fmt_opt(m.ra, ".1f", "ND"),
            "R9": _fmt_opt(m.cri_samples.get(9), ".1f", "ND"),
            "TLCI": _fmt_opt(m.tlci, ".1f", "ND"),
            "SSIt / SSId": f"{_fmt_opt(m.ssit, '.0f', 'ND')}_{_fmt_opt(m.ssid, '.0f', 'ND')}",
            "SSI": f"{_fmt_opt(m.ssit, '.0f', 'ND')}_{_fmt_opt(m.ssid, '.0f', 'ND')}",
            "TM-30 Rf/Rg": f"{_fmt_opt(m.tm30_rf, '.1f', 'ND')}_{_fmt_opt(m.tm30_rg, '.0f', 'ND')}",
            "TM-30": f"{_fmt_opt(m.tm30_rf, '.1f', 'ND')}_{_fmt_opt(m.tm30_rg, '.0f', 'ND')}",
            "λp / λd [nm]": f"{m.peak_wl:.0f}_{m.dominant_wl:.0f}",
            "Źródło": m.source_label,
            "Source": m.source_label,
        })

    tpl = (template or "").strip()
    if not tpl:
        return _sanitize_filename(fallback_stem)

    keys_sorted = sorted(vars_map.keys(), key=len, reverse=True)
    lookup_lower = {k.lower(): v for k, v in vars_map.items()}
    pattern = re.compile(
        r"%(?:\{(" + "|".join(re.escape(k) for k in keys_sorted) + r")\}|("
        + "|".join(re.escape(k) for k in keys_sorted) + r"))",
        re.IGNORECASE,
    )
    resolved = pattern.sub(
        lambda mo: lookup_lower.get((mo.group(1) or mo.group(2) or "").lower(), mo.group(0)),
        tpl,
    )
    resolved = _sanitize_filename(resolved)
    resolved = re.sub(r"\s+", " ", resolved).strip(" .")
    return resolved or _sanitize_filename(fallback_stem)


class _FloatingTableWindow(QWidget):
    """Okno pływające dla odpiętej złączonej tabeli pomiarów; zamknięcie okna automatycznie ją zadokuje."""

    def __init__(self, parent: QWidget, on_redock):
        super().__init__(parent, Qt.Window)
        self._on_redock = on_redock
        self._closing_to_redock = False
        self.setWindowTitle(t_bi("Measurement Results Table — SekonicLAB", "Tabela wyników pomiarów — SekonicLAB"))
        self.resize(1240, 520)
        lay = QVBoxLayout(self)
        lay.setContentsMargins(6, 6, 6, 6)
        lay.setSpacing(0)
        self.body_layout = lay

    def closeEvent(self, event):
        if not self._closing_to_redock and callable(self._on_redock):
            self._closing_to_redock = True
            try:
                self._on_redock()
            finally:
                self._closing_to_redock = False
            event.ignore()
            return
        super().closeEvent(event)


# ==============================================================================
# KREATOR I EKSPORTER RAPORTU (OSADZONY W PANELU INSPEKTORA + OKNO PODGLĄDU A4)
# ==============================================================================
REPORT_AVAILABLE_COLUMNS = [
    ("index", "No."),
    ("name", "Measurement Name"),
    ("color", "Color HEX"),
    ("timestamp", "Time"),
    ("elapsed_s", "Δt [s]"),
    ("qa", "QA"),
    ("cct", "CCT [K]"),
    ("cie_xy", "CIE (x, y)"),
    ("cci", "CCI"),
    ("duv", "Δuv"),
    ("lux", "Lux [lx]"),
    ("irradiance_ee", "Ee [mW/m²]"),
    ("y_ratio", "Y (vs Baseline)"),
    ("ppfd", "PPFD"),
    ("mel_edi", "Mel EDI"),
    ("ra", "CRI Ra"),
    ("r9", "R9"),
    ("tlci", "TLCI est."),
    ("ssi", "SSIt / SSId"),
    ("tm30", "TM-30 Rf/Rg"),
    ("wl", "λp / λd [nm]"),
]

REPORT_COLUMNS_I18N: Dict[str, Tuple[str, str]] = {
    "index": ("No.", "Nr"),
    "name": ("Measurement Name", "Nazwa pomiaru"),
    "color": ("Color HEX", "Kolor HEX"),
    "timestamp": ("Time", "Czas"),
    "elapsed_s": ("Δt [s]", "Δt [s]"),
    "qa": ("QA", "QA"),
    "cct": ("CCT [K]", "CCT [K]"),
    "cie_xy": ("CIE (x, y)", "CIE (x, y)"),
    "cci": ("CCI", "CCI"),
    "duv": ("Δuv", "Δuv"),
    "lux": ("Lux [lx]", "Lux [lx]"),
    "irradiance_ee": ("Ee [mW/m²]", "Ee [mW/m²]"),
    "y_ratio": ("Y (vs Baseline)", "Y (vs Wzorzec)"),
    "ppfd": ("PPFD", "PPFD"),
    "mel_edi": ("Mel EDI", "Mel EDI"),
    "ra": ("CRI Ra", "CRI Ra"),
    "r9": ("R9", "R9"),
    "tlci": ("TLCI est.", "TLCI szac."),
    "ssi": ("SSIt / SSId", "SSIt / SSId"),
    "tm30": ("TM-30 Rf/Rg", "TM-30 Rf/Rg"),
    "wl": ("λp / λd [nm]", "λp / λd [nm]"),
}

REPORT_CHART_SPECS = [
    ("spd", "SPD Spectrogram"),
    ("cie", "CIE 1931 Diagram"),
    ("tm30", "TM-30 (CVG / Chroma)"),
    ("cri", "CRI (R1–R15)"),
]

REPORT_SECTION_I18N: Dict[str, Tuple[str, str]] = {
    "summary": ("Summary & Baseline", "Podsumowanie i wzorzec"),
    "table": ("Measurements Table", "Tabela pomiarów"),
    "qa_trend": ("QA Control & Series Trend", "Kontrola QA i trend serii"),
    "ies": (".IES Photometric Parameters", "Parametry fotometryczne .IES"),
}

REPORT_CHART_I18N: Dict[str, Tuple[str, str]] = {
    "spd": ("SPD Spectrogram", "Spektrogram SPD"),
    "cie": ("CIE 1931 Diagram", "Diagram CIE 1931"),
    "tm30": ("TM-30 (CVG / Chroma)", "TM-30 (CVG / Chroma)"),
    "cri": ("CRI (R1–R15)", "CRI (R1–R15)"),
}

REPORT_OPTION_I18N: Dict[str, Tuple[str, str]] = {
    "Pozioma (Landscape)": ("Landscape", "Pozioma (Landscape)"),
    "Pionowa (Portrait)": ("Portrait", "Pionowa (Portrait)"),
    "Pod tabelą": ("Below table", "Pod tabelą"),
    "Nad tabelą": ("Above table", "Nad tabelą"),
    "Osobna strona po tabeli": ("Separate page after table", "Osobna strona po tabeli"),
    "Obok poprzedniego": ("Next to previous", "Obok poprzedniego"),
    "Nowy wiersz": ("New row", "Nowy wiersz"),
    "Nowa strona": ("New page", "Nowa strona"),
    "Lewo": ("Left", "Lewo"),
    "Środek": ("Center", "Środek"),
    "Prawo": ("Right", "Prawo"),
    "Widoczne w Measurement Managerze": ("Visible in Measurement Manager", "Widoczne w Measurement Managerze"),
    "Wszystkie pomiary w sesji": ("All measurements in session", "Wszystkie pomiary w sesji"),
    "Tylko aktywny pomiar": ("Active measurement only", "Tylko aktywny pomiar"),
    "Brak": ("None", "Brak"),
    "Pomiar": ("Measurement", "Pomiar"),
    "Typ danych (CIE / TM-30 / CRI / SPD)": ("Data type (CIE / TM-30 / CRI / SPD)", "Typ danych (CIE / TM-30 / CRI / SPD)"),
    "Status QA (PASS / FAIL)": ("QA Status (PASS / FAIL)", "Status QA (PASS / FAIL)"),
    "Źródło pomiaru": ("Measurement source", "Źródło pomiaru"),
    "Wszystkie": ("All", "Wszystkie"),
    "Tylko PASS": ("PASS only", "Tylko PASS"),
    "Tylko FAIL": ("FAIL only", "Tylko FAIL"),
}


def _report_col_map() -> Dict[str, str]:
    return {k: t_bi(en, pl) for k, (en, pl) in REPORT_COLUMNS_I18N.items()}


def _report_opt_label(canonical: str) -> str:
    pair = REPORT_OPTION_I18N.get(canonical)
    return t_bi(pair[0], pair[1]) if pair else str(canonical)


class ReportPreviewWindow(QWidget):
    """Pełnoekranowe/pływające okno podglądu stron A4 raportu z nawigacją i szybkim eksportem."""

    def __init__(self, designer: "ReportDesignerWidget"):
        super().__init__(designer.studio, Qt.Window)
        self.designer = designer
        self.setWindowTitle(t_bi("A4 Report Preview — SekonicLAB", "Podgląd Raportu A4 — SekonicLAB"))
        self.resize(980, 780)
        self.setStyleSheet(designer.studio.styleSheet())
        self._pages: List[str] = []
        self._page_filter: int = 0

        root = QVBoxLayout(self)
        root.setContentsMargins(8, 8, 8, 8)
        root.setSpacing(6)

        top = QHBoxLayout()
        top.setSpacing(6)
        self.lbl_title = QLabel(t_bi("Report Pages Preview", "Podgląd stron raportu"))
        self.lbl_title.setStyleSheet("font-weight: 700; font-size: 13px; color: #FFFFFF;")

        self.btn_prev_page = QPushButton("◀")
        self.btn_prev_page.setFixedWidth(30)
        self.btn_prev_page.clicked.connect(lambda: self._step_page(-1))

        self.cmb_preview_page = QComboBox()
        self.cmb_preview_page.setMinimumWidth(160)
        self.cmb_preview_page.currentIndexChanged.connect(self._on_page_combo_changed)

        self.btn_next_page = QPushButton("▶")
        self.btn_next_page.setFixedWidth(30)
        self.btn_next_page.clicked.connect(lambda: self._step_page(1))

        self.btn_refresh = QPushButton(t_bi("↻ Refresh", "↻ Odśwież"))
        self.btn_refresh.clicked.connect(self.designer.refresh_preview)

        self.btn_pdf = QPushButton(t_bi("Export PDF…", "Eksportuj PDF…"))
        self.btn_pdf.clicked.connect(self.designer._export_pdf)

        self.btn_html = QPushButton(t_bi("Export HTML…", "Eksportuj HTML…"))
        self.btn_html.setObjectName("PrimaryBtn")
        self.btn_html.clicked.connect(self.designer._export_html)

        top.addWidget(self.lbl_title)
        top.addStretch()
        top.addWidget(self.btn_prev_page)
        top.addWidget(self.cmb_preview_page)
        top.addWidget(self.btn_next_page)
        top.addWidget(self.btn_refresh)
        top.addWidget(self.btn_pdf)
        top.addWidget(self.btn_html)
        root.addLayout(top)

        self.browser = QTextBrowser()
        self.browser.setOpenExternalLinks(False)
        self.browser.setStyleSheet(
            "QTextBrowser { background-color: #2B2D30; color: #1A1C1E; border: 1px solid #3C4043; border-radius: 6px; padding: 6px; }"
        )
        root.addWidget(self.browser)

    def retranslate_ui(self):
        self.setWindowTitle(t_bi("A4 Report Preview — SekonicLAB", "Podgląd Raportu A4 — SekonicLAB"))
        self.lbl_title.setText(t_bi("Report Pages Preview", "Podgląd stron raportu"))
        self.btn_refresh.setText(t_bi("↻ Refresh", "↻ Odśwież"))
        self.btn_pdf.setText(t_bi("Export PDF…", "Eksportuj PDF…"))
        self.btn_html.setText(t_bi("Export HTML…", "Eksportuj HTML…"))
        if self._pages:
            self.set_pages(self._pages)

    def _step_page(self, delta: int):
        n_pages = len(self._pages)
        if n_pages <= 1:
            return
        cur = self._page_filter
        if cur == 0:
            nxt = 1 if delta > 0 else n_pages
        else:
            nxt = max(1, min(n_pages, cur + delta))
        self.cmb_preview_page.setCurrentIndex(nxt)

    def _on_page_combo_changed(self, idx: int):
        if idx < 0:
            return
        self._page_filter = idx
        self._render_pages()

    def set_pages(self, pages: List[str]):
        self._pages = list(pages)
        n_pages = len(self._pages)
        prev_sel = self._page_filter
        self.cmb_preview_page.blockSignals(True)
        self.cmb_preview_page.clear()
        self.cmb_preview_page.addItem(t_bi(f"All pages ({n_pages})", f"Wszystkie strony ({n_pages})"))
        for i in range(1, n_pages + 1):
            self.cmb_preview_page.addItem(t_bi(f"Page {i} / {n_pages}", f"Strona {i} / {n_pages}"))
        self._page_filter = prev_sel if (0 <= prev_sel <= n_pages) else 0
        self.cmb_preview_page.setCurrentIndex(self._page_filter)
        self.cmb_preview_page.blockSignals(False)
        self.btn_prev_page.setEnabled(n_pages > 1)
        self.btn_next_page.setEnabled(n_pages > 1)
        self._render_pages()

    def _render_pages(self):
        pages = self._pages
        n_pages = len(pages)
        cfg = self.designer.cfg
        is_land = "Landscape" in cfg.get("orientation", "Pozioma (Landscape)")
        ori_txt = (
            t_bi("A4 Landscape", "A4 Pozioma (Landscape)")
            if is_land
            else t_bi("A4 Portrait", "A4 Pionowa (Portrait)")
        )
        sheet_pad = max(8, min(28, int(round(int(cfg.get("margins_mm", 12)) * 1.1))))

        if 0 < self._page_filter <= n_pages:
            indices = [self._page_filter - 1]
        else:
            indices = list(range(n_pages))

        body_chunks: List[str] = []
        for idx in indices:
            page_no = idx + 1
            page_hdr = t_bi(f"Page {page_no} of {n_pages}", f"Strona {page_no} z {n_pages}")
            body_chunks.append(
                f"<div style='color:#D0D4D8;font-size:11px;font-weight:700;margin:8px 0 4px 2px;'>"
                f"{page_hdr}  •  {ori_txt}"
                "</div>"
                "<table width='100%' cellspacing='0' cellpadding='0' "
                "style='background-color:#FFFFFF;border:2px solid #7A8087;margin-bottom:14px;'>"
                f"<tr><td style='padding:{sheet_pad}px;text-align:left;vertical-align:top;border:none;background-color:#FFFFFF;'>"
                f"{pages[idx]}"
                "</td></tr></table>"
            )

        lang_code = get_app_lang()
        html_doc = (
            f"<!DOCTYPE html><html lang='{lang_code}'><head><meta charset='utf-8'>"
            "<style>"
            "body { font-family: Segoe UI, Arial, sans-serif; background-color: #2B2D30; color: #1A1C1E; margin: 6px; }"
            "h1 { margin: 0 0 4px 0; font-size: 17px; color: #111315; }"
            "h2 { margin: 0 0 5px 0; font-size: 13px; color: #111315; }"
            ".sub { color: #4A5056; font-size: 10.5px; margin-bottom: 8px; }"
            ".sec { background-color: #FFFFFF; border: 1px solid #CFD4DA; padding: 8px; margin-bottom: 8px; }"
            ".meta-tbl { width: 100%; border-collapse: collapse; font-size: 9.5px; }"
            ".meta-tbl td { border: 1px solid #E1E4E8; padding: 3px 6px; text-align: left; color: #1A1C1E; }"
            ".meta-k { background-color: #F1F3F5; font-weight: 700; width: 20%; }"
            "table.data { width: 100%; border-collapse: collapse; font-size: 9.5px; }"
            "table.data th, table.data td { border: 1px solid #CFD4DA; padding: 3px 4px; text-align: center; color: #1A1C1E; }"
            "table.data th { background-color: #F1F3F5; color: #111315; font-weight: 700; }"
            ".grp-hdr { background-color: #E9ECEF; font-weight: 700; text-align: left; color: #111315; }"
            ".pass { color: #137333; font-weight: 700; } .fail { color: #C5221F; font-weight: 700; }"
            ".page-foot { color: #5F6368; font-size: 9.5px; border-top: 1px solid #E1E4E8; margin-top: 8px; padding-top: 4px; }"
            "</style></head><body>"
            + "".join(body_chunks)
            + "</body></html>"
        )
        self.browser.setHtml(html_doc)


class ReportDesignerWidget(QWidget):
    """Konfigurator raportu w stylu Capture osadzony w prawym panelu inspektora (z osobnym oknem podglądu A4)."""

    def __init__(self, studio: "SekonicLAB", parent: Optional[QWidget] = None):
        super().__init__(parent)
        self.studio = studio

        all_col_keys = [k for k, _ in REPORT_AVAILABLE_COLUMNS]
        self.cfg = {
            "title": t_bi("SekonicLAB Measurement Report", "Raport Pomiarowy SekonicLAB"),
            "subtitle": t_bi(
                f"Generated: {datetime.now().strftime('%Y-%m-%d %H:%M')}",
                f"Data wygenerowania: {datetime.now().strftime('%Y-%m-%d %H:%M')}",
            ),
            "author": "SekonicLAB",
            "notes": "",
            "sync_project_metadata": True,
            "report_filename_template": "%Tytuł_%DataCzas",
            "chart_filename_template": "%Nr_%Nazwa pomiaru_%Wykres_%CCT [K]K",
            "orientation": "Pozioma (Landscape)",
            "margins_mm": 12,
            "include_footer": True,
            "source_mode": "Widoczne w Measurement Managerze",
            "per_measurement_pages": False,
            "include_overview_page": True,
            "include_overview_charts": False,
            "charts_position": "Pod tabelą",
            "sections": {
                sk: {"enabled": sk in ("summary", "table"), "label": t_bi(en, pl)}
                for sk, (en, pl) in REPORT_SECTION_I18N.items()
            },
            "charts": {
                ck: {
                    "enabled": True,
                    "label": t_bi(en, pl),
                    "width_pct": 50,
                    "height_px": 230,
                    "align": "Środek",
                    "placement": "Obok poprzedniego",
                }
                for ck, (en, pl) in REPORT_CHART_I18N.items()
            },
            "chart_order": [k for k, _ in REPORT_CHART_SPECS],
            "custom_blocks": [],
            "column_order": list(all_col_keys),
            "columns": list(all_col_keys),
            "group_by": "Brak",
            "sort_by": "index",
            "sort_asc": True,
            "filter_qa": "Wszystkie",
            "min_lux": 0.0,
            "name_contains": "",
        }
        self._active_props_widget: Optional[QWidget] = None
        self._retired_props: List[QWidget] = []
        self._rebuilding_tree = False
        self._refreshing_preview = False
        self._pending_preview = False
        self._pending_props_args: Optional[Tuple[tuple, Optional[str]]] = None
        self._pending_tree_key: Optional[tuple] = None
        self._preview_window: Optional[ReportPreviewWindow] = None
        self._last_preview_pages: List[str] = []

        self._preview_timer = QTimer(self)
        self._preview_timer.setSingleShot(True)
        self._preview_timer.setInterval(90)
        self._preview_timer.timeout.connect(self._flush_preview_if_open)

        self._props_timer = QTimer(self)
        self._props_timer.setSingleShot(True)
        self._props_timer.setInterval(0)
        self._props_timer.timeout.connect(self._flush_scheduled_props)

        self._tree_timer = QTimer(self)
        self._tree_timer.setSingleShot(True)
        self._tree_timer.setInterval(0)
        self._tree_timer.timeout.connect(self._flush_scheduled_tree)

        self._load_default_template_if_exists()
        self._normalize_cfg()
        self.sync_from_project_metadata(refresh=False)
        self._build_ui()
        self._rebuild_tree()

    def stop_timers(self):
        self._preview_timer.stop()
        self._props_timer.stop()
        self._tree_timer.stop()
        if self._preview_window is not None:
            self._preview_window.close()

    def _template_path(self) -> Path:
        return _app_base_dir() / "report_template.json"

    def _normalize_cfg(self):
        """Ujednolica strukturę konfiguracji (z zachowaniem wstecznej zgodności szablonów)."""
        valid_cols = [k for k, _ in REPORT_AVAILABLE_COLUMNS]
        valid_col_set = set(valid_cols)

        raw_order = self.cfg.get("column_order")
        if not isinstance(raw_order, list) or not raw_order:
            raw_order = list(self.cfg.get("columns", []))
        col_order: List[str] = []
        for c in raw_order:
            if c in valid_col_set and c not in col_order:
                col_order.append(c)
        for c in valid_cols:
            if c not in col_order:
                col_order.append(c)
        self.cfg["column_order"] = col_order

        active_set = {c for c in self.cfg.get("columns", []) if c in valid_col_set}
        self.cfg["columns"] = [c for c in col_order if c in active_set]

        valid_charts = [k for k, _ in REPORT_CHART_SPECS]
        chart_defaults = {
            k: {
                "enabled": True,
                "label": lbl,
                "width_pct": 50,
                "height_px": 230,
                "align": "Środek",
                "placement": "Obok poprzedniego",
            }
            for k, lbl in REPORT_CHART_SPECS
        }
        charts_cfg = self.cfg.get("charts")
        if not isinstance(charts_cfg, dict):
            charts_cfg = {}
        for ck in valid_charts:
            entry = dict(chart_defaults[ck])
            if isinstance(charts_cfg.get(ck), dict):
                entry.update(charts_cfg[ck])
            entry["enabled"] = bool(entry.get("enabled", True))
            entry["width_pct"] = int(max(25, min(100, int(entry.get("width_pct", 50)))))
            entry["height_px"] = int(max(120, min(650, int(entry.get("height_px", 230)))))
            if entry.get("align") not in ("Lewo", "Środek", "Prawo"):
                entry["align"] = "Środek"
            if entry.get("placement") not in ("Obok poprzedniego", "Nowy wiersz", "Nowa strona"):
                entry["placement"] = "Obok poprzedniego"
            charts_cfg[ck] = entry
        self.cfg["charts"] = charts_cfg

        raw_ch_order = self.cfg.get("chart_order")
        if not isinstance(raw_ch_order, list):
            raw_ch_order = list(valid_charts)
        ch_order: List[str] = []
        for ck in raw_ch_order:
            if ck in valid_charts and ck not in ch_order:
                ch_order.append(ck)
        for ck in valid_charts:
            if ck not in ch_order:
                ch_order.append(ck)
        self.cfg["chart_order"] = ch_order

        if self.cfg.get("charts_position") not in ("Pod tabelą", "Nad tabelą", "Osobna strona po tabeli"):
            self.cfg["charts_position"] = "Pod tabelą"
        self.cfg["per_measurement_pages"] = bool(self.cfg.get("per_measurement_pages", False))
        self.cfg["include_overview_page"] = bool(self.cfg.get("include_overview_page", True))
        self.cfg["include_overview_charts"] = bool(self.cfg.get("include_overview_charts", False))
        self.cfg["sync_project_metadata"] = bool(self.cfg.get("sync_project_metadata", True))
        if not self.cfg.get("report_filename_template"):
            self.cfg["report_filename_template"] = "%Tytuł_%DataCzas"
        if not self.cfg.get("chart_filename_template"):
            self.cfg["chart_filename_template"] = "%Nr_%Nazwa pomiaru_%Wykres_%CCT [K]K"

    def _merge_loaded_cfg(self, loaded: dict):
        for k, v in loaded.items():
            if k == "sections" and isinstance(v, dict):
                for sk, sv in v.items():
                    if sk in self.cfg["sections"] and isinstance(sv, dict):
                        self.cfg["sections"][sk].update(sv)
                    elif sk == "charts_spd_cie" and isinstance(sv, dict) and "charts" not in loaded:
                        en = bool(sv.get("enabled", True))
                        self.cfg["charts"]["spd"]["enabled"] = en
                        self.cfg["charts"]["cie"]["enabled"] = en
                    elif sk == "charts_tm30_cri" and isinstance(sv, dict) and "charts" not in loaded:
                        en = bool(sv.get("enabled", True))
                        self.cfg["charts"]["tm30"]["enabled"] = en
                        self.cfg["charts"]["cri"]["enabled"] = en
            elif k == "charts" and isinstance(v, dict):
                for ck, cv in v.items():
                    if ck in self.cfg["charts"] and isinstance(cv, dict):
                        self.cfg["charts"][ck].update(cv)
            elif k in self.cfg:
                self.cfg[k] = v
        self._normalize_cfg()

    def _load_default_template_if_exists(self):
        try:
            loaded = _safe_read_json_file(self._template_path(), max_bytes=MAX_TEMPLATE_FILE_BYTES)
            if isinstance(loaded, dict):
                self._merge_loaded_cfg(loaded)
        except Exception:
            pass

    def _save_template_to_path(self, path: str):
        _atomic_write(path, lambda f: json.dump(self.cfg, f, ensure_ascii=False, indent=2))

    def _load_template_from_path(self, path: str):
        p_tpl = Path(path)
        if p_tpl.stat().st_size > MAX_TEMPLATE_FILE_BYTES:
            raise ValueError("Plik szablonu raportu jest zbyt duży (> 2 MB).")
        loaded = json.loads(p_tpl.read_text(encoding="utf-8"))
        if not isinstance(loaded, dict):
            raise ValueError("Niepoprawny format szablonu raportu.")
        self._merge_loaded_cfg(loaded)
        self._schedule_tree_rebuild(("report", None))
        self._schedule_props_refresh(("report", None))
        self._schedule_preview_refresh()

    def sync_from_project_metadata(self, *, refresh: bool = True, force: bool = False):
        """Synchronizuje tytuł, podtytuł, autora i uwagi raportu z metadanymi Projektu (Kategoria 1)."""
        if not force and not self.cfg.get("sync_project_metadata", True):
            return
        meta = getattr(self.studio, "project_metadata", None) or {}
        proj = (meta.get("project_name") or "").strip()
        fix = (meta.get("fixture_name") or "").strip()
        man = (meta.get("manufacturer") or "").strip()
        auth = (meta.get("author") or "").strip()
        dt = (meta.get("date") or "").strip()
        notes = (meta.get("notes") or "").strip()

        if proj and fix:
            self.cfg["title"] = f"{proj} — {fix}"
        elif proj:
            self.cfg["title"] = proj
        elif fix:
            self.cfg["title"] = t_bi(f"Measurement Report — {fix}", f"Raport Pomiarowy — {fix}")

        sub_parts = []
        if man:
            sub_parts.append(t_bi(f"Manufacturer: {man}", f"Producent: {man}"))
        if dt:
            sub_parts.append(t_bi(f"Date: {dt}", f"Data: {dt}"))
        if sub_parts:
            self.cfg["subtitle"] = " | ".join(sub_parts)
        if auth:
            self.cfg["author"] = auth
        self.cfg["notes"] = notes

        if refresh and hasattr(self, "tree"):
            self._update_tree_in_place()
            cur = self.tree.currentItem()
            if cur is not None and cur.data(0, Qt.UserRole) == ("report", None):
                self._schedule_props_refresh(("report", None))
            self._schedule_preview_refresh()

    def _project_metadata_rows(self) -> List[Tuple[str, str]]:
        meta = getattr(self.studio, "project_metadata", None) or {}
        rows: List[Tuple[str, str]] = []
        mapping = [
            (t_bi("Project Name", "Nazwa projektu"), meta.get("project_name", "")),
            (t_bi("Luminaire Name", "Nazwa lampy"), meta.get("fixture_name", "")),
            (t_bi("Manufacturer", "Producent"), meta.get("manufacturer", "")),
            (t_bi("Light Source", "Źródło światła"), meta.get("light_source", "")),
            (t_bi("Source Power [W]", "Moc źródła [W]"), f"{float(meta.get('source_power_w', 0.0)):.1f} W" if float(meta.get("source_power_w", 0.0) or 0.0) > 0 else ""),
            (t_bi("Total Power [W]", "Moc całkowita lampy [W]"), f"{float(meta.get('total_power_w', 0.0)):.1f} W" if float(meta.get("total_power_w", 0.0) or 0.0) > 0 else ""),
            (t_bi("Operator / Author", "Operator / Autor"), meta.get("author", "")),
            (t_bi("Date", "Data"), meta.get("date", "")),
        ]
        for k, v in mapping:
            sv = str(v or "").strip()
            if sv:
                rows.append((k, sv))
        return rows

    def _project_logo_path(self) -> Optional[Path]:
        meta = getattr(self.studio, "project_metadata", None) or {}
        lp = str(meta.get("logo_path") or "").strip()
        if not lp:
            return None
        return _validate_logo_file(Path(lp))

    def _build_ui(self):
        root = QVBoxLayout(self)
        root.setContentsMargins(4, 4, 4, 4)
        root.setSpacing(6)

        self.report_v_splitter = QSplitter(Qt.Vertical)

        # Góra: Zawartość (drzewo) + przyciski kolejności i bloków
        top_w = QWidget()
        top_lay = QVBoxLayout(top_w)
        top_lay.setContentsMargins(0, 0, 0, 2)
        top_lay.setSpacing(4)

        hdr_row = QHBoxLayout()
        hdr_row.setSpacing(4)
        self.lbl_tree_hdr = QLabel(t_bi("Content", "Zawartość"))
        self.lbl_tree_hdr.setStyleSheet("font-weight: 700; font-size: 12px; color: #FFFFFF;")
        hdr_row.addWidget(self.lbl_tree_hdr)
        hdr_row.addStretch()

        self.btn_move_up = QPushButton("▲")
        self.btn_move_up.setFixedSize(26, 22)
        self.btn_move_up.setStyleSheet("padding: 0px;")
        self.btn_move_up.setToolTip("Przesuń zaznaczony element wyżej")
        self.btn_move_up.clicked.connect(lambda: self._move_selected_tree_item(-1))

        self.btn_move_down = QPushButton("▼")
        self.btn_move_down.setFixedSize(26, 22)
        self.btn_move_down.setStyleSheet("padding: 0px;")
        self.btn_move_down.setToolTip("Przesuń zaznaczony element niżej")
        self.btn_move_down.clicked.connect(lambda: self._move_selected_tree_item(1))

        self.btn_add_block = QPushButton("+ Blok")
        self.btn_add_block.setFixedHeight(22)
        self.btn_add_block.setStyleSheet("padding: 1px 7px; font-size: 11px;")
        self.btn_add_block.setToolTip("Dodaj własny blok tekstowy do raportu")
        self.btn_add_block.clicked.connect(self._on_add_custom_block)

        self.btn_del_block = QPushButton("Usuń")
        self.btn_del_block.setFixedHeight(22)
        self.btn_del_block.setStyleSheet("padding: 1px 7px; font-size: 11px;")
        self.btn_del_block.setToolTip("Usuń zaznaczony własny blok")
        self.btn_del_block.clicked.connect(self._on_delete_custom_block)

        self.btn_more = QPushButton("Więcej…")
        self.btn_more.setFixedHeight(22)
        self.btn_more.setStyleSheet("padding: 1px 7px; font-size: 11px;")
        self.btn_more.setToolTip("Szablon raportu (.json) i synchronizacja metadanych projektu")
        self.btn_more.clicked.connect(self._on_more_menu)

        hdr_row.addWidget(self.btn_move_up)
        hdr_row.addWidget(self.btn_move_down)
        hdr_row.addWidget(self.btn_add_block)
        hdr_row.addWidget(self.btn_del_block)
        hdr_row.addWidget(self.btn_more)
        top_lay.addLayout(hdr_row)

        self.tree = QTreeWidget()
        self.tree.setHeaderHidden(True)
        self.tree.setMinimumHeight(130)
        self.tree.itemSelectionChanged.connect(self._on_tree_selection_changed)
        self.tree.itemChanged.connect(self._on_tree_item_changed)
        top_lay.addWidget(self.tree)

        # Dół splittera: Właściwości wybranego elementu
        props_w = QFrame()
        props_w.setObjectName("ReportPropsBox")
        props_w.setStyleSheet(
            "QFrame#ReportPropsBox { background-color: #1E1F20; border: 1px solid #3C4043; border-radius: 6px; }"
            "QLabel { background: transparent; border: none; }"
            "QCheckBox { background: transparent; border: none; }"
        )
        props_lay = QVBoxLayout(props_w)
        props_lay.setContentsMargins(6, 6, 6, 6)
        props_lay.setSpacing(4)

        self.lbl_props_header = QLabel("Właściwości")
        self.lbl_props_header.setStyleSheet("font-weight: 700; font-size: 12px; color: #FFFFFF;")
        props_lay.addWidget(self.lbl_props_header)

        self.props_scroll = QScrollArea()
        self.props_scroll.setWidgetResizable(True)
        self.props_scroll.setFrameShape(QFrame.NoFrame)
        self.props_scroll.setStyleSheet("QScrollArea { background: transparent; border: none; }")
        props_lay.addWidget(self.props_scroll)

        self.report_v_splitter.addWidget(top_w)
        self.report_v_splitter.addWidget(props_w)
        self.report_v_splitter.setSizes([250, 310])
        root.addWidget(self.report_v_splitter, 1)

        # Dolny pasek akcji (2 zwarte wiersze dopasowane do szerokości prawego panelu)
        act_row1 = QHBoxLayout()
        act_row1.setSpacing(4)
        self.btn_page_setup = QPushButton("Ustawienia strony…")
        self.btn_page_setup.setStyleSheet("padding: 4px 6px; font-size: 11px;")
        self.btn_page_setup.clicked.connect(lambda: self._schedule_props_refresh(("page_setup", None)))

        self.btn_preview_win = QPushButton("Podgląd w oknie…")
        self.btn_preview_win.setStyleSheet("padding: 4px 6px; font-size: 11px;")
        self.btn_preview_win.clicked.connect(self.open_preview_window)

        self.btn_export_png = QPushButton("PNG…")
        self.btn_export_png.setStyleSheet("padding: 4px 8px; font-size: 11px;")
        self.btn_export_png.setToolTip("Eksportuj pojedyncze (i zbiorcze) wykresy w formacie PNG ze zmiennymi %nazwa kolumny")
        self.btn_export_png.clicked.connect(lambda: self.export_charts_png())

        act_row1.addWidget(self.btn_page_setup)
        act_row1.addWidget(self.btn_preview_win)
        act_row1.addWidget(self.btn_export_png)
        root.addLayout(act_row1)

        act_row2 = QHBoxLayout()
        act_row2.setSpacing(6)
        self.btn_export_pdf = QPushButton("Eksportuj do PDF…")
        self.btn_export_pdf.setObjectName("PrimaryBtn")
        self.btn_export_pdf.clicked.connect(self._export_pdf)

        self.btn_export_html = QPushButton("Eksportuj do HTML…")
        self.btn_export_html.clicked.connect(self._export_html)

        act_row2.addWidget(self.btn_export_pdf, 1)
        act_row2.addWidget(self.btn_export_html, 1)
        root.addLayout(act_row2)

    def retranslate_ui(self):
        """Aktualizuje wszystkie etykiety, drzewo, panel właściwości oraz okno podglądu raportu po zmianie języka."""
        for sk, (en_lbl, pl_lbl) in REPORT_SECTION_I18N.items():
            if sk in self.cfg["sections"]:
                cur_lbl = self.cfg["sections"][sk].get("label", "")
                if cur_lbl in (en_lbl, pl_lbl, ""):
                    self.cfg["sections"][sk]["label"] = t_bi(en_lbl, pl_lbl)
        for ck, (en_lbl, pl_lbl) in REPORT_CHART_I18N.items():
            if ck in self.cfg["charts"]:
                cur_lbl = self.cfg["charts"][ck].get("label", "")
                if cur_lbl in (en_lbl, pl_lbl, ""):
                    self.cfg["charts"][ck]["label"] = t_bi(en_lbl, pl_lbl)
        if self.cfg.get("title") in ("SekonicLAB Measurement Report", "Raport Pomiarowy SekonicLAB"):
            self.cfg["title"] = t_bi("SekonicLAB Measurement Report", "Raport Pomiarowy SekonicLAB")
        if self.cfg.get("sync_project_metadata", True):
            self.sync_from_project_metadata(refresh=False)

        if hasattr(self, "lbl_tree_hdr"):
            self.lbl_tree_hdr.setText(t_bi("Content", "Zawartość"))
        if hasattr(self, "btn_move_up"):
            self.btn_move_up.setToolTip(t_bi("Move selected item up", "Przesuń zaznaczony element wyżej"))
        if hasattr(self, "btn_move_down"):
            self.btn_move_down.setToolTip(t_bi("Move selected item down", "Przesuń zaznaczony element niżej"))
        if hasattr(self, "btn_add_block"):
            self.btn_add_block.setText(t_bi("+ Block", "+ Blok"))
            self.btn_add_block.setToolTip(t_bi("Add custom text block to report", "Dodaj własny blok tekstowy do raportu"))
        if hasattr(self, "btn_del_block"):
            self.btn_del_block.setText(t_bi("Delete", "Usuń"))
            self.btn_del_block.setToolTip(t_bi("Delete selected custom block", "Usuń zaznaczony własny blok"))
        if hasattr(self, "btn_more"):
            self.btn_more.setText(t_bi("More…", "Więcej…"))
            self.btn_more.setToolTip(t_bi("Report template (.json) and project metadata sync", "Szablon raportu (.json) i synchronizacja metadanych projektu"))
        if hasattr(self, "btn_page_setup"):
            self.btn_page_setup.setText(t_bi("Page Setup…", "Ustawienia strony…"))
        if hasattr(self, "btn_preview_win"):
            self.btn_preview_win.setText(t_bi("Preview Window…", "Podgląd w oknie…"))
        if hasattr(self, "btn_export_png"):
            self.btn_export_png.setToolTip(t_bi(
                "Export individual (and overview) charts to PNG using %column variables",
                "Eksportuj pojedyncze (i zbiorcze) wykresy w formacie PNG ze zmiennymi %nazwa kolumny",
            ))
        if hasattr(self, "btn_export_pdf"):
            self.btn_export_pdf.setText(t_bi("Export to PDF…", "Eksportuj do PDF…"))
        if hasattr(self, "btn_export_html"):
            self.btn_export_html.setText(t_bi("Export to HTML…", "Eksportuj do HTML…"))

        if hasattr(self, "tree"):
            self._update_tree_in_place()
        if hasattr(self, "lbl_props_header"):
            cur = self.tree.currentItem() if hasattr(self, "tree") else None
            if cur is not None and cur.data(0, Qt.UserRole):
                self._show_props_for_key(cur.data(0, Qt.UserRole))
            else:
                self.lbl_props_header.setText(t_bi("Properties", "Właściwości"))
        if self._preview_window is not None:
            self._preview_window.retranslate_ui()
            if self._preview_window.isVisible():
                self.refresh_preview()

    def _schedule_preview_refresh(self):
        if self._preview_window is not None and self._preview_window.isVisible():
            self._preview_timer.start(90)

    def _flush_preview_if_open(self):
        if self._preview_window is not None and self._preview_window.isVisible():
            self.refresh_preview()

    def _schedule_props_refresh(self, key: tuple, preselect_chart: Optional[str] = None):
        self._pending_props_args = (key, preselect_chart)
        self._props_timer.start(0)

    def _flush_scheduled_props(self):
        args = self._pending_props_args
        self._pending_props_args = None
        if args is not None:
            self._show_props_for_key(args[0], preselect_chart=args[1])

    def _schedule_tree_rebuild(self, select_key: Optional[tuple] = None):
        self._pending_tree_key = select_key
        self._tree_timer.start(0)

    def _flush_scheduled_tree(self):
        key = self._pending_tree_key
        self._pending_tree_key = None
        self._rebuild_tree(select_key=key)

    def _set_props_content(self, content_widget: QWidget):
        """Bezpiecznie podmienia panel właściwości bez synchronicznego niszczenia widgetu-nadawcy sygnału."""
        old = self.props_scroll.takeWidget()
        if old is not None:
            old.hide()
            self._retired_props.append(old)
            old.destroyed.connect(
                lambda _o=None, w=old: self._retired_props.remove(w) if w in self._retired_props else None
            )
            old.deleteLater()
        content_widget.setStyleSheet("QWidget { background: transparent; }")
        self.props_scroll.setWidget(content_widget)
        self._active_props_widget = content_widget

    def _add_tree_node(self, parent, title: str, key: tuple, checkable: bool = False, checked: bool = True):
        item = QTreeWidgetItem(parent if parent is not None else self.tree)
        item.setText(0, title)
        item.setData(0, Qt.UserRole, key)
        if checkable:
            item.setFlags(item.flags() | Qt.ItemIsUserCheckable)
            item.setCheckState(0, Qt.Checked if checked else Qt.Unchecked)
        return item

    def _find_tree_item_by_key(self, target_key: tuple) -> Optional[QTreeWidgetItem]:
        def walk(it: QTreeWidgetItem) -> Optional[QTreeWidgetItem]:
            if it.data(0, Qt.UserRole) == target_key:
                return it
            for i in range(it.childCount()):
                found = walk(it.child(i))
                if found is not None:
                    return found
            return None

        for i in range(self.tree.topLevelItemCount()):
            found = walk(self.tree.topLevelItem(i))
            if found is not None:
                return found
        return None

    def _update_tree_in_place(self):
        """Aktualizuje etykiety, liczniki i checkboxy drzewa BEZ wywoływania tree.clear() (eliminuje segfaulty Qt)."""
        if self._rebuilding_tree or not hasattr(self, "tree"):
            return
        self._rebuilding_tree = True
        self.tree.blockSignals(True)
        try:
            col_map = _report_col_map()
            active_cols = set(self.cfg["columns"])
            en_charts = sum(1 for ck in self.cfg["chart_order"] if self.cfg["charts"][ck]["enabled"])
            pm_tag = t_bi(" [1/page]", " [1/str.]") if self.cfg.get("per_measurement_pages") else ""
            ov_ch_tag = t_bi(", +overview", ", +zbiorcze") if self.cfg.get("include_overview_charts") else ""
            sort_dir_lbl = "↑" if self.cfg.get("sort_asc", True) else "↓"
            sort_col_lbl = col_map.get(self.cfg.get("sort_by", "index"), self.cfg.get("sort_by", "index"))

            def walk(it: QTreeWidgetItem):
                key = it.data(0, Qt.UserRole)
                if key:
                    kind, sub = key
                    if kind == "report":
                        it.setText(0, t_bi(f"Report — {self.cfg['title']}{pm_tag}", f"Raport — {self.cfg['title']}{pm_tag}"))
                    elif kind == "section" and sub in self.cfg["sections"]:
                        s = self.cfg["sections"][sub]
                        it.setText(0, s["label"])
                        it.setCheckState(0, Qt.Checked if s["enabled"] else Qt.Unchecked)
                    elif kind == "folder" and sub == "sources":
                        it.setText(0, t_bi("Sources", "Źródła"))
                    elif kind == "folder" and sub == "columns":
                        it.setText(0, t_bi(
                            f"Columns ({len(self.cfg['columns'])}/{len(self.cfg['column_order'])})",
                            f"Kolumny ({len(self.cfg['columns'])}/{len(self.cfg['column_order'])})",
                        ))
                    elif kind == "col_item":
                        if sub in col_map:
                            it.setText(0, col_map[sub])
                        it.setCheckState(0, Qt.Checked if sub in active_cols else Qt.Unchecked)
                    elif kind == "folder" and sub == "charts":
                        pos_lbl = _report_opt_label(self.cfg["charts_position"])
                        it.setText(0, t_bi(
                            f"Charts ({en_charts}/{len(self.cfg['chart_order'])}) — {pos_lbl}",
                            f"Wykresy ({en_charts}/{len(self.cfg['chart_order'])}) — {pos_lbl}",
                        ))
                    elif kind == "chart" and sub in self.cfg["charts"]:
                        ci = self.cfg["charts"][sub]
                        pl_short = t_bi(", new page", ", nowa str.") if ci["placement"] == "Nowa strona" else (
                            t_bi(", new row", ", nowy wiersz") if ci["placement"] == "Nowy wiersz" else ""
                        )
                        it.setText(0, f"{ci['label']} [{ci['width_pct']}%×{ci['height_px']}px{pl_short}]")
                        it.setCheckState(0, Qt.Checked if ci["enabled"] else Qt.Unchecked)
                    elif kind == "prop_sources":
                        it.setText(0, t_bi(
                            f"Measurements ({_report_opt_label(self.cfg['source_mode'])})",
                            f"Pomiary ({_report_opt_label(self.cfg['source_mode'])})",
                        ))
                    elif kind == "prop_group":
                        it.setText(0, t_bi(
                            f"Grouping ({_report_opt_label(self.cfg['group_by'])}{ov_ch_tag})",
                            f"Grupowanie ({_report_opt_label(self.cfg['group_by'])}{ov_ch_tag})",
                        ))
                    elif kind == "prop_sort":
                        it.setText(0, t_bi(
                            f"Sorting ({sort_col_lbl} {sort_dir_lbl})",
                            f"Sortowanie ({sort_col_lbl} {sort_dir_lbl})",
                        ))
                    elif kind == "prop_filter":
                        it.setText(0, t_bi(
                            f"Filtering ({_report_opt_label(self.cfg['filter_qa'])})",
                            f"Filtrowanie ({_report_opt_label(self.cfg['filter_qa'])})",
                        ))
                    elif kind == "custom_block" and isinstance(sub, int) and 0 <= sub < len(self.cfg["custom_blocks"]):
                        b_title = self.cfg["custom_blocks"][sub].get("heading") or t_bi(f"Block #{sub + 1}", f"Blok #{sub + 1}")
                        it.setText(0, f"✎ {b_title}")
                for i in range(it.childCount()):
                    walk(it.child(i))

            for i in range(self.tree.topLevelItemCount()):
                walk(self.tree.topLevelItem(i))
        finally:
            self.tree.blockSignals(False)
            self._rebuilding_tree = False

    def _rebuild_tree(self, select_key: Optional[tuple] = None):
        if self._rebuilding_tree:
            return
        self._rebuilding_tree = True
        if select_key is None and self.tree.currentItem() is not None:
            select_key = self.tree.currentItem().data(0, Qt.UserRole)

        self.tree.blockSignals(True)
        try:
            self.tree.clear()
            col_map = _report_col_map()
            pm_tag = t_bi(" [1/page]", " [1/str.]") if self.cfg.get("per_measurement_pages") else ""
            ov_ch_tag = t_bi(", +overview", ", +zbiorcze") if self.cfg.get("include_overview_charts") else ""
            root_item = self._add_tree_node(
                None,
                t_bi(f"Report — {self.cfg['title']}{pm_tag}", f"Raport — {self.cfg['title']}{pm_tag}"),
                ("report", None),
            )
            root_item.setExpanded(True)

            s_sum = self.cfg["sections"]["summary"]
            self._add_tree_node(
                root_item, s_sum["label"], ("section", "summary"), checkable=True, checked=s_sum["enabled"]
            )

            s_tbl = self.cfg["sections"]["table"]
            tbl_item = self._add_tree_node(
                root_item, s_tbl["label"], ("section", "table"), checkable=True, checked=s_tbl["enabled"]
            )
            tbl_item.setExpanded(True)

            src_folder = self._add_tree_node(tbl_item, t_bi("Sources", "Źródła"), ("folder", "sources"))
            self._add_tree_node(
                src_folder,
                t_bi(
                    f"Measurements ({_report_opt_label(self.cfg['source_mode'])})",
                    f"Pomiary ({_report_opt_label(self.cfg['source_mode'])})",
                ),
                ("prop_sources", None),
            )

            col_folder = self._add_tree_node(
                tbl_item,
                t_bi(
                    f"Columns ({len(self.cfg['columns'])}/{len(self.cfg['column_order'])})",
                    f"Kolumny ({len(self.cfg['columns'])}/{len(self.cfg['column_order'])})",
                ),
                ("folder", "columns"),
            )
            active_cols = set(self.cfg["columns"])
            for ck in self.cfg["column_order"]:
                if ck in col_map:
                    self._add_tree_node(col_folder, col_map[ck], ("col_item", ck), checkable=True, checked=(ck in active_cols))

            self._add_tree_node(
                tbl_item,
                t_bi(
                    f"Grouping ({_report_opt_label(self.cfg['group_by'])}{ov_ch_tag})",
                    f"Grupowanie ({_report_opt_label(self.cfg['group_by'])}{ov_ch_tag})",
                ),
                ("prop_group", None),
            )
            sort_dir_lbl = "↑" if self.cfg.get("sort_asc", True) else "↓"
            sort_col_lbl = col_map.get(self.cfg.get("sort_by", "index"), self.cfg.get("sort_by", "index"))
            self._add_tree_node(
                tbl_item,
                t_bi(f"Sorting ({sort_col_lbl} {sort_dir_lbl})", f"Sortowanie ({sort_col_lbl} {sort_dir_lbl})"),
                ("prop_sort", None),
            )
            self._add_tree_node(
                tbl_item,
                t_bi(
                    f"Filtering ({_report_opt_label(self.cfg['filter_qa'])})",
                    f"Filtrowanie ({_report_opt_label(self.cfg['filter_qa'])})",
                ),
                ("prop_filter", None),
            )

            en_charts = sum(1 for ck in self.cfg["chart_order"] if self.cfg["charts"][ck]["enabled"])
            pos_lbl = _report_opt_label(self.cfg["charts_position"])
            charts_folder = self._add_tree_node(
                root_item,
                t_bi(
                    f"Charts ({en_charts}/{len(self.cfg['chart_order'])}) — {pos_lbl}",
                    f"Wykresy ({en_charts}/{len(self.cfg['chart_order'])}) — {pos_lbl}",
                ),
                ("folder", "charts"),
            )
            charts_folder.setExpanded(True)
            for ck in self.cfg["chart_order"]:
                c_info = self.cfg["charts"][ck]
                pl_short = t_bi(", new page", ", nowa str.") if c_info["placement"] == "Nowa strona" else (
                    t_bi(", new row", ", nowy wiersz") if c_info["placement"] == "Nowy wiersz" else ""
                )
                self._add_tree_node(
                    charts_folder,
                    f"{c_info['label']} [{c_info['width_pct']}%×{c_info['height_px']}px{pl_short}]",
                    ("chart", ck),
                    checkable=True,
                    checked=c_info["enabled"],
                )

            for sk in ("qa_trend", "ies"):
                s_info = self.cfg["sections"][sk]
                self._add_tree_node(
                    root_item, s_info["label"], ("section", sk), checkable=True, checked=s_info["enabled"]
                )

            for idx, blk in enumerate(self.cfg["custom_blocks"]):
                b_title = blk.get("heading") or t_bi(f"Block #{idx + 1}", f"Blok #{idx + 1}")
                self._add_tree_node(root_item, f"✎ {b_title}", ("custom_block", idx))

            target_item = self._find_tree_item_by_key(select_key) if select_key is not None else None
            if target_item is not None:
                self.tree.setCurrentItem(target_item)
            elif self.tree.topLevelItemCount() > 0:
                self.tree.setCurrentItem(root_item)
                select_key = ("report", None)
        finally:
            self.tree.blockSignals(False)
            self._rebuilding_tree = False

        if select_key is not None and self._active_props_widget is None:
            self._show_props_for_key(select_key)

    def _sync_active_columns_from_order(self, active_set: Set[str]):
        self.cfg["columns"] = [c for c in self.cfg["column_order"] if c in active_set]

    def _move_column(self, col_key: str, delta: int):
        order = self.cfg["column_order"]
        if col_key not in order:
            return
        i = order.index(col_key)
        j = i + delta
        if 0 <= j < len(order):
            active_set = set(self.cfg["columns"])
            order[i], order[j] = order[j], order[i]
            self._sync_active_columns_from_order(active_set)
            self._schedule_tree_rebuild(("col_item", col_key))
            self._schedule_props_refresh(("col_item", col_key))
            self._schedule_preview_refresh()

    def _move_chart(self, chart_key: str, delta: int, show_folder: bool = False):
        order = self.cfg["chart_order"]
        if chart_key not in order:
            return
        i = order.index(chart_key)
        j = i + delta
        if 0 <= j < len(order):
            order[i], order[j] = order[j], order[i]
            target_key = ("folder", "charts") if show_folder else ("chart", chart_key)
            self._schedule_tree_rebuild(("chart", chart_key) if not show_folder else target_key)
            self._schedule_props_refresh(target_key, preselect_chart=chart_key if show_folder else None)
            self._schedule_preview_refresh()

    def _move_custom_block(self, idx: int, delta: int):
        blocks = self.cfg["custom_blocks"]
        j = idx + delta
        if 0 <= idx < len(blocks) and 0 <= j < len(blocks):
            blocks[idx], blocks[j] = blocks[j], blocks[idx]
            self._schedule_tree_rebuild(("custom_block", j))
            self._schedule_props_refresh(("custom_block", j))
            self._schedule_preview_refresh()

    def _move_selected_tree_item(self, delta: int):
        items = self.tree.selectedItems()
        if not items:
            return
        key = items[0].data(0, Qt.UserRole)
        if not key:
            return
        kind, sub = key
        if kind == "col_item" and isinstance(sub, str):
            self._move_column(sub, delta)
        elif kind == "chart" and isinstance(sub, str):
            self._move_chart(sub, delta, show_folder=False)
        elif kind == "custom_block" and isinstance(sub, int):
            self._move_custom_block(sub, delta)

    def _on_tree_item_changed(self, item: QTreeWidgetItem, _col: int):
        if self._rebuilding_tree:
            return
        key = item.data(0, Qt.UserRole)
        if not key:
            return
        kind, sub = key
        checked = item.checkState(0) == Qt.Checked
        if kind == "section" and sub in self.cfg["sections"]:
            self.cfg["sections"][sub]["enabled"] = checked
            self._update_tree_in_place()
            self._schedule_props_refresh(key)
            self._schedule_preview_refresh()
        elif kind == "chart" and sub in self.cfg["charts"]:
            self.cfg["charts"][sub]["enabled"] = checked
            self._update_tree_in_place()
            self._schedule_props_refresh(key)
            self._schedule_preview_refresh()
        elif kind == "col_item":
            active_set = set(self.cfg["columns"])
            if checked:
                active_set.add(sub)
            else:
                active_set.discard(sub)
            self._sync_active_columns_from_order(active_set)
            self._update_tree_in_place()
            self._schedule_props_refresh(key)
            self._schedule_preview_refresh()

    def _on_tree_selection_changed(self):
        if self._rebuilding_tree:
            return
        items = self.tree.selectedItems()
        if not items:
            return
        key = items[0].data(0, Qt.UserRole)
        if key:
            self._schedule_props_refresh(key)

    def _apply_chart_layout_preset(self, width_pct: int, height_px: int, placement: str):
        for ck in self.cfg["chart_order"]:
            self.cfg["charts"][ck]["width_pct"] = width_pct
            self.cfg["charts"][ck]["height_px"] = height_px
            self.cfg["charts"][ck]["placement"] = placement
        self._update_tree_in_place()
        self._schedule_props_refresh(("folder", "charts"))
        self._schedule_preview_refresh()

    def _show_props_for_key(self, key: tuple, preselect_chart: Optional[str] = None):
        kind, sub = key
        panel = QWidget()
        lay = QVBoxLayout(panel)
        lay.setContentsMargins(2, 2, 2, 2)
        lay.setSpacing(6)
        lay.setAlignment(Qt.AlignTop)

        def _populate_combo(cmb: QComboBox, canonical_items: List[str], current_val: str):
            for c_val in canonical_items:
                cmb.addItem(_report_opt_label(c_val), c_val)
            idx_found = cmb.findData(current_val)
            cmb.setCurrentIndex(idx_found if idx_found >= 0 else 0)

        if kind == "report":
            self.lbl_props_header.setText(t_bi("Properties — Report", "Właściwości — Raport"))
            form = QFormLayout()
            form.setRowWrapPolicy(QFormLayout.WrapLongRows)
            form.setSpacing(5)

            chk_sync_meta = QCheckBox(t_bi("Sync header from 'Project && Metadata'", "Pobieraj nagłówek z 'Projekt i Metadane'"))
            chk_sync_meta.setChecked(bool(self.cfg.get("sync_project_metadata", True)))
            chk_sync_meta.toggled.connect(lambda v: (
                self.cfg.__setitem__("sync_project_metadata", bool(v)),
                self.sync_from_project_metadata(refresh=True) if v else None,
            ))

            ed_title = QLineEdit(self.cfg["title"])
            ed_title.textChanged.connect(lambda t: (self.cfg.__setitem__("title", t), self._update_tree_in_place(), self._schedule_preview_refresh()))
            ed_sub = QLineEdit(self.cfg["subtitle"])
            ed_sub.textChanged.connect(lambda t: (self.cfg.__setitem__("subtitle", t), self._schedule_preview_refresh()))
            ed_auth = QLineEdit(self.cfg["author"])
            ed_auth.textChanged.connect(lambda t: (self.cfg.__setitem__("author", t), self._schedule_preview_refresh()))
            ed_notes = QLineEdit(self.cfg["notes"])
            ed_notes.setPlaceholderText(t_bi("Notes / test setup description…", "Uwagi / opis stanowiska…"))
            ed_notes.textChanged.connect(lambda t: (self.cfg.__setitem__("notes", t), self._schedule_preview_refresh()))

            ed_rep_tpl = QLineEdit(self.cfg.get("report_filename_template", "%Tytuł_%DataCzas"))
            ed_rep_tpl.setToolTip(t_bi(
                "Variables: %Title, %Project, %Lampa, %Autor, %Data, %DataCzas, %Count, %Nr, %Name, %CCT, %Lux…",
                "Zmienne: %Tytuł, %Nazwa projektu, %Nazwa lampy, %Producent, %Autor, %Data, %DataCzas, %Liczba, %Nr, %Nazwa pomiaru, %CCT [K], %Lux [lx]…",
            ))
            ed_rep_tpl.textChanged.connect(lambda t: self.cfg.__setitem__("report_filename_template", t))

            ed_png_tpl = QLineEdit(self.cfg.get("chart_filename_template", "%Nr_%Nazwa pomiaru_%Wykres_%CCT [K]K"))
            ed_png_tpl.setToolTip(t_bi(
                "PNG filename template: e.g. %Nr_%Name_%Chart_%CCT K_%Lux lx",
                "Szablon nazwy plików PNG: np. %Nr_%Nazwa pomiaru_%Wykres_%CCT [K]K_%Lux [lx]lx",
            ))
            ed_png_tpl.textChanged.connect(lambda t: self.cfg.__setitem__("chart_filename_template", t))

            chk_per_meas = QCheckBox(t_bi("Separate page per measurement", "Osobna strona dla każdego pomiaru"))
            chk_per_meas.setChecked(bool(self.cfg.get("per_measurement_pages", False)))

            chk_overview = QCheckBox(t_bi("Overview page at beginning", "Strona zbiorcza na początku"))
            chk_overview.setChecked(bool(self.cfg.get("include_overview_page", True)))
            chk_overview.setEnabled(chk_per_meas.isChecked())

            chk_ov_ch = QCheckBox(t_bi("Overview charts below first table", "Zbiorcze wykresy pod pierwszą tabelą"))
            chk_ov_ch.setChecked(bool(self.cfg.get("include_overview_charts", False)))
            chk_ov_ch.setEnabled((not chk_per_meas.isChecked()) or chk_overview.isChecked())

            def _sync_pm_ov():
                pm = chk_per_meas.isChecked()
                chk_overview.setEnabled(pm)
                chk_ov_ch.setEnabled((not pm) or chk_overview.isChecked())

            def _on_pm_toggled(v: bool):
                self.cfg["per_measurement_pages"] = bool(v)
                _sync_pm_ov()
                self._update_tree_in_place()
                self._schedule_preview_refresh()

            def _on_ov_toggled(v: bool):
                self.cfg["include_overview_page"] = bool(v)
                _sync_pm_ov()
                self._schedule_preview_refresh()

            chk_per_meas.toggled.connect(_on_pm_toggled)
            chk_overview.toggled.connect(_on_ov_toggled)
            chk_ov_ch.toggled.connect(lambda v: (
                self.cfg.__setitem__("include_overview_charts", bool(v)),
                self._update_tree_in_place(),
                self._schedule_preview_refresh(),
            ))

            form.addRow(chk_sync_meta)
            form.addRow(t_bi("Title:", "Tytuł:"), ed_title)
            form.addRow(t_bi("Subtitle:", "Podtytuł:"), ed_sub)
            form.addRow(t_bi("Author:", "Autor:"), ed_auth)
            form.addRow(t_bi("Notes:", "Uwagi:"), ed_notes)
            form.addRow(t_bi("PDF/HTML name:", "Nazwa PDF/HTML:"), ed_rep_tpl)
            form.addRow(t_bi("PNG name:", "Nazwa PNG:"), ed_png_tpl)
            form.addRow(t_bi("Page mode:", "Tryb stron:"), chk_per_meas)
            form.addRow(chk_overview)
            form.addRow(chk_ov_ch)
            lay.addLayout(form)

        elif kind == "page_setup":
            self.lbl_props_header.setText(t_bi("Properties — Page Setup", "Właściwości — Ustawienia strony"))
            form = QFormLayout()
            form.setRowWrapPolicy(QFormLayout.WrapLongRows)
            cmb_ori = QComboBox()
            _populate_combo(cmb_ori, ["Pozioma (Landscape)", "Pionowa (Portrait)"], self.cfg.get("orientation", "Pozioma (Landscape)"))
            cmb_ori.currentIndexChanged.connect(lambda _i, cb=cmb_ori: (self.cfg.__setitem__("orientation", cb.currentData()), self._schedule_preview_refresh()))

            sp_mar = QSpinBox()
            sp_mar.setRange(5, 40)
            sp_mar.setSuffix(" mm")
            sp_mar.setValue(int(self.cfg.get("margins_mm", 12)))
            sp_mar.valueChanged.connect(lambda v: (self.cfg.__setitem__("margins_mm", int(v)), self._schedule_preview_refresh()))

            chk_foot = QCheckBox(t_bi("Footer with date and page number", "Stopka z datą i numerem strony"))
            chk_foot.setChecked(bool(self.cfg.get("include_footer", True)))
            chk_foot.toggled.connect(lambda v: (self.cfg.__setitem__("include_footer", bool(v)), self._schedule_preview_refresh()))

            chk_pm = QCheckBox(t_bi("Start each measurement on new page", "Każdy pomiar od nowej strony"))
            chk_pm.setChecked(bool(self.cfg.get("per_measurement_pages", False)))
            chk_ov = QCheckBox(t_bi("Keep overview page at beginning", "Zachowaj stronę zbiorczą na początku"))
            chk_ov.setChecked(bool(self.cfg.get("include_overview_page", True)))
            chk_ov.setEnabled(chk_pm.isChecked())

            def _on_ps_pm(v: bool):
                self.cfg["per_measurement_pages"] = bool(v)
                chk_ov.setEnabled(bool(v))
                self._update_tree_in_place()
                self._schedule_preview_refresh()

            chk_pm.toggled.connect(_on_ps_pm)
            chk_ov.toggled.connect(lambda v: (self.cfg.__setitem__("include_overview_page", bool(v)), self._schedule_preview_refresh()))

            form.addRow(t_bi("Orientation:", "Orientacja:"), cmb_ori)
            form.addRow(t_bi("Margins:", "Marginesy:"), sp_mar)
            form.addRow(chk_foot)
            form.addRow(t_bi("Pagination:", "Podział:"), chk_pm)
            form.addRow(chk_ov)
            lay.addLayout(form)

        elif kind == "section":
            s_info = self.cfg["sections"][sub]
            self.lbl_props_header.setText(t_bi(f"Properties — {s_info['label']}", f"Właściwości — {s_info['label']}"))
            form = QFormLayout()
            form.setRowWrapPolicy(QFormLayout.WrapLongRows)
            chk_en = QCheckBox(t_bi("Include section in report", "Uwzględnij sekcję w raporcie"))
            chk_en.setChecked(bool(s_info["enabled"]))
            chk_en.toggled.connect(lambda v, s=sub: (
                self.cfg["sections"][s].__setitem__("enabled", bool(v)),
                self._update_tree_in_place(),
                self._schedule_preview_refresh(),
            ))
            ed_lbl = QLineEdit(s_info["label"])
            ed_lbl.textChanged.connect(lambda t, s=sub: (
                self.cfg["sections"][s].__setitem__("label", t),
                self._update_tree_in_place(),
                self._schedule_preview_refresh(),
            ))
            form.addRow(chk_en)
            form.addRow(t_bi("Heading:", "Nagłówek:"), ed_lbl)
            lay.addLayout(form)

        elif kind == "folder" and sub == "charts":
            self.lbl_props_header.setText(t_bi("Properties — Charts", "Właściwości — Wykresy"))
            form = QFormLayout()
            form.setRowWrapPolicy(QFormLayout.WrapLongRows)
            cmb_pos = QComboBox()
            _populate_combo(cmb_pos, ["Pod tabelą", "Nad tabelą", "Osobna strona po tabeli"], self.cfg.get("charts_position", "Pod tabelą"))
            cmb_pos.currentIndexChanged.connect(lambda _i, cb=cmb_pos: (
                self.cfg.__setitem__("charts_position", cb.currentData()),
                self._update_tree_in_place(),
                self._schedule_preview_refresh(),
            ))
            form.addRow(t_bi("Position:", "Położenie:"), cmb_pos)
            lay.addLayout(form)

            pr_row = QHBoxLayout()
            pr_row.setSpacing(4)
            btn_2x2 = QPushButton("2×2 (50%)")
            btn_2x2.clicked.connect(lambda: self._apply_chart_layout_preset(50, 230, "Obok poprzedniego"))
            btn_full = QPushButton("100%")
            btn_full.clicked.connect(lambda: self._apply_chart_layout_preset(100, 280, "Nowy wiersz"))
            btn_cmp = QPushButton(t_bi("Compact", "Kompakt"))
            btn_cmp.clicked.connect(lambda: self._apply_chart_layout_preset(50, 175, "Obok poprzedniego"))
            pr_row.addWidget(btn_2x2)
            pr_row.addWidget(btn_full)
            pr_row.addWidget(btn_cmp)
            lay.addLayout(pr_row)

            lst_ch = QListWidget()
            lst_ch.setMinimumHeight(105)
            lst_ch.setMaximumHeight(135)
            sel_row = 0
            for idx_c, ck in enumerate(self.cfg["chart_order"]):
                c_info = self.cfg["charts"][ck]
                it = QListWidgetItem(f"{c_info['label']} ({c_info['width_pct']}%×{c_info['height_px']}px)")
                it.setData(Qt.UserRole, ck)
                it.setFlags(it.flags() | Qt.ItemIsUserCheckable)
                it.setCheckState(Qt.Checked if c_info["enabled"] else Qt.Unchecked)
                lst_ch.addItem(it)
                if preselect_chart == ck:
                    sel_row = idx_c
            if lst_ch.count() > 0:
                lst_ch.setCurrentRow(sel_row)

            def _on_ch_item_changed(it: QListWidgetItem):
                ck = it.data(Qt.UserRole)
                if ck in self.cfg["charts"]:
                    self.cfg["charts"][ck]["enabled"] = (it.checkState() == Qt.Checked)
                    self._update_tree_in_place()
                    self._schedule_preview_refresh()

            lst_ch.itemChanged.connect(_on_ch_item_changed)
            lay.addWidget(lst_ch)

            ch_mv_row = QHBoxLayout()
            btn_ch_up = QPushButton("▲")
            btn_ch_dn = QPushButton("▼")
            btn_ch_edit = QPushButton(t_bi("⚙ Edit", "⚙ Edytuj"))

            def _mv_ch(delta: int):
                it = lst_ch.currentItem()
                if it is not None:
                    self._move_chart(it.data(Qt.UserRole), delta, show_folder=True)

            def _edit_ch():
                it = lst_ch.currentItem()
                if it is not None:
                    ck = it.data(Qt.UserRole)
                    self._schedule_tree_rebuild(("chart", ck))
                    self._schedule_props_refresh(("chart", ck))

            btn_ch_up.clicked.connect(lambda: _mv_ch(-1))
            btn_ch_dn.clicked.connect(lambda: _mv_ch(1))
            btn_ch_edit.clicked.connect(_edit_ch)
            ch_mv_row.addWidget(btn_ch_up)
            ch_mv_row.addWidget(btn_ch_dn)
            ch_mv_row.addWidget(btn_ch_edit)
            lay.addLayout(ch_mv_row)

        elif kind == "chart" and sub in self.cfg["charts"]:
            c_info = self.cfg["charts"][sub]
            self.lbl_props_header.setText(t_bi(f"Chart — {c_info['label']}", f"Wykres — {c_info['label']}"))
            form = QFormLayout()
            form.setRowWrapPolicy(QFormLayout.WrapLongRows)

            chk_en = QCheckBox(t_bi("Include this chart in report", "Generuj ten wykres w raporcie"))
            chk_en.setChecked(bool(c_info["enabled"]))
            chk_en.toggled.connect(lambda v, ck=sub: (
                self.cfg["charts"][ck].__setitem__("enabled", bool(v)),
                self._update_tree_in_place(),
                self._schedule_preview_refresh(),
            ))

            ed_lbl = QLineEdit(c_info["label"])
            ed_lbl.textChanged.connect(lambda t, ck=sub: (
                self.cfg["charts"][ck].__setitem__("label", t),
                self._update_tree_in_place(),
                self._schedule_preview_refresh(),
            ))

            sp_w = QSpinBox()
            sp_w.setRange(25, 100)
            sp_w.setSingleStep(5)
            sp_w.setSuffix(" %")
            sp_w.setValue(int(c_info.get("width_pct", 50)))
            sp_w.valueChanged.connect(lambda v, ck=sub: (
                self.cfg["charts"][ck].__setitem__("width_pct", int(v)),
                self._update_tree_in_place(),
                self._schedule_preview_refresh(),
            ))

            w_quick = QHBoxLayout()
            w_quick.setSpacing(3)
            for pct in (33, 50, 66, 100):
                b = QPushButton(f"{pct}%")
                b.setFixedHeight(22)
                b.setStyleSheet("padding: 1px 5px; font-size: 11px;")
                b.clicked.connect(lambda _c=False, p=pct, s=sp_w: s.setValue(p))
                w_quick.addWidget(b)

            sp_h = QSpinBox()
            sp_h.setRange(120, 650)
            sp_h.setSingleStep(10)
            sp_h.setSuffix(" px")
            sp_h.setValue(int(c_info.get("height_px", 230)))
            sp_h.valueChanged.connect(lambda v, ck=sub: (
                self.cfg["charts"][ck].__setitem__("height_px", int(v)),
                self._update_tree_in_place(),
                self._schedule_preview_refresh(),
            ))

            cmb_pl = QComboBox()
            _populate_combo(cmb_pl, ["Obok poprzedniego", "Nowy wiersz", "Nowa strona"], c_info.get("placement", "Obok poprzedniego"))
            cmb_pl.currentIndexChanged.connect(lambda _i, cb=cmb_pl, ck=sub: (
                self.cfg["charts"][ck].__setitem__("placement", cb.currentData()),
                self._update_tree_in_place(),
                self._schedule_preview_refresh(),
            ))

            cmb_al = QComboBox()
            _populate_combo(cmb_al, ["Lewo", "Środek", "Prawo"], c_info.get("align", "Środek"))
            cmb_al.currentIndexChanged.connect(lambda _i, cb=cmb_al, ck=sub: (
                self.cfg["charts"][ck].__setitem__("align", cb.currentData()),
                self._schedule_preview_refresh(),
            ))

            form.addRow(chk_en)
            form.addRow(t_bi("Heading:", "Nagłówek:"), ed_lbl)
            form.addRow(t_bi("Width:", "Szerokość:"), sp_w)
            form.addRow(t_bi("Quick width:", "Szybka szer.:"), w_quick)
            form.addRow(t_bi("Height:", "Wysokość:"), sp_h)
            form.addRow(t_bi("Layout:", "Układ:"), cmb_pl)
            form.addRow(t_bi("Alignment:", "Wyrównanie:"), cmb_al)
            lay.addLayout(form)

            ord_row = QHBoxLayout()
            btn_up = QPushButton(t_bi("▲ Up", "▲ Wyżej"))
            btn_dn = QPushButton(t_bi("▼ Down", "▼ Niżej"))
            btn_one_png = QPushButton("PNG…")
            btn_up.clicked.connect(lambda _c=False, ck=sub: self._move_chart(ck, -1, show_folder=False))
            btn_dn.clicked.connect(lambda _c=False, ck=sub: self._move_chart(ck, 1, show_folder=False))
            btn_one_png.clicked.connect(lambda _c=False, ck=sub: self.export_charts_png(only_chart_key=ck))
            ord_row.addWidget(btn_up)
            ord_row.addWidget(btn_dn)
            ord_row.addWidget(btn_one_png)
            lay.addLayout(ord_row)

        elif kind == "prop_sources" or (kind == "folder" and sub == "sources"):
            self.lbl_props_header.setText(t_bi("Properties — Data Sources", "Właściwości — Źródła danych"))
            form = QFormLayout()
            form.setRowWrapPolicy(QFormLayout.WrapLongRows)
            cmb_src = QComboBox()
            _populate_combo(
                cmb_src,
                ["Widoczne w Measurement Managerze", "Wszystkie pomiary w sesji", "Tylko aktywny pomiar"],
                self.cfg.get("source_mode", "Widoczne w Measurement Managerze"),
            )
            cmb_src.currentIndexChanged.connect(lambda _i, cb=cmb_src: (
                self.cfg.__setitem__("source_mode", cb.currentData()),
                self._update_tree_in_place(),
                self._schedule_preview_refresh(),
            ))
            form.addRow(t_bi("Scope:", "Zakres:"), cmb_src)
            lay.addLayout(form)

        elif kind in ("folder", "col_item"):
            self.lbl_props_header.setText(t_bi("Properties — Columns & Order", "Właściwości — Kolumny i kolejność"))
            col_map = _report_col_map()
            active = set(self.cfg["columns"])

            lst_cols = QListWidget()
            lst_cols.setMinimumHeight(180)
            target_row = 0
            for idx_c, ck in enumerate(self.cfg["column_order"]):
                if ck not in col_map:
                    continue
                it = QListWidgetItem(col_map[ck])
                it.setData(Qt.UserRole, ck)
                it.setFlags(it.flags() | Qt.ItemIsUserCheckable)
                it.setCheckState(Qt.Checked if ck in active else Qt.Unchecked)
                lst_cols.addItem(it)
                if kind == "col_item" and ck == sub:
                    target_row = idx_c
            if lst_cols.count() > 0:
                lst_cols.setCurrentRow(target_row)

            def _on_col_list_changed(it: QListWidgetItem):
                ck = it.data(Qt.UserRole)
                cur_active = set(self.cfg["columns"])
                if it.checkState() == Qt.Checked:
                    cur_active.add(ck)
                else:
                    cur_active.discard(ck)
                self._sync_active_columns_from_order(cur_active)
                self._update_tree_in_place()
                self._schedule_preview_refresh()

            lst_cols.itemChanged.connect(_on_col_list_changed)
            lay.addWidget(lst_cols)

            c_btns = QHBoxLayout()
            btn_c_up = QPushButton("▲")
            btn_c_dn = QPushButton("▼")
            btn_c_all = QPushButton(t_bi("All", "Wszystkie"))
            btn_c_rst = QPushButton("Reset")

            def _mv_col_list(delta: int):
                it = lst_cols.currentItem()
                if it is not None:
                    self._move_column(it.data(Qt.UserRole), delta)

            def _sel_all_cols():
                self.cfg["columns"] = list(self.cfg["column_order"])
                self._update_tree_in_place()
                self._schedule_props_refresh(("folder", "columns"))
                self._schedule_preview_refresh()

            def _reset_col_order():
                active_now = set(self.cfg["columns"])
                self.cfg["column_order"] = [k for k, _ in REPORT_AVAILABLE_COLUMNS]
                self._sync_active_columns_from_order(active_now)
                self._schedule_tree_rebuild(("folder", "columns"))
                self._schedule_props_refresh(("folder", "columns"))
                self._schedule_preview_refresh()

            btn_c_up.clicked.connect(lambda: _mv_col_list(-1))
            btn_c_dn.clicked.connect(lambda: _mv_col_list(1))
            btn_c_all.clicked.connect(_sel_all_cols)
            btn_c_rst.clicked.connect(_reset_col_order)
            c_btns.addWidget(btn_c_up)
            c_btns.addWidget(btn_c_dn)
            c_btns.addWidget(btn_c_all)
            c_btns.addWidget(btn_c_rst)
            lay.addLayout(c_btns)

        elif kind == "prop_group":
            self.lbl_props_header.setText(t_bi("Properties — Grouping & Pagination", "Właściwości — Grupowanie i podział"))
            form = QFormLayout()
            form.setRowWrapPolicy(QFormLayout.WrapLongRows)
            cmb_grp = QComboBox()
            _populate_combo(
                cmb_grp,
                ["Brak", "Pomiar", "Typ danych (CIE / TM-30 / CRI / SPD)", "Status QA (PASS / FAIL)", "Źródło pomiaru"],
                self.cfg.get("group_by", "Brak"),
            )
            cmb_grp.currentIndexChanged.connect(lambda _i, cb=cmb_grp: (
                self.cfg.__setitem__("group_by", cb.currentData()),
                self._update_tree_in_place(),
                self._schedule_preview_refresh(),
            ))

            chk_pm = QCheckBox(t_bi("Separate page per measurement", "Osobna strona dla każdego pomiaru"))
            chk_pm.setChecked(bool(self.cfg.get("per_measurement_pages", False)))
            chk_ov = QCheckBox(t_bi("Include overview page at beginning", "Dołącz stronę zbiorczą na początku"))
            chk_ov.setChecked(bool(self.cfg.get("include_overview_page", True)))
            chk_ov.setEnabled(chk_pm.isChecked())

            chk_ov_charts = QCheckBox(t_bi("Generate overview charts below first table", "Generuj zbiorcze wykresy pod pierwszą tabelą"))
            chk_ov_charts.setChecked(bool(self.cfg.get("include_overview_charts", False)))
            chk_ov_charts.setEnabled((not chk_pm.isChecked()) or chk_ov.isChecked())
            chk_ov_charts.setToolTip(t_bi(
                "Adds combined overview charts of all measurements below the first summary table "
                "even when using per-measurement pages or grouping by measurement/data type.",
                "Dodaje zbiorcze wykresy wszystkich pomiarów pod pierwszą (zbiorczą) tabelą "
                "również przy osobnych stronach per pomiar lub grupowaniu wg pomiaru/typu danych.",
            ))

            def _sync_grp_ov():
                pm = chk_pm.isChecked()
                chk_ov.setEnabled(pm)
                chk_ov_charts.setEnabled((not pm) or chk_ov.isChecked())

            def _on_grp_pm(v: bool):
                self.cfg["per_measurement_pages"] = bool(v)
                _sync_grp_ov()
                self._update_tree_in_place()
                self._schedule_preview_refresh()

            def _on_grp_ov(v: bool):
                self.cfg["include_overview_page"] = bool(v)
                _sync_grp_ov()
                self._schedule_preview_refresh()

            def _on_grp_ov_ch(v: bool):
                self.cfg["include_overview_charts"] = bool(v)
                self._update_tree_in_place()
                self._schedule_preview_refresh()

            chk_pm.toggled.connect(_on_grp_pm)
            chk_ov.toggled.connect(_on_grp_ov)
            chk_ov_charts.toggled.connect(_on_grp_ov_ch)

            form.addRow(t_bi("Group by:", "Grupuj wg:"), cmb_grp)
            form.addRow(t_bi("Pages:", "Strony:"), chk_pm)
            form.addRow(chk_ov)
            form.addRow(chk_ov_charts)
            lay.addLayout(form)

        elif kind == "prop_sort":
            self.lbl_props_header.setText(t_bi("Properties — Sorting", "Właściwości — Sortowanie"))
            form = QFormLayout()
            form.setRowWrapPolicy(QFormLayout.WrapLongRows)
            cmb_s = QComboBox()
            col_map = _report_col_map()
            for ck, _ in REPORT_AVAILABLE_COLUMNS:
                cmb_s.addItem(col_map[ck], ck)
            cur_idx = cmb_s.findData(self.cfg.get("sort_by", "index"))
            if cur_idx >= 0:
                cmb_s.setCurrentIndex(cur_idx)
            cmb_s.currentIndexChanged.connect(lambda _i, cb=cmb_s: (
                self.cfg.__setitem__("sort_by", cb.currentData()),
                self._update_tree_in_place(),
                self._schedule_preview_refresh(),
            ))
            chk_asc = QCheckBox(t_bi("Ascending (A–Z / 0–9)", "Rosnąco (A–Z / 0–9)"))
            chk_asc.setChecked(bool(self.cfg.get("sort_asc", True)))
            chk_asc.toggled.connect(lambda v: (
                self.cfg.__setitem__("sort_asc", bool(v)),
                self._update_tree_in_place(),
                self._schedule_preview_refresh(),
            ))
            form.addRow(t_bi("Column:", "Kolumna:"), cmb_s)
            form.addRow(chk_asc)
            lay.addLayout(form)

        elif kind == "prop_filter":
            self.lbl_props_header.setText(t_bi("Properties — Filtering", "Właściwości — Filtrowanie"))
            form = QFormLayout()
            form.setRowWrapPolicy(QFormLayout.WrapLongRows)
            cmb_qa = QComboBox()
            _populate_combo(cmb_qa, ["Wszystkie", "Tylko PASS", "Tylko FAIL"], self.cfg.get("filter_qa", "Wszystkie"))
            cmb_qa.currentIndexChanged.connect(lambda _i, cb=cmb_qa: (
                self.cfg.__setitem__("filter_qa", cb.currentData()),
                self._update_tree_in_place(),
                self._schedule_preview_refresh(),
            ))

            sp_lux = QDoubleSpinBox()
            sp_lux.setRange(0.0, 10000000.0)
            sp_lux.setDecimals(1)
            sp_lux.setValue(float(self.cfg.get("min_lux", 0.0)))
            sp_lux.valueChanged.connect(lambda v: (self.cfg.__setitem__("min_lux", float(v)), self._schedule_preview_refresh()))

            ed_flt = QLineEdit(self.cfg.get("name_contains", ""))
            ed_flt.setPlaceholderText(t_bi("Name contains…", "Fragment nazwy…"))
            ed_flt.textChanged.connect(lambda t: (self.cfg.__setitem__("name_contains", t), self._schedule_preview_refresh()))

            form.addRow(t_bi("QA Status:", "Status QA:"), cmb_qa)
            form.addRow(t_bi("Min. Lux:", "Min. Lux:"), sp_lux)
            form.addRow(t_bi("Name:", "Nazwa:"), ed_flt)
            lay.addLayout(form)

        elif kind == "custom_block" and isinstance(sub, int) and 0 <= sub < len(self.cfg["custom_blocks"]):
            blk = self.cfg["custom_blocks"][sub]
            self.lbl_props_header.setText(t_bi("Properties — Custom Block", "Właściwości — Własny blok"))
            form = QFormLayout()
            form.setRowWrapPolicy(QFormLayout.WrapLongRows)
            ed_h = QLineEdit(blk.get("heading", ""))
            ed_h.textChanged.connect(lambda t, idx=sub: (
                self.cfg["custom_blocks"][idx].__setitem__("heading", t),
                self._update_tree_in_place(),
                self._schedule_preview_refresh(),
            ))
            ed_body = QLineEdit(blk.get("text", ""))
            ed_body.textChanged.connect(lambda t, idx=sub: (
                self.cfg["custom_blocks"][idx].__setitem__("text", t),
                self._schedule_preview_refresh(),
            ))
            chk_pb = QCheckBox(t_bi("Start on new page", "Zacznij od nowej strony"))
            chk_pb.setChecked(bool(blk.get("page_break_before", False)))
            chk_pb.toggled.connect(lambda v, idx=sub: (
                self.cfg["custom_blocks"][idx].__setitem__("page_break_before", bool(v)),
                self._schedule_preview_refresh(),
            ))
            form.addRow(t_bi("Heading:", "Nagłówek:"), ed_h)
            form.addRow(t_bi("Content:", "Treść:"), ed_body)
            form.addRow(chk_pb)
            lay.addLayout(form)

        lay.addStretch()
        self._set_props_content(panel)

    def open_preview_window(self):
        if self._preview_window is None:
            self._preview_window = ReportPreviewWindow(self)
        else:
            self._preview_window.retranslate_ui()
        self.refresh_preview()
        self._preview_window.show()
        self._preview_window.raise_()
        self._preview_window.activateWindow()

    def refresh_preview(self):
        if self._refreshing_preview:
            self._pending_preview = True
            return
        self._refreshing_preview = True
        try:
            if hasattr(self.studio, "flush_dirty_charts"):
                self.studio.flush_dirty_charts(sync=True)
            rows_data = self._filtered_measurements()
            pages = self._build_report_pages(rows_data, for_preview=True)
            self._last_preview_pages = pages
            if self._preview_window is not None:
                self._preview_window.set_pages(pages)
        except Exception as exc:
            if self._preview_window is not None:
                self._preview_window.browser.setPlainText(t_bi(f"Report preview error: {exc}", f"Błąd podglądu raportu: {exc}"))
        finally:
            self._refreshing_preview = False
            if self._pending_preview:
                self._pending_preview = False
                self._schedule_preview_refresh()

    def _on_add_custom_block(self):
        n = len(self.cfg["custom_blocks"]) + 1
        self.cfg["custom_blocks"].append({
            "heading": t_bi(f"Notes / Comment #{n}", f"Uwagi / Notatka #{n}"),
            "text": t_bi("Enter custom block text in Properties below.", "Wpisz treść własnego bloku we Właściwościach poniżej."),
            "page_break_before": False,
        })
        idx = len(self.cfg["custom_blocks"]) - 1
        self._schedule_tree_rebuild(("custom_block", idx))
        self._schedule_props_refresh(("custom_block", idx))
        self._schedule_preview_refresh()

    def _on_delete_custom_block(self):
        items = self.tree.selectedItems()
        if not items:
            return
        key = items[0].data(0, Qt.UserRole)
        if key and key[0] == "custom_block" and isinstance(key[1], int):
            idx = key[1]
            if 0 <= idx < len(self.cfg["custom_blocks"]):
                self.cfg["custom_blocks"].pop(idx)
                self._schedule_tree_rebuild(("report", None))
                self._schedule_props_refresh(("report", None))
                self._schedule_preview_refresh()

    def _on_more_menu(self):
        menu = QMenu(self)
        act_sync = QAction(t_bi("Sync header from 'Project && Metadata'", "Synchronizuj nagłówek z 'Projekt i Metadane'"), self)
        act_sync.triggered.connect(lambda: self.sync_from_project_metadata(refresh=True, force=True))
        act_save = QAction(t_bi("Save report template…", "Zapisz szablon raportu…"), self)
        act_save.triggered.connect(self._save_template_dialog)
        act_load = QAction(t_bi("Load report template…", "Wczytaj szablon raportu…"), self)
        act_load.triggered.connect(self._load_template_dialog)
        menu.addAction(act_sync)
        menu.addSeparator()
        menu.addAction(act_save)
        menu.addAction(act_load)
        menu.exec(self.btn_more.mapToGlobal(self.btn_more.rect().bottomLeft()))

    def _save_template_dialog(self):
        path, _ = QFileDialog.getSaveFileName(
            self,
            t_bi("Save Report Template", "Zapisz szablon raportu"),
            str(self._template_path()),
            t_bi("JSON Files (*.json)", "Pliki JSON (*.json)"),
        )
        if path:
            try:
                self._save_template_to_path(path)
            except OSError as exc:
                self.studio._show_save_error(self, t_bi("Save Report Template", "Zapisz szablon raportu"), path, exc)
                return
            self.studio.status_bar.showMessage(t_bi(f"Saved report template: {path}", f"Zapisano szablon raportu: {path}"))

    def _load_template_dialog(self):
        path, _ = QFileDialog.getOpenFileName(
            self,
            t_bi("Load Report Template", "Wczytaj szablon raportu"),
            str(self._template_path().parent),
            t_bi("JSON Files (*.json)", "Pliki JSON (*.json)"),
        )
        if path:
            try:
                self._load_template_from_path(path)
                self.studio.status_bar.showMessage(t_bi(f"Loaded report template: {path}", f"Wczytano szablon raportu: {path}"))
            except Exception as exc:
                QMessageBox.critical(self, t_bi("Template Error", "Błąd szablonu"), str(exc))

    def _filtered_measurements(self) -> List[MeasurementResult]:
        mode = self.cfg.get("source_mode", "Widoczne w Measurement Managerze")
        if mode == "Wszystkie pomiary w sesji":
            base = list(self.studio.measurements)
        elif mode == "Tylko aktywny pomiar":
            base = [self.studio.current_result] if self.studio.current_result is not None else []
        else:
            base = list(self.studio._visible_measurements())

        f_qa = self.cfg.get("filter_qa", "Wszystkie")
        min_lux = float(self.cfg.get("min_lux", 0.0))
        q_sub = (self.cfg.get("name_contains") or "").strip().lower()

        out: List[MeasurementResult] = []
        for m in base:
            if f_qa == "Tylko PASS" and m.qa_pass is not True:
                continue
            if f_qa == "Tylko FAIL" and m.qa_pass is not False:
                continue
            if m.lux < min_lux:
                continue
            if q_sub and q_sub not in (m.name or "").lower():
                continue
            out.append(m)

        s_key = self.cfg.get("sort_by", "index")
        rev = not bool(self.cfg.get("sort_asc", True))

        def sort_val(m: MeasurementResult):
            if s_key == "name":
                return (m.name or "").lower()
            if s_key == "cct":
                return m.cct
            if s_key == "lux":
                return m.lux
            if s_key == "irradiance_ee":
                return m.irradiance_mw_m2
            if s_key == "y_ratio":
                yv = self.studio._compute_y_ratio_vs_baseline(m)
                return yv if yv is not None else -1.0
            if s_key == "ra":
                return m.ra if m.ra is not None else -999.0
            if s_key == "r9":
                return m.cri_samples.get(9, -999.0)
            if s_key == "tlci":
                return m.tlci if m.tlci is not None else -999.0
            if s_key == "elapsed_s":
                return m.elapsed_s
            return m.index

        out.sort(key=sort_val, reverse=rev)
        return out

    def _enabled_charts_in_order(self) -> List[str]:
        return [ck for ck in self.cfg["chart_order"] if self.cfg["charts"].get(ck, {}).get("enabled", False)]

    def _chart_figsize_for_cfg(self, ck: str) -> Tuple[float, float]:
        c_info = self.cfg["charts"][ck]
        is_land = "Landscape" in self.cfg.get("orientation", "Pozioma (Landscape)")
        base_w_in = 10.6 if is_land else 7.4
        w_in = max(3.6, base_w_in * (float(c_info.get("width_pct", 50)) / 100.0))
        h_in = max(2.0, float(c_info.get("height_px", 230)) / 82.0)
        return (w_in, h_in)

    @staticmethod
    def _fig_to_base64_png(fig: Figure) -> str:
        buf = io.BytesIO()
        fig.savefig(buf, format="png", dpi=130, facecolor=fig.get_facecolor())
        buf.seek(0)
        return base64.b64encode(buf.read()).decode("ascii")

    def _cell_value_for_col(self, m: MeasurementResult, ck: str) -> str:
        if ck == "index":
            return str(m.index)
        if ck == "name":
            return m.name
        if ck == "color":
            return self.studio._measurement_color(m)
        if ck == "timestamp":
            return m.timestamp.split(" ")[1] if " " in m.timestamp else m.timestamp
        if ck == "elapsed_s":
            return f"{m.elapsed_s:.1f}"
        if ck == "qa":
            return qa_label(m, "—")
        if ck == "cct":
            return f"{m.cct:.0f}"
        if ck == "cie_xy":
            return f"{m.cie_x:.4f}, {m.cie_y:.4f}"
        if ck == "cci":
            return m.cci_text
        if ck == "duv":
            return f"{m.duv:+.4f}"
        if ck == "lux":
            return _fmt_lux(m.lux)
        if ck == "irradiance_ee":
            return f"{m.irradiance_mw_m2:.1f}"
        if ck == "y_ratio":
            yr = self.studio._compute_y_ratio_vs_baseline(m)
            return _fmt_opt(yr, ".4f") if yr is not None else ("1.0000" if (self.studio.baseline_result is not None and m.index == self.studio.baseline_result.index) else "—")
        if ck == "ppfd":
            return f"{m.ppfd:.1f}"
        if ck == "mel_edi":
            return f"{m.melanopic_edi_lx:.1f}"
        if ck == "ra":
            return _fmt_opt(m.ra, ".1f")
        if ck == "r9":
            return _fmt_opt(m.cri_samples.get(9), ".1f")
        if ck == "tlci":
            return _fmt_opt(m.tlci, ".1f")
        if ck == "ssi":
            return f"{_fmt_opt(m.ssit, '.0f')} / {_fmt_opt(m.ssid, '.0f')}"
        if ck == "tm30":
            return f"{_fmt_opt(m.tm30_rf, '.1f')} / {_fmt_opt(m.tm30_rg, '.0f')}"
        if ck == "wl":
            return f"{m.peak_wl:.0f} / {m.dominant_wl:.0f}"
        return ""

    @staticmethod
    def _truncate_text_for_width(text: str, max_width_in: float, fontsize_pt: float) -> str:
        """Skraca tekst z wielokropkiem, aby nie wychodził poza szerokość komórki/pola [in]."""
        s = str(text or "")
        if not s:
            return ""
        avg_char_in = max(0.015, (fontsize_pt * 0.57) / 72.0)
        max_chars = max(3, int(max_width_in / avg_char_in))
        if len(s) <= max_chars:
            return s
        return s[: max(1, max_chars - 1)] + "…"

    def _draw_single_chart_on_ax(
        self,
        ax,
        kind: str,
        m: MeasurementResult,
        *,
        compact: bool = False,
        show_title: bool = True,
    ) -> bool:
        """Rysuje wektorowy wykres pojedynczego pomiaru ('spd', 'cie', 'tm30', 'cri') na podanej osi Matplotlib."""
        ax.set_facecolor("#FFFFFF")
        raw_col = self.studio._measurement_color(m)
        ink_col = _contrast_color_on_white(raw_col)
        fs_title = 7.8 if compact else 9.0
        fs_lbl = 6.8 if compact else 8.0
        fs_tick = 6.2 if compact else 7.2

        if kind == "spd":
            wl = m.wavelengths
            spd = m.spd
            if len(wl) == 0 or len(spd) == 0:
                return False
            mx = float(np.max(spd))
            y_vals = (spd / mx) if mx > 0 else spd
            y_top = max(float(np.max(y_vals)) * 1.10, 1.05) if len(y_vals) else 1.05
            im = ax.imshow(
                self.studio.engine.spd_rainbow_rgb,
                extent=(WL_START, WL_END, 0.0, y_top),
                origin="lower",
                aspect="auto",
                alpha=0.55,
                zorder=1,
            )
            poly_pts = np.vstack([
                np.column_stack([wl, y_vals]),
                [[float(wl[-1]), 0.0], [float(wl[0]), 0.0]],
            ])
            clip_p = Polygon(poly_pts, closed=True, transform=ax.transData, facecolor="none", edgecolor="none")
            ax.add_patch(clip_p)
            im.set_clip_path(clip_p)
            ax.plot(wl, y_vals, color=ink_col, linewidth=1.4 if compact else 1.7, zorder=3)
            ax.set_xlim(380, 780)
            ax.set_ylim(0, y_top)
            ax.set_xticks([400, 450, 500, 550, 600, 650, 700, 750])
            ax.set_xlabel("λ [nm]", color="#202124", fontsize=fs_lbl, labelpad=2)
            ax.set_ylabel(t_bi("Rel. power", "Wzgl. moc"), color="#202124", fontsize=fs_lbl, labelpad=2)
            if show_title:
                ttl = f"SPD — {m.name} ({m.cct:.0f} K, {m.lux:.1f} lx)"
                ax.set_title(ttl, color="#111315", fontsize=fs_title, fontweight="bold", pad=4)

        elif kind == "cie":
            closed = self.studio.engine.closed_locus_xy
            ext = self.studio.engine._cie_full_extent
            im = ax.imshow(
                self.studio.engine._cie_full_rgb,
                extent=ext,
                origin="lower",
                interpolation="bilinear",
                aspect="equal",
                zorder=1,
            )
            clip_p = Polygon(closed, closed=True, transform=ax.transData, facecolor="none", edgecolor="none")
            ax.add_patch(clip_p)
            im.set_clip_path(clip_p)
            ax.add_patch(Polygon(closed, closed=True, facecolor="none", edgecolor="#3C4043", linewidth=1.0, zorder=2))
            p_pts = self.studio.engine.planck_pts
            ax.plot(p_pts[:, 0], p_pts[:, 1], color="#1A1A1A", linewidth=1.1, zorder=4)
            ax.scatter([m.cie_x], [m.cie_y], color=raw_col, edgecolor="#111111", linewidth=1.2, s=52 if compact else 72, zorder=5)
            ax.set_xlim(0.0, 0.78)
            ax.set_ylim(0.0, 0.88)
            ax.set_aspect("equal", adjustable="box")
            ax.set_xlabel("CIE x", color="#202124", fontsize=fs_lbl, labelpad=2)
            ax.set_ylabel("CIE y", color="#202124", fontsize=fs_lbl, labelpad=2)
            if show_title:
                ttl = f"CIE 1931 — {m.name} ({m.cie_x:.4f}, {m.cie_y:.4f})"
                ax.set_title(ttl, color="#111315", fontsize=fs_title, fontweight="bold", pad=4)

        elif kind == "tm30":
            rcs = m.tm30_rcs if len(m.tm30_rcs) == 16 else np.zeros(16)
            bins = np.arange(1, 17)
            ax.bar(bins, rcs * 100.0, color=ink_col, edgecolor="#333333", linewidth=0.55)
            ax.axhline(0, color="#202124", linewidth=0.8)
            ax.set_xticks(bins)
            ax.set_ylim(-35, 35)
            ax.set_xlabel("Hue Bin 1–16", color="#202124", fontsize=fs_lbl, labelpad=2)
            ax.set_ylabel("Rcs [%]", color="#202124", fontsize=fs_lbl, labelpad=2)
            if show_title:
                ttl = f"TM-30 — {m.name} (Rf {_fmt_opt(m.tm30_rf, '.1f')} / Rg {_fmt_opt(m.tm30_rg, '.0f')})"
                ax.set_title(ttl, color="#111315", fontsize=fs_title, fontweight="bold", pad=4)

        elif kind == "cri":
            if not m.cri_samples:
                return False
            idxs = sorted(m.cri_samples.keys())
            vals = [m.cri_samples[i] for i in idxs]
            clrs = [TCS_HEX_COLORS.get(i, ink_col) for i in idxs]
            ax.bar(range(len(idxs)), vals, color=clrs, edgecolor="#333333", linewidth=0.6)
            if m.ra is not None and math.isfinite(m.ra):
                ax.axhline(m.ra, color=ink_col, linestyle="--", linewidth=1.1)
            ax.set_xticks(range(len(idxs)))
            ax.set_xticklabels(
                [f"R{i}" for i in idxs],
                fontsize=5.6 if compact else 7.0,
                color="#202124",
                rotation=45 if compact else 0,
                ha="right" if compact else "center",
            )
            ax.set_ylim(min(0.0, min(vals) - 10.0) if vals else 0.0, 110)
            ax.set_ylabel("Ri", color="#202124", fontsize=fs_lbl, labelpad=2)
            if show_title:
                ttl = f"CRI — {m.name} (Ra {_fmt_opt(m.ra, '.1f')} / R9 {_fmt_opt(m.cri_samples.get(9), '.1f')})"
                ax.set_title(ttl, color="#111315", fontsize=fs_title, fontweight="bold", pad=4)
        else:
            return False

        ax.grid(True, color="#D8DCE0", linestyle="--", linewidth=0.45, alpha=0.85)
        ax.tick_params(colors="#202124", labelsize=fs_tick, pad=2)
        for sp in ax.spines.values():
            sp.set_color("#9AA0A6")
            sp.set_linewidth(0.7)
        return True

    def _draw_combined_chart_on_box(
        self,
        fig: Figure,
        box: Tuple[float, float, float, float],
        kind: str,
        rows_data: List[MeasurementResult],
        *,
        compact: bool = False,
    ) -> bool:
        """Rysuje wektorowy wykres zbiorczy ('spd', 'cie', 'tm30', 'cri') ściśle wewnątrz prostokąta box=(x0,y0,w,h)."""
        if not rows_data:
            return False
        bx, by, bw, bh = box
        fw_in, fh_in = fig.get_size_inches()
        box_w_in = bw * fw_in
        box_h_in = bh * fh_in
        if box_w_in < 0.8 or box_h_in < 0.6:
            return False

        is_cmp = compact or (box_w_in < 4.8)
        fs_title = 7.6 if is_cmp else 9.0
        fs_lbl = 6.6 if is_cmp else 8.0
        fs_tick = 5.8 if is_cmp else 7.2

        def _make_sub_ax(frac_x0: float, frac_w: float, pad_l_in: float, pad_r_in: float, pad_b_in: float, pad_t_in: float):
            sub_x = bx + bw * frac_x0
            sub_w = bw * frac_w
            pl = min(pad_l_in / fw_in, sub_w * 0.28)
            pr = min(pad_r_in / fw_in, sub_w * 0.14)
            pb = min(pad_b_in / fh_in, bh * 0.30)
            pt = min(pad_t_in / fh_in, bh * 0.24)
            ax_sub = fig.add_axes([sub_x + pl, by + pb, max(0.01, sub_w - pl - pr), max(0.01, bh - pb - pt)])
            ax_sub.set_zorder(2)
            return ax_sub

        active = self.studio.current_result if self.studio.current_result in rows_data else rows_data[-1]

        if kind == "spd":
            ax = _make_sub_ax(0.0, 1.0, 0.50 if is_cmp else 0.58, 0.12, 0.36 if is_cmp else 0.42, 0.24)
            ax.set_facecolor("#FFFFFF")
            abs_scale = self.studio.cmb_spd_scale.currentIndex() == 1
            peaks = [float(np.max(m.spd)) for m in rows_data if len(m.spd) and float(np.max(m.spd)) > 0]
            rel_max = max(peaks) if peaks else 1.0
            y_max = 0.0
            if len(rows_data) == 1:
                m0 = rows_data[0]
                yv = (m0.spd * 1000.0) if abs_scale else (m0.spd / rel_max if rel_max > 0 else m0.spd)
                y_max = max(float(np.max(yv)) if len(yv) else 1.0, 1e-3)
                y_top = y_max * 1.10 if abs_scale else max(y_max * 1.08, 1.06)
                im = ax.imshow(
                    self.studio.engine.spd_rainbow_rgb,
                    extent=(WL_START, WL_END, 0.0, y_top),
                    origin="lower", aspect="auto", alpha=0.55, zorder=1,
                )
                poly_pts = np.vstack([
                    np.column_stack([m0.wavelengths, yv]),
                    [[float(m0.wavelengths[-1]), 0.0], [float(m0.wavelengths[0]), 0.0]],
                ])
                clip_p = Polygon(poly_pts, closed=True, transform=ax.transData, facecolor="none", edgecolor="none")
                ax.add_patch(clip_p)
                im.set_clip_path(clip_p)
                ink = _contrast_color_on_white(self.studio._measurement_color(m0))
                ax.plot(m0.wavelengths, yv, color=ink, linewidth=1.5, label=f"{m0.name} ({m0.cct:.0f} K)")
            else:
                max_leg = 6 if is_cmp else 8
                for idx_m, m in enumerate(rows_data):
                    yv = (m.spd * 1000.0) if abs_scale else (m.spd / rel_max if rel_max > 0 else m.spd)
                    if len(yv):
                        y_max = max(y_max, float(np.max(yv)))
                    ink = _contrast_color_on_white(self.studio._measurement_color(m))
                    is_act = (m.index == active.index)
                    lbl = f"{m.name} ({m.cct:.0f} K)" if (idx_m < max_leg or is_act) else None
                    ax.plot(m.wavelengths, yv, color=ink, linewidth=1.8 if is_act else 1.1, alpha=1.0 if is_act else 0.8, label=lbl)
                y_top = (y_max * 1.10) if abs_scale else max(y_max * 1.08, 1.06)
            ax.set_xlim(380, 780)
            ax.set_ylim(0, max(y_top, 1e-3))
            ax.set_xticks([400, 450, 500, 550, 600, 650, 700, 750])
            ax.set_xlabel(t_bi("Wavelength λ [nm]", "Długość fali λ [nm]"), color="#202124", fontsize=fs_lbl, fontweight="bold", labelpad=2)
            ax.set_ylabel(t_bi("Irradiance [mW/(m²·nm)]", "Irradiancja [mW/(m²·nm)]") if abs_scale else t_bi("Rel. spectral power", "Wzgl. moc widmowa"), color="#202124", fontsize=fs_lbl, fontweight="bold", labelpad=2)
            ax.set_title(t_bi(f"SPD Spectrogram ({len(rows_data)} measurements)", f"Spektrogram SPD ({len(rows_data)} pomiarów)"), color="#111315", fontsize=fs_title, fontweight="bold", pad=4)
            ax.grid(True, color="#D8DCE0", linestyle="--", linewidth=0.45)
            ax.tick_params(colors="#202124", labelsize=fs_tick, pad=2)
            for sp in ax.spines.values():
                sp.set_color("#9AA0A6")
                sp.set_linewidth(0.7)
            if len(rows_data) <= 10:
                leg = ax.legend(loc="upper right", facecolor="#FFFFFF", edgecolor="#CFD4DA", labelcolor="#1A1C1E", fontsize=5.6 if is_cmp else 6.6)
                leg.get_frame().set_alpha(0.92)
            return True

        elif kind == "cie":
            ax_full = _make_sub_ax(0.0, 0.50, 0.42 if is_cmp else 0.48, 0.08, 0.34 if is_cmp else 0.40, 0.24)
            ax_zoom = _make_sub_ax(0.50, 0.50, 0.44 if is_cmp else 0.50, 0.10, 0.34 if is_cmp else 0.40, 0.24)
            closed = self.studio.engine.closed_locus_xy
            p_pts = self.studio.engine.planck_pts
            pts_x = [m.cie_x for m in rows_data]
            pts_y = [m.cie_y for m in rows_data]
            cx = 0.5 * (min(pts_x) + max(pts_x))
            cy = 0.5 * (min(pts_y) + max(pts_y))
            span = max(0.045, (max(pts_x) - min(pts_x)) * 0.65 + 0.015, (max(pts_y) - min(pts_y)) * 0.65 + 0.015)
            zoom_ext = (max(0.0, cx - span), min(0.78, cx + span), max(0.0, cy - span), min(0.88, cy + span))
            side = max(zoom_ext[1] - zoom_ext[0], zoom_ext[3] - zoom_ext[2], 0.09)
            zm_x, zm_y = 0.5 * (zoom_ext[0] + zoom_ext[1]), 0.5 * (zoom_ext[2] + zoom_ext[3])
            zoom_ext = (zm_x - side * 0.5, zm_x + side * 0.5, zm_y - side * 0.5, zm_y + side * 0.5)
            zoom_rgb = self.studio.engine.get_cie_zoom_rgb(*zoom_ext)
            raw_cols = [self.studio._measurement_color(m) for m in rows_data]

            for ax, is_z in ((ax_full, False), (ax_zoom, True)):
                ax.set_facecolor("#FFFFFF")
                ext = zoom_ext if is_z else self.studio.engine._cie_full_extent
                rgb_img = zoom_rgb if is_z else self.studio.engine._cie_full_rgb
                im = ax.imshow(rgb_img, extent=ext, origin="lower", interpolation="bilinear", aspect="equal", zorder=1)
                clip_p = Polygon(closed, closed=True, transform=ax.transData, facecolor="none", edgecolor="none")
                ax.add_patch(clip_p)
                im.set_clip_path(clip_p)
                ax.add_patch(Polygon(closed, closed=True, facecolor="none", edgecolor="#3C4043", linewidth=1.0, zorder=2))
                ax.plot(p_pts[:, 0], p_pts[:, 1], color="#1A1A1A", linewidth=1.0, zorder=4)
                ax.scatter(pts_x, pts_y, c=raw_cols, edgecolor="#111111", linewidth=0.9, s=42 if is_z else 28, zorder=6)
                ax.set_xlim(ext[0], ext[1])
                ax.set_ylim(ext[2], ext[3])
                ax.set_aspect("equal", adjustable="box")
                ax.set_xlabel("CIE x", color="#202124", fontsize=fs_lbl, labelpad=2)
                ax.set_ylabel("CIE y", color="#202124", fontsize=fs_lbl, labelpad=2)
                ax.set_title(t_bi("CIE — Zoom", "CIE — Zbliżenie") if is_z else f"CIE 1931 ({len(rows_data)})", color="#111315", fontsize=fs_title, fontweight="bold", pad=4)
                ax.grid(True, color="#D8DCE0", linestyle="--", linewidth=0.4)
                ax.tick_params(colors="#202124", labelsize=fs_tick, pad=2)
                for sp in ax.spines.values():
                    sp.set_color("#9AA0A6")
                    sp.set_linewidth(0.7)
            return True

        elif kind == "tm30":
            valid = [m for m in rows_data if not (m.tm30_rf is None and m.tm30_rg is None and not np.any(np.abs(m.tm30_rcs) > 1e-6))]
            if not valid:
                return False
            ax_cvg = _make_sub_ax(0.0, 0.44, 0.12, 0.08, 0.18, 0.24)
            ax_bar = _make_sub_ax(0.44, 0.56, 0.46 if is_cmp else 0.52, 0.10, 0.34 if is_cmp else 0.40, 0.24)
            ax_cvg.set_facecolor("#FFFFFF")
            ax_cvg.set_aspect("equal")
            bin_angles = np.linspace(0, 2 * np.pi, 17)
            bin_centers = (bin_angles[:-1] + bin_angles[1:]) / 2.0
            for j in range(16):
                sector_rgb = mcolors.hsv_to_rgb(((j / 16.0) % 1.0, 0.35, 0.96))
                ax_cvg.add_patch(Wedge((0, 0), 1.32, np.degrees(bin_angles[j]), np.degrees(bin_angles[j + 1]), facecolor=sector_rgb, edgecolor="#D8DCE0", linewidth=0.45, alpha=0.5))
            for rad, ls, col in [(0.8, "--", "#9AA0A6"), (1.2, "--", "#9AA0A6"), (1.0, "-", "#202124")]:
                ax_cvg.add_patch(Circle((0, 0), rad, fill=False, linestyle=ls, edgecolor=col, linewidth=1.1 if rad == 1.0 else 0.7))
            for m in valid:
                rcs = m.tm30_rcs if len(m.tm30_rcs) == 16 else np.zeros(16)
                rhs = m.tm30_rhs if len(m.tm30_rhs) == 16 else np.zeros(16)
                r = np.clip(1.0 + rcs, 0.2, 1.6)
                th = bin_centers + rhs
                tx, ty = r * np.cos(th), r * np.sin(th)
                ink = _contrast_color_on_white(self.studio._measurement_color(m))
                ax_cvg.plot(np.append(tx, tx[0]), np.append(ty, ty[0]), color=ink, linewidth=1.4 if m.index == active.index else 0.95)
            ax_cvg.set_xlim(-1.4, 1.4)
            ax_cvg.set_ylim(-1.4, 1.4)
            ax_cvg.set_xticks([])
            ax_cvg.set_yticks([])
            ax_cvg.set_title(f"TM-30 CVG (Rf {_fmt_opt(active.tm30_rf, '.1f')}/Rg {_fmt_opt(active.tm30_rg, '.0f')})", color="#111315", fontsize=fs_title, fontweight="bold", pad=4)
            for sp in ax_cvg.spines.values():
                sp.set_color("#9AA0A6")
                sp.set_linewidth(0.7)

            ax_bar.set_facecolor("#FFFFFF")
            bins = np.arange(1, 17)
            if len(valid) == 1:
                m0 = valid[0]
                rcs_pct = (m0.tm30_rcs if len(m0.tm30_rcs) == 16 else np.zeros(16)) * 100.0
                ax_bar.bar(bins, rcs_pct, color=_contrast_color_on_white(self.studio._measurement_color(m0)), edgecolor="#333333", linewidth=0.5)
            else:
                for m in valid:
                    rcs_pct = (m.tm30_rcs if len(m.tm30_rcs) == 16 else np.zeros(16)) * 100.0
                    ax_bar.plot(bins, rcs_pct, marker="o", markersize=2.2, color=_contrast_color_on_white(self.studio._measurement_color(m)), linewidth=1.2 if m.index == active.index else 0.9)
            ax_bar.axhline(0, color="#202124", linewidth=0.8)
            ax_bar.set_xticks(bins[::2] if is_cmp else bins)
            ax_bar.set_ylim(-35, 35)
            ax_bar.set_xlabel("Hue Bin 1–16", color="#202124", fontsize=fs_lbl, labelpad=2)
            ax_bar.set_ylabel("Rcs [%]", color="#202124", fontsize=fs_lbl, labelpad=2)
            ax_bar.set_title("Local Chroma Shift", color="#111315", fontsize=fs_title, fontweight="bold", pad=4)
            ax_bar.grid(True, axis="y", color="#D8DCE0", linestyle="--", linewidth=0.45)
            ax_bar.tick_params(colors="#202124", labelsize=fs_tick, pad=2)
            for sp in ax_bar.spines.values():
                sp.set_color("#9AA0A6")
                sp.set_linewidth(0.7)
            return True

        elif kind == "cri":
            valid = [m for m in rows_data if m.cri_samples]
            if not valid:
                return False
            ax = _make_sub_ax(0.0, 1.0, 0.48 if is_cmp else 0.54, 0.12, 0.36 if is_cmp else 0.40, 0.24)
            ax.set_facecolor("#FFFFFF")
            indices = sorted({k for m in valid for k in m.cri_samples.keys()})
            x = np.arange(len(indices), dtype=float)
            if len(valid) == 1:
                m0 = valid[0]
                vals = [m0.cri_samples.get(i, 0.0) for i in indices]
                clrs = [TCS_HEX_COLORS.get(i, "#3B82F6") for i in indices]
                ax.bar(x, vals, color=clrs, edgecolor="#333333", linewidth=0.55)
                if m0.ra is not None and math.isfinite(m0.ra):
                    ax.axhline(m0.ra, color="#1F2937", linestyle="--", linewidth=1.1)
                min_y = min(0.0, min(vals) - 10.0) if vals else 0.0
            else:
                all_v = []
                for m in valid:
                    vals = [m.cri_samples.get(i, np.nan) for i in indices]
                    all_v.extend([v for v in vals if math.isfinite(v)])
                    ink = _contrast_color_on_white(self.studio._measurement_color(m))
                    ax.plot(x, vals, marker="o", markersize=2.4, color=ink, linewidth=1.6 if m.index == active.index else 0.95)
                min_y = min(0.0, min(all_v) - 10.0) if all_v else 0.0
            ax.axhline(90, color="#137333", linestyle="--", linewidth=0.75, alpha=0.8)
            ax.axhline(80, color="#B06000", linestyle=":", linewidth=0.75, alpha=0.8)
            ax.set_xticks(range(len(indices)))
            ax.set_xticklabels(
                [f"R{i}" for i in indices],
                fontsize=5.6 if is_cmp else 7.0,
                color="#202124",
                rotation=45 if is_cmp else 0,
                ha="right" if is_cmp else "center",
            )
            ax.set_ylim(min_y, 110)
            ax.set_ylabel("Ri", color="#202124", fontsize=fs_lbl, fontweight="bold", labelpad=2)
            ax.set_title(t_bi(f"CRI (R1–R15) — {len(valid)} measurements", f"CRI (R1–R15) — {len(valid)} pomiarów"), color="#111315", fontsize=fs_title, fontweight="bold", pad=4)
            ax.grid(True, axis="y", color="#D8DCE0", linestyle="--", linewidth=0.45)
            ax.tick_params(colors="#202124", labelsize=fs_tick, pad=2)
            for sp in ax.spines.values():
                sp.set_color("#9AA0A6")
                sp.set_linewidth(0.7)
            return True

        return False

    def _render_single_measurement_chart_bytes(
        self,
        kind: str,
        m: MeasurementResult,
        *,
        fmt: str = "png",
        dpi: int = 150,
        figsize: Optional[Tuple[float, float]] = None,
    ) -> Optional[bytes]:
        """Generuje wykres ('spd', 'cie', 'tm30', 'cri') jako PNG (podgląd/fallback) lub wektorowy SVG (HTML)."""
        try:
            fs = figsize or self._chart_figsize_for_cfg(kind)
            compact = fs[0] < 4.5
            rc = {"font.family": "DejaVu Sans", "axes.unicode_minus": False, "svg.fonttype": "none"}
            with matplotlib.rc_context(rc):
                fig = Figure(figsize=fs, dpi=dpi, facecolor="#FFFFFF")
                ax = fig.add_subplot(111)
                ok = self._draw_single_chart_on_ax(ax, kind, m, compact=compact, show_title=True)
                if not ok:
                    fig.clear()
                    return None
                fig.tight_layout(pad=0.6)
                buf = io.BytesIO()
                fig.savefig(buf, format=fmt, dpi=dpi, facecolor="#FFFFFF")
                fig.clear()
                return buf.getvalue()
        except Exception:
            return None

    def _render_single_measurement_chart_png_bytes(
        self, kind: str, m: MeasurementResult, figsize: Optional[Tuple[float, float]] = None, dpi: int = 150
    ) -> Optional[bytes]:
        return self._render_single_measurement_chart_bytes(kind, m, fmt="png", dpi=dpi, figsize=figsize)

    def _render_single_measurement_chart_b64(self, kind: str, m: MeasurementResult, *, as_svg: bool = False, dpi: int = 150) -> Optional[Tuple[str, str]]:
        fmt = "svg" if as_svg else "png"
        mime = "image/svg+xml" if as_svg else "image/png"
        raw = self._render_single_measurement_chart_bytes(kind, m, fmt=fmt, dpi=dpi)
        return (mime, base64.b64encode(raw).decode("ascii")) if raw else None

    def _render_combined_chart_bytes(
        self,
        kind: str,
        rows_data: List[MeasurementResult],
        *,
        fmt: str = "png",
        dpi: int = 150,
        figsize: Optional[Tuple[float, float]] = None,
    ) -> Optional[bytes]:
        """Generuje zbiorczy wykres ('spd', 'cie', 'tm30', 'cri') jako PNG lub wektorowy SVG."""
        if not rows_data:
            return None
        try:
            fs = figsize or self._chart_figsize_for_cfg(kind)
            rc = {"font.family": "DejaVu Sans", "axes.unicode_minus": False, "svg.fonttype": "none"}
            with matplotlib.rc_context(rc):
                fig = Figure(figsize=fs, dpi=dpi, facecolor="#FFFFFF")
                ok = self._draw_combined_chart_on_box(fig, (0.01, 0.02, 0.98, 0.96), kind, rows_data, compact=(fs[0] < 4.8))
                if not ok:
                    fig.clear()
                    return None
                buf = io.BytesIO()
                fig.savefig(buf, format=fmt, dpi=dpi, facecolor="#FFFFFF")
                fig.clear()
                return buf.getvalue()
        except Exception:
            return None

    def _render_combined_chart_png_bytes(
        self, kind: str, rows_data: List[MeasurementResult], figsize: Optional[Tuple[float, float]] = None, dpi: int = 150
    ) -> Optional[bytes]:
        return self._render_combined_chart_bytes(kind, rows_data, fmt="png", dpi=dpi, figsize=figsize)

    def _render_combined_chart_b64(self, kind: str, rows_data: List[MeasurementResult], *, as_svg: bool = False, dpi: int = 150) -> Optional[Tuple[str, str]]:
        fmt = "svg" if as_svg else "png"
        mime = "image/svg+xml" if as_svg else "image/png"
        raw = self._render_combined_chart_bytes(kind, rows_data, fmt=fmt, dpi=dpi)
        return (mime, base64.b64encode(raw).decode("ascii")) if raw else None

    def _render_table_html(self, rows_data: List[MeasurementResult], cols: List[str], heading: Optional[str] = None, grouped_mode: str = "Brak") -> str:
        import html as html_mod
        esc = html_mod.escape
        col_map = _report_col_map()
        parts = ["<div class='sec'>"]
        if heading:
            parts.append(f"<h2>{esc(heading)}</h2>")
        parts.append("<table class='data'><thead><tr>")
        for ck in cols:
            parts.append(f"<th>{esc(col_map[ck])}</th>")
        parts.append("</tr></thead><tbody>")

        grouped: Dict[str, List[MeasurementResult]] = {}
        for m in rows_data:
            if grouped_mode == "Pomiar":
                gk = f"{m.name} (#{m.index})"
            elif grouped_mode.startswith("Typ danych"):
                gk = t_bi("All measurements", "Wszystkie pomiary")
            elif grouped_mode == "Status QA (PASS / FAIL)":
                gk = qa_label(m, t_bi("QA not evaluated", "Bez oceny QA"))
            elif grouped_mode == "Źródło pomiaru":
                gk = m.source_label
            else:
                gk = "__ALL__"
            grouped.setdefault(gk, []).append(m)

        for gk, grp_items in grouped.items():
            if grouped_mode != "Brak":
                parts.append(f"<tr><td class='grp-hdr' colspan='{max(1, len(cols))}'>{esc(gk)} ({len(grp_items)})</td></tr>")
            for m in grp_items:
                col_hex = self.studio._measurement_color(m)
                parts.append("<tr>")
                for ck in cols:
                    val = self._cell_value_for_col(m, ck)
                    if ck == "color":
                        parts.append(
                            f"<td><span style='display:inline-block;width:9px;height:9px;background-color:{esc(col_hex)};"
                            f"border:1px solid #333333;margin-right:3px;'>&nbsp;&nbsp;</span>{esc(val)}</td>"
                        )
                    elif ck == "qa":
                        cls = {True: "pass", False: "fail"}.get(m.qa_pass, "")
                        parts.append(f"<td class='{cls}'>{esc(val)}</td>")
                    else:
                        parts.append(f"<td>{esc(val)}</td>")
                parts.append("</tr>")

        parts.append("</tbody></table></div>")
        return "".join(parts)

    def _pack_chart_items_into_blocks(
        self,
        chart_items: List[Tuple[str, str, Tuple[str, str], int, int, str, str]],
        for_preview: bool,
        *,
        fixed_avail_w_px: Optional[int] = None,
    ) -> List[Tuple[bool, str, int]]:
        """
        Pakuje listę wykresów (kind, label, (mime, b64), width_pct, height_px, align, placement)
        w wiersze HTML. Zwraca listę (force_new_page, html_fragment, est_height_px).
        """
        import html as html_mod
        esc = html_mod.escape

        is_land = "Landscape" in self.cfg.get("orientation", "Pozioma (Landscape)")
        avail_w_px = fixed_avail_w_px if fixed_avail_w_px is not None else (560 if is_land else 440)
        use_explicit_px = for_preview or (fixed_avail_w_px is not None)
        h_scale = 0.72 if for_preview else 1.0

        align_map = {"Lewo": "left", "Środek": "center", "Prawo": "right"}
        rows: List[Tuple[bool, List[Tuple[str, str, Tuple[str, str], int, int, str]]]] = []
        cur_row: List[Tuple[str, str, Tuple[str, str], int, int, str]] = []
        cur_w = 0
        cur_new_page = False

        for kind, label, media, w_pct, h_px, align, placement in chart_items:
            if placement == "Nowa strona":
                if cur_row:
                    rows.append((cur_new_page, cur_row))
                    cur_row = []
                    cur_w = 0
                cur_new_page = True
                cur_row = [(kind, label, media, w_pct, h_px, align)]
                cur_w = w_pct
                continue

            if placement == "Nowy wiersz" or (cur_row and cur_w + w_pct > 100):
                if cur_row:
                    rows.append((cur_new_page, cur_row))
                cur_new_page = False
                cur_row = [(kind, label, media, w_pct, h_px, align)]
                cur_w = w_pct
            else:
                cur_row.append((kind, label, media, w_pct, h_px, align))
                cur_w += w_pct

        if cur_row:
            rows.append((cur_new_page, cur_row))

        blocks: List[Tuple[bool, str, int]] = []
        for new_pg, r_items in rows:
            max_h = max(it[4] for it in r_items)
            total_w = sum(it[3] for it in r_items)
            scale_pct = (100.0 / total_w) if total_w > 100 else 1.0
            if len(r_items) == 1 and total_w < 100:
                kind, label, (mime, b64), w_pct, h_px, align = r_items[0]
                al_css = align_map.get(align, "center")
                if use_explicit_px:
                    img_w = max(120, int(avail_w_px * (w_pct / 100.0)) - 22)
                    img_h = max(85, int(h_px * h_scale))
                    img_tag = f"<img src='data:{mime};base64,{b64}' width='{img_w}' height='{img_h}' alt='{esc(label)}'>"
                else:
                    img_tag = (
                        f"<img src='data:{mime};base64,{b64}' alt='{esc(label)}' "
                        f"style='display:block;width:100%;max-height:{h_px}px;height:auto;object-fit:contain;border:1px solid #CFD4DA;border-radius:4px;background:#FFFFFF;'>"
                    )
                html_frag = (
                    f"<table width='100%' cellspacing='0' cellpadding='4' style='border:none;margin-bottom:6px;table-layout:fixed;'><tr>"
                    f"<td align='{al_css}' style='border:none;padding:2px;vertical-align:top;'>"
                    f"<table width='{w_pct}%' cellspacing='0' cellpadding='4' style='border:1px solid #CFD4DA;background:#FFFFFF;table-layout:fixed;'>"
                    f"<tr><td style='border:none;padding:4px 6px;text-align:left;'>"
                    f"<div style='font-size:11px;font-weight:700;color:#111315;margin-bottom:3px;'>{esc(label)}</div>"
                    f"<div style='text-align:center;'>{img_tag}</div>"
                    "</td></tr></table></td></tr></table>"
                )
            else:
                cells: List[str] = []
                for kind, label, (mime, b64), w_pct, h_px, align in r_items:
                    eff_pct = int(round(w_pct * scale_pct))
                    al_css = align_map.get(align, "center")
                    if use_explicit_px:
                        img_w = max(110, int(avail_w_px * (eff_pct / 100.0)) - 24)
                        img_h = max(80, int(h_px * h_scale))
                        img_tag = f"<img src='data:{mime};base64,{b64}' width='{img_w}' height='{img_h}' alt='{esc(label)}'>"
                    else:
                        img_tag = (
                            f"<img src='data:{mime};base64,{b64}' alt='{esc(label)}' "
                            f"style='display:block;width:100%;max-height:{h_px}px;height:auto;object-fit:contain;border:1px solid #CFD4DA;border-radius:4px;background:#FFFFFF;'>"
                        )
                    cells.append(
                        f"<td width='{eff_pct}%' align='{al_css}' style='border:none;padding:3px;vertical-align:top;'>"
                        "<table width='100%' cellspacing='0' cellpadding='4' style='border:1px solid #CFD4DA;background:#FFFFFF;table-layout:fixed;'>"
                        "<tr><td style='border:none;padding:4px 6px;text-align:left;'>"
                        f"<div style='font-size:11px;font-weight:700;color:#111315;margin-bottom:3px;'>{esc(label)}</div>"
                        f"<div style='text-align:{al_css};'>{img_tag}</div>"
                        "</td></tr></table></td>"
                    )
                html_frag = (
                    "<table width='100%' cellspacing='0' cellpadding='0' style='border:none;margin-bottom:6px;table-layout:fixed;'>"
                    "<tr>" + "".join(cells) + "</tr></table>"
                )
            blocks.append((new_pg, html_frag, max_h + 44))
        return blocks

    def _build_report_pages(
        self,
        rows_data: List[MeasurementResult],
        for_preview: bool = False,
        *,
        for_qpdf: bool = False,
    ) -> List[str]:
        """Buduje kompletną listę stron HTML z metadanymi projektu, opcjonalnym logo oraz zbiorczymi wykresami."""
        import html as html_mod
        esc = html_mod.escape

        col_map = _report_col_map()
        cols = [c for c in self.cfg["columns"] if c in col_map]
        is_land = "Landscape" in self.cfg.get("orientation", "Pozioma (Landscape)")
        margin_mm = int(self.cfg.get("margins_mm", 12))
        use_svg = (not for_preview) and (not for_qpdf)
        chart_dpi = 300 if for_qpdf else 150
        fixed_avail_w = None
        if for_qpdf:
            avail_mm_w = (297.0 if is_land else 210.0) - 2.0 * margin_mm
            fixed_avail_w = max(360, int(round((avail_mm_w / 25.4) * 72.0)) - 12)

        page_budget_px = max(420, (680 if is_land else 980) - margin_mm * 5)
        max_rows_per_page = 16 if is_land else 28

        pages_chunks: List[List[str]] = [[]]
        cur_h = 0

        def start_new_page():
            nonlocal cur_h
            if pages_chunks[-1]:
                pages_chunks.append([])
                cur_h = 0

        def push_block(html_frag: str, est_h: int, force_new_page: bool = False):
            nonlocal cur_h
            if force_new_page and pages_chunks[-1]:
                start_new_page()
            elif pages_chunks[-1] and (cur_h + est_h > page_budget_px):
                start_new_page()
            pages_chunks[-1].append(html_frag)
            cur_h += est_h

        logo_tag = ""
        logo_p = self._project_logo_path()
        if logo_p is not None:
            try:
                ext = logo_p.suffix.lower()
                mime = "image/png" if ext == ".png" else "image/jpeg"
                b64_logo = base64.b64encode(logo_p.read_bytes()).decode("ascii")
                logo_tag = f"<img src='data:{mime};base64,{b64_logo}' style='max-height:46px;max-width:140px;object-fit:contain;' alt='Logo'>"
            except Exception:
                logo_tag = ""

        if logo_tag:
            header_html = (
                "<table width='100%' cellspacing='0' cellpadding='0' style='border:none;margin-bottom:6px;'><tr>"
                "<td style='border:none;vertical-align:top;text-align:left;'>"
                f"<h1>{esc(self.cfg['title'])}</h1>"
                f"<div class='sub'>{esc(self.cfg['subtitle'])} | {t_bi('Author', 'Autor')}: {esc(self.cfg['author'])} | {t_bi('Measurements in report', 'Pomiarów w raporcie')}: {len(rows_data)}</div>"
                "</td>"
                f"<td style='border:none;vertical-align:top;text-align:right;width:150px;'>{logo_tag}</td>"
                "</tr></table>"
            )
        else:
            header_html = (
                f"<h1>{esc(self.cfg['title'])}</h1>"
                f"<div class='sub'>{esc(self.cfg['subtitle'])} | {t_bi('Author', 'Autor')}: {esc(self.cfg['author'])} | {t_bi('Measurements in report', 'Pomiarów w raporcie')}: {len(rows_data)}</div>"
            )

        enabled_charts = self._enabled_charts_in_order()
        per_meas_pages = bool(self.cfg.get("per_measurement_pages", False))
        include_overview = bool(self.cfg.get("include_overview_page", True))
        include_overview_charts = bool(self.cfg.get("include_overview_charts", False))
        grp_mode = self.cfg.get("group_by", "Brak")

        def push_combined_overview_charts(force_pg: bool = False):
            if not (rows_data and enabled_charts):
                return
            c_items = []
            for ck in enabled_charts:
                media = self._render_combined_chart_b64(ck, rows_data, as_svg=use_svg, dpi=chart_dpi)
                if media:
                    ci = self.cfg["charts"][ck]
                    c_items.append((ck, ci["label"], media, ci["width_pct"], ci["height_px"], ci["align"], ci["placement"]))
            if c_items:
                packed = self._pack_chart_items_into_blocks(c_items, for_preview=for_preview, fixed_avail_w_px=fixed_avail_w)
                for b_i, (f_np, frag, eh) in enumerate(packed):
                    push_block(frag, eh, force_new_page=(f_np or (force_pg and b_i == 0)))

        def append_overview_content():
            push_block(header_html, 60)

            meta_rows = self._project_metadata_rows()
            if meta_rows:
                m_cells = []
                for idx_r in range(0, len(meta_rows), 2):
                    k1, v1 = meta_rows[idx_r]
                    if idx_r + 1 < len(meta_rows):
                        k2, v2 = meta_rows[idx_r + 1]
                        m_cells.append(
                            f"<tr><td class='meta-k'>{esc(k1)}</td><td>{esc(v1)}</td>"
                            f"<td class='meta-k'>{esc(k2)}</td><td>{esc(v2)}</td></tr>"
                        )
                    else:
                        m_cells.append(f"<tr><td class='meta-k'>{esc(k1)}</td><td colspan='3'>{esc(v1)}</td></tr>")
                push_block(
                    f"<div class='sec'><h2>{t_bi('Project & Luminaire Parameters', 'Projekt i parametry oprawy')}</h2>"
                    "<table class='meta-tbl'>" + "".join(m_cells) + "</table></div>",
                    44 + 19 * len(m_cells),
                )

            if self.cfg.get("notes"):
                push_block(f"<div class='sec'><h2>{t_bi('Notes', 'Uwagi')}</h2><p style='margin:2px 0;'>{esc(self.cfg['notes'])}</p></div>", 64)

            if self.cfg["sections"]["summary"]["enabled"]:
                base_txt = (
                    f"{esc(self.studio.baseline_result.name)} ({self.studio.baseline_result.lux:.1f} lx, {self.studio.baseline_result.cct:.0f} K)"
                    if self.studio.baseline_result is not None
                    else t_bi("None", "Brak")
                )
                push_block(
                    "<div class='sec'>"
                    f"<h2>{esc(self.cfg['sections']['summary']['label'])}</h2>"
                    f"<div>{t_bi('Filtered measurements', 'Liczba pomiarów po filtracji')}: <b>{len(rows_data)}</b> | {t_bi('Baseline', 'Wzorzec (Baseline)')}: <b>{base_txt}</b></div>"
                    "</div>",
                    64,
                )

            def push_full_table():
                if not (self.cfg["sections"]["table"]["enabled"] and cols):
                    return
                if not rows_data:
                    push_block(self._render_table_html([], cols, heading=self.cfg["sections"]["table"]["label"]), 70)
                    return
                for chunk_idx in range(0, len(rows_data), max_rows_per_page):
                    sub_rows = rows_data[chunk_idx : chunk_idx + max_rows_per_page]
                    hdg = (
                        self.cfg["sections"]["table"]["label"]
                        if chunk_idx == 0
                        else f"{self.cfg['sections']['table']['label']} ({t_bi('cont.', 'cd.')})"
                    )
                    tbl_html = self._render_table_html(sub_rows, cols, heading=hdg, grouped_mode=grp_mode)
                    est = 56 + len(sub_rows) * 23
                    push_block(tbl_html, est, force_new_page=(chunk_idx > 0))

            def push_non_per_meas_charts():
                if not (rows_data and enabled_charts):
                    return
                ch_pos = self.cfg.get("charts_position", "Pod tabelą")
                force_pg_first = (ch_pos == "Osobna strona po tabeli")

                if grp_mode == "Pomiar":
                    for m_i, m in enumerate(rows_data):
                        col_hex = self.studio._measurement_color(m)
                        m_hdr = (
                            "<div class='sec' style='margin-bottom:4px;padding:6px 8px;'>"
                            f"<h2><span style='display:inline-block;width:10px;height:10px;background-color:{esc(col_hex)};"
                            f"border:1px solid #333;margin-right:5px;'>&nbsp;&nbsp;</span>"
                            f"{esc(m.name)} (#{m.index}) — CCT: {m.cct:.0f} K | Lux: {m.lux:.1f} lx | Ra: {_fmt_opt(m.ra, '.1f')}</h2></div>"
                        )
                        c_items = []
                        for ck in enabled_charts:
                            media = self._render_single_measurement_chart_b64(ck, m, as_svg=use_svg, dpi=chart_dpi)
                            if media:
                                ci = self.cfg["charts"][ck]
                                c_items.append((ck, ci["label"], media, ci["width_pct"], ci["height_px"], ci["align"], ci["placement"]))
                        if c_items:
                            push_block(m_hdr, 44, force_new_page=(force_pg_first and m_i == 0))
                            for f_np, frag, eh in self._pack_chart_items_into_blocks(c_items, for_preview=for_preview, fixed_avail_w_px=fixed_avail_w):
                                push_block(frag, eh, force_new_page=f_np)
                elif str(grp_mode).startswith("Typ danych"):
                    for g_i, ck in enumerate(enabled_charts):
                        ci = self.cfg["charts"][ck]
                        c_items = []
                        for m in rows_data:
                            media = self._render_single_measurement_chart_b64(ck, m, as_svg=use_svg, dpi=chart_dpi)
                            if media:
                                c_items.append((
                                    ck,
                                    f"{ci['label']} — {m.name} (#{m.index})",
                                    media,
                                    ci["width_pct"],
                                    ci["height_px"],
                                    ci["align"],
                                    "Obok poprzedniego" if ci["placement"] == "Nowa strona" else ci["placement"],
                                ))
                        if c_items:
                            push_block(
                                f"<div class='sec' style='padding:5px 8px;margin-bottom:4px;'><h2>{esc(ci['label'])} ({len(c_items)})</h2></div>",
                                40,
                                force_new_page=(ci["placement"] == "Nowa strona" or (force_pg_first and g_i == 0)),
                            )
                            for f_np, frag, eh in self._pack_chart_items_into_blocks(c_items, for_preview=for_preview, fixed_avail_w_px=fixed_avail_w):
                                push_block(frag, eh, force_new_page=f_np)
                else:
                    push_combined_overview_charts(force_pg=force_pg_first)

            if per_meas_pages:
                push_full_table()
                if include_overview_charts:
                    push_combined_overview_charts(force_pg=False)
            else:
                if self.cfg.get("charts_position") == "Nad tabelą":
                    push_non_per_meas_charts()
                    push_full_table()
                    if include_overview_charts:
                        push_combined_overview_charts(force_pg=False)
                else:
                    push_full_table()
                    if include_overview_charts and (grp_mode == "Pomiar" or str(grp_mode).startswith("Typ danych")):
                        push_combined_overview_charts(force_pg=False)
                    push_non_per_meas_charts()

            if self.cfg["sections"]["qa_trend"]["enabled"]:
                push_block(
                    "<div class='sec'>"
                    f"<h2>{esc(self.cfg['sections']['qa_trend']['label'])}</h2>"
                    f"<p style='margin:2px 0;'>{esc(self.studio.lbl_series_stats.text())}</p>"
                    f"<p style='margin:2px 0;'>{esc(self.studio.lbl_qa_details.text())}</p>"
                    "</div>",
                    80,
                )

            if self.cfg["sections"]["ies"]["enabled"]:
                push_block(
                    "<div class='sec'>"
                    f"<h2>{esc(self.cfg['sections']['ies']['label'])}</h2>"
                    f"<p style='margin:2px 0;'>{esc(self.studio.lbl_ies_summary.text())}</p>"
                    "</div>",
                    64,
                )

            for blk in self.cfg["custom_blocks"]:
                push_block(
                    "<div class='sec'>"
                    f"<h2>{esc(blk.get('heading') or t_bi('Block', 'Blok'))}</h2>"
                    f"<p style='margin:2px 0;'>{esc(blk.get('text') or '')}</p>"
                    "</div>",
                    68,
                    force_new_page=bool(blk.get("page_break_before", False)),
                )

        if per_meas_pages and rows_data:
            if include_overview:
                append_overview_content()
            for m_idx, m in enumerate(rows_data):
                if pages_chunks[-1]:
                    start_new_page()
                col_hex = self.studio._measurement_color(m)
                qa_cls = {True: "pass", False: "fail"}.get(m.qa_pass, "")
                qa_lbl = qa_label(m, "—")
                m_top = (
                    f"<h1>{esc(self.cfg['title'])} — {esc(m.name)}</h1>"
                    "<div class='sub'>"
                    f"<span style='display:inline-block;width:10px;height:10px;background-color:{esc(col_hex)};"
                    f"border:1px solid #333;margin-right:4px;'>&nbsp;&nbsp;</span>"
                    f"{t_bi('Measurement', 'Pomiar')} #{m.index} ({m_idx + 1}/{len(rows_data)}) | {t_bi('Time', 'Czas')}: {esc(m.timestamp)} | "
                    f"CCT: <b>{m.cct:.0f} K</b> | Δuv: <b>{m.duv:+.4f}</b> | CCI: <b>{esc(m.cci_text)}</b> | "
                    f"Lux: <b>{m.lux:.1f} lx</b> | Ee: <b>{m.irradiance_mw_m2:.1f} mW/m²</b> | "
                    f"QA: <span class='{qa_cls}'>{qa_lbl}</span>"
                    "</div>"
                )
                push_block(m_top, 58)

                def _push_m_table():
                    if self.cfg["sections"]["table"]["enabled"] and cols:
                        push_block(self._render_table_html([m], cols, heading=None, grouped_mode="Brak"), 64)

                def _push_m_charts():
                    if not enabled_charts:
                        return
                    c_items = []
                    for ck in enabled_charts:
                        media = self._render_single_measurement_chart_b64(ck, m, as_svg=use_svg, dpi=chart_dpi)
                        if media:
                            ci = self.cfg["charts"][ck]
                            c_items.append((ck, ci["label"], media, ci["width_pct"], ci["height_px"], ci["align"], ci["placement"]))
                    if c_items:
                        force_pg_ch = (self.cfg.get("charts_position") == "Osobna strona po tabeli")
                        for b_i, (f_np, frag, eh) in enumerate(self._pack_chart_items_into_blocks(c_items, for_preview=for_preview, fixed_avail_w_px=fixed_avail_w)):
                            push_block(frag, eh, force_new_page=(f_np or (force_pg_ch and b_i == 0)))

                if self.cfg.get("charts_position") == "Nad tabelą":
                    _push_m_charts()
                    _push_m_table()
                else:
                    _push_m_table()
                    _push_m_charts()
        else:
            append_overview_content()

        total_pages = max(1, len(pages_chunks))
        ts_now = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        final_pages: List[str] = []
        for idx, chks in enumerate(pages_chunks):
            p_html = "\n".join(chks)
            if self.cfg.get("include_footer", True):
                p_html += (
                    f"<div class='page-foot'>{t_bi('Generated in SekonicLAB', 'Wygenerowano w SekonicLAB')} • {ts_now} • "
                    f"<b>{t_bi('Page', 'Strona')} {idx + 1} / {total_pages}</b></div>"
                )
            final_pages.append(p_html)
        return final_pages

    def render_html_report(self, *, for_qpdf: bool = False) -> str:
        import html as html_mod
        esc = html_mod.escape
        if hasattr(self.studio, "flush_dirty_charts"):
            self.studio.flush_dirty_charts(sync=True)
        rows_data = self._filtered_measurements()
        pages = self._build_report_pages(rows_data, for_preview=False, for_qpdf=for_qpdf)
        is_land = "Landscape" in self.cfg.get("orientation", "Pozioma (Landscape)")
        margin_mm = int(self.cfg.get("margins_mm", 12))
        page_css = "@page { size: A4 " + ("landscape" if is_land else "portrait") + f"; margin: {margin_mm}mm; }}"

        page_divs: List[str] = []
        for idx, p_html in enumerate(pages):
            if idx > 0:
                page_divs.append(f"<div class='report-page page-break' style='page-break-before:always;'>{p_html}</div>")
            else:
                page_divs.append(f"<div class='report-page'>{p_html}</div>")

        return (
            f"<!DOCTYPE html><html lang='{get_app_lang()}'><head><meta charset='utf-8'>"
            f"<title>{esc(self.cfg['title'])}</title>"
            "<style>" + page_css +
            "body { font-family: Segoe UI, DejaVu Sans, Arial, sans-serif; background: #FFFFFF; color: #1A1C1E; margin: 0; padding: 6px; }"
            "h1 { margin: 0 0 4px 0; font-size: 17px; color: #111315; }"
            "h2 { margin: 0 0 5px 0; font-size: 13px; color: #111315; }"
            ".sub { color: #4A5056; font-size: 10.5px; margin-bottom: 8px; }"
            ".sec { background: #FFFFFF; border: 1px solid #CFD4DA; border-radius: 6px; padding: 8px; margin-bottom: 8px; break-inside: avoid; page-break-inside: avoid; }"
            ".meta-tbl { width: 100%; border-collapse: collapse; font-size: 9.5px; }"
            ".meta-tbl td { border: 1px solid #E1E4E8; padding: 3px 6px; text-align: left; color: #1A1C1E; }"
            ".meta-k { background: #F1F3F5; font-weight: 700; width: 20%; }"
            ".page-break { break-before: page; page-break-before: always; }"
            "table.data { width: 100%; border-collapse: collapse; font-size: 9.5px; }"
            "table.data th, table.data td { border: 1px solid #CFD4DA; padding: 3px 4px; text-align: center; color: #1A1C1E; }"
            "table.data th { background: #F1F3F5; color: #111315; font-weight: 700; }"
            ".grp-hdr { background: #E9ECEF; font-weight: 700; text-align: left; color: #111315; }"
            ".pass { color: #137333; font-weight: 700; } .fail { color: #C5221F; font-weight: 700; }"
            ".page-foot { color: #5F6368; font-size: 9.5px; border-top: 1px solid #E1E4E8; margin-top: 8px; padding-top: 4px; }"
            "</style></head><body>"
            + "\n".join(page_divs)
            + "</body></html>"
        )

    def _default_report_stem(self, rows_data: List[MeasurementResult]) -> str:
        ref_m = rows_data[0] if rows_data else self.studio.current_result
        return resolve_export_filename_template(
            self.cfg.get("report_filename_template", "%Tytuł_%DataCzas"),
            self.studio,
            ref_m,
            report_title=self.cfg.get("title", "Raport"),
            report_author=self.cfg.get("author", "SekonicLAB"),
            count=len(rows_data),
            fallback_stem=f"raport_sekoniclab_{datetime.now().strftime('%Y%m%d_%H%M%S')}",
        )

    def _export_html(self):
        rows_data = self._filtered_measurements()
        default_name = f"{self._default_report_stem(rows_data)}.html"
        title = t_bi("Export Report to HTML", "Eksportuj raport do HTML")
        final_path = self.studio._ask_save_path(self, title, default_name, t_bi("HTML Files (*.html)", "Pliki HTML (*.html)"), ".html")
        if final_path is None:
            return
        html_str = self.render_html_report(for_qpdf=False)
        try:
            _atomic_write(final_path, lambda f: f.write(html_str))
        except OSError as exc:
            self.studio._show_save_error(self, title, final_path, exc)
            return
        self.studio.status_bar.showMessage(t_bi(f"Exported HTML report: {final_path}", f"Wyeksportowano raport HTML: {final_path}"))
        QMessageBox.information(self, t_bi("HTML Export", "Eksport HTML"), t_bi(f"HTML report saved:\n{final_path}", f"Raport HTML został zapisany:\n{final_path}"))

    def export_charts_png(self, only_chart_key: Optional[str] = None, out_dir: Optional[str] = None, template_override: Optional[str] = None) -> int:
        """Eksportuje pojedyncze (oraz opcjonalnie zbiorcze) wykresy w formacie PNG do folderu o nazwie projektu."""
        rows_data = self._filtered_measurements()
        if not rows_data:
            if out_dir is None:
                QMessageBox.information(self, t_bi("PNG Export", "Eksport PNG"), t_bi("No measurements to export.", "Brak pomiarów do wyeksportowania."))
            return 0

        chart_keys = [only_chart_key] if only_chart_key else self._enabled_charts_in_order()
        if not chart_keys:
            if out_dir is None:
                QMessageBox.information(self, t_bi("PNG Export", "Eksport PNG"), t_bi("No charts selected for export.", "Nie zaznaczono żadnego wykresu do eksportu."))
            return 0

        if template_override is not None:
            tpl = template_override.strip()
        else:
            tpl, ok = QInputDialog.getText(
                self,
                t_bi("Export PNG Charts — Filename Template", "Eksport wykresów PNG — szablon nazwy"),
                t_bi("Filename template (variables: %Nr, %Name, %Chart, %CCT, %Lux, %Ra, %HEX, %Lampa, %Data):", "Szablon nazwy pliku (zmienne: %Nr, %Nazwa pomiaru, %Wykres, %CCT [K], %Lux [lx], %CRI Ra, %Kolor HEX, %Nazwa lampy, %Data):"),
                text=self.cfg.get("chart_filename_template", "%Nr_%Nazwa pomiaru_%Wykres_%CCT [K]K"),
            )
            if not ok or not tpl.strip():
                return 0
            tpl = tpl.strip()
            self.cfg["chart_filename_template"] = tpl

        if out_dir is None:
            init_proj_dir = self.studio._get_project_export_dir(create=False)
            init_existed = init_proj_dir.exists()
            init_proj_dir.mkdir(parents=True, exist_ok=True)
            chosen_dir = QFileDialog.getExistingDirectory(
                self,
                t_bi("Select base folder (or project folder) for PNG files", "Wybierz folder bazowy (lub folder projektu) dla plików PNG"),
                str(init_proj_dir),
            )
            if not chosen_dir:
                self.studio._cleanup_unused_project_dir(init_proj_dir, init_existed)
                return 0
            out_path = self.studio._get_project_export_dir(Path(chosen_dir), create=True)
            if out_path != init_proj_dir:
                self.studio._cleanup_unused_project_dir(init_proj_dir, init_existed)
            self.studio._remember_export_base_from_project_dir(out_path)
        else:
            out_path = self.studio._get_project_export_dir(Path(out_dir), create=True)

        out_dir = str(out_path)
        try:
            return self._write_charts_png(rows_data, chart_keys, tpl, out_path, quiet=template_override is not None)
        except OSError as exc:
            self.studio._show_save_error(self, t_bi("PNG Export", "Eksport PNG"), out_dir, exc)
            return 0

    def _write_charts_png(
        self, rows_data: List[MeasurementResult], chart_keys: List[str], tpl: str, out_path: Path, quiet: bool
    ) -> int:
        out_dir = str(out_path)
        dpi = 300
        saved_count = 0
        used_names: Dict[str, int] = {}

        def _unique_png_path(stem: str) -> Path:
            base = _sanitize_filename(stem)
            n = used_names.get(base.lower(), 0) + 1
            used_names[base.lower()] = n
            final_stem = base if n == 1 else f"{base}_{n}"
            return out_path / f"{final_stem}.png"

        for m in rows_data:
            for ck in chart_keys:
                c_lbl = self.cfg["charts"][ck]["label"]
                png_bytes = self._render_single_measurement_chart_png_bytes(ck, m, dpi=dpi)
                if not png_bytes:
                    continue
                stem = resolve_export_filename_template(
                    tpl,
                    self.studio,
                    m,
                    chart_label=c_lbl,
                    report_title=self.cfg["title"],
                    report_author=self.cfg["author"],
                    count=len(rows_data),
                    fallback_stem=f"{m.index}_{m.name}_{ck}",
                )
                _unique_png_path(stem).write_bytes(png_bytes)
                saved_count += 1

        if self.cfg.get("include_overview_charts") and len(rows_data) > 1:
            for ck in chart_keys:
                c_lbl = self.cfg["charts"][ck]["label"]
                png_bytes = self._render_combined_chart_png_bytes(ck, rows_data, dpi=dpi)
                if not png_bytes:
                    continue
                stem = resolve_export_filename_template(
                    tpl,
                    self.studio,
                    rows_data[0],
                    chart_label=f"Zbiorczy_{c_lbl}",
                    report_title=self.cfg["title"],
                    report_author=self.cfg["author"],
                    count=len(rows_data),
                    fallback_stem=f"Zbiorczy_{ck}",
                )
                _unique_png_path(stem).write_bytes(png_bytes)
                saved_count += 1

        self.studio.status_bar.showMessage(t_bi(f"Exported {saved_count} PNG charts to: {out_dir}", f"Wyeksportowano {saved_count} wykresów PNG do: {out_dir}"))
        if not quiet:
            QMessageBox.information(self, t_bi("PNG Export", "Eksport PNG"), t_bi(f"Saved {saved_count} PNG files in folder:\n{out_dir}", f"Zapisano {saved_count} plików PNG w folderze:\n{out_dir}"))
        return saved_count

    def _write_pdf_via_matplotlib_pdfpages(self, path: str, rows_data: List[MeasurementResult]) -> bool:
        """
        Generuje natywny wektorowy plik PDF A4 (matplotlib PdfPages, TrueType pdf.fonttype=42)
        z metadanymi projektu, opcjonalnym logo, zbiorczymi wykresami pod pierwszą tabelą
        oraz poprawnym zorder (wykresy zawsze nad białą ramką karty).
        """
        try:
            import textwrap
            import matplotlib.image as mpimg
            from matplotlib.backends.backend_pdf import PdfPages
            from matplotlib.lines import Line2D
            from matplotlib.patches import Rectangle

            is_land = "Landscape" in self.cfg.get("orientation", "Pozioma (Landscape)")
            page_w_in, page_h_in = (11.6929, 8.2677) if is_land else (8.2677, 11.6929)
            margin_mm = float(self.cfg.get("margins_mm", 12))
            margin_in = max(5.0, min(40.0, margin_mm)) / 25.4
            include_footer = bool(self.cfg.get("include_footer", True))
            footer_in = 0.24 if include_footer else 0.0

            mx = margin_in / page_w_in
            my = margin_in / page_h_in
            cw = 1.0 - 2.0 * mx
            cw_in = page_w_in - 2.0 * margin_in
            y_top_start = 1.0 - my
            y_bot_limit = (margin_in + footer_in) / page_h_in
            avail_h_in = (y_top_start - y_bot_limit) * page_h_in

            col_map = _report_col_map()
            cols = [c for c in self.cfg["columns"] if c in col_map]
            enabled_charts = self._enabled_charts_in_order()
            per_meas_pages = bool(self.cfg.get("per_measurement_pages", False))
            include_overview = bool(self.cfg.get("include_overview_page", True))
            include_overview_charts = bool(self.cfg.get("include_overview_charts", False))
            grp_mode = self.cfg.get("group_by", "Brak")

            logo_arr = None
            logo_p = self._project_logo_path()
            if logo_p is not None:
                try:
                    logo_arr = mpimg.imread(str(logo_p))
                except Exception:
                    logo_arr = None

            col_weights = {
                "index": 0.50, "name": 1.85, "color": 1.25, "timestamp": 1.05,
                "elapsed_s": 0.72, "qa": 0.68, "cct": 0.85, "cie_xy": 1.50,
                "cci": 0.75, "duv": 0.90, "lux": 0.92, "irradiance_ee": 0.95,
                "y_ratio": 0.92, "ppfd": 0.82, "mel_edi": 0.86, "ra": 0.72,
                "r9": 0.65, "tlci": 0.70, "ssi": 1.15, "tm30": 1.22, "wl": 1.15,
            }

            rc_pdf = {
                "pdf.fonttype": 42,
                "font.family": "DejaVu Sans",
                "axes.unicode_minus": False,
            }

            with matplotlib.rc_context(rc_pdf):
                page_figs: List[Figure] = []
                cur_fig: Optional[Figure] = None
                cur_y = y_top_start
                page_has_content = False

                def new_page():
                    nonlocal cur_fig, cur_y, page_has_content
                    fig = Figure(figsize=(page_w_in, page_h_in), dpi=300, facecolor="#FFFFFF")
                    page_figs.append(fig)
                    cur_fig = fig
                    cur_y = y_top_start
                    page_has_content = False
                    return fig

                def ensure_space(needed_in: float, force_new: bool = False):
                    nonlocal cur_fig, cur_y, page_has_content
                    if cur_fig is None:
                        new_page()
                        return
                    if force_new and page_has_content:
                        new_page()
                        return
                    need_norm = needed_in / page_h_in
                    if page_has_content and (cur_y - need_norm) < y_bot_limit:
                        new_page()

                def draw_page_header(
                    title_txt: str,
                    sub_txt: str,
                    swatch_hex: Optional[str] = None,
                    qa_badge: Optional[Tuple[str, str]] = None,
                    draw_logo: bool = False,
                ):
                    nonlocal cur_y, page_has_content
                    logo_reserve_in = 1.25 if (draw_logo and logo_arr is not None) else 0.0
                    title_fs = 12.5 if is_land else 11.5
                    chars_per_line = max(32, int((cw_in - logo_reserve_in) / ((title_fs * 0.56) / 72.0)))
                    title_lines = textwrap.wrap(title_txt, width=chars_per_line) or [title_txt]
                    sub_fs = 7.2 if is_land else 6.8
                    sub_chars = max(
                        48,
                        int((cw_in - logo_reserve_in - (0.18 if swatch_hex else 0.0) - (0.75 if qa_badge else 0.0)) / ((sub_fs * 0.53) / 72.0)),
                    )
                    sub_lines = textwrap.wrap(sub_txt, width=sub_chars) or [sub_txt]

                    h_in = max(0.55 if (draw_logo and logo_arr is not None) else 0.0, 0.21 * len(title_lines) + 0.145 * len(sub_lines) + 0.10)
                    ensure_space(h_in)
                    y_hdr_top = cur_y

                    for ln in title_lines:
                        cur_fig.text(mx, cur_y, ln, fontsize=title_fs, fontweight="bold", color="#111315", va="top", ha="left")
                        cur_y -= 0.21 / page_h_in
                    cur_y -= 0.02 / page_h_in

                    sub_x = mx
                    if swatch_hex:
                        sw_w = 0.11 / page_w_in
                        sw_h = 0.11 / page_h_in
                        cur_fig.patches.append(
                            Rectangle(
                                (mx, cur_y - sw_h * 0.95), sw_w, sw_h,
                                transform=cur_fig.transFigure, facecolor=swatch_hex, edgecolor="#333333", linewidth=0.5,
                            )
                        )
                        sub_x = mx + (0.15 / page_w_in)

                    for s_idx, sln in enumerate(sub_lines):
                        cur_fig.text(sub_x, cur_y, sln, fontsize=sub_fs, color="#4A5056", va="top", ha="left")
                        if qa_badge and s_idx == len(sub_lines) - 1:
                            b_txt, b_col = qa_badge
                            cur_fig.text(1.0 - mx, cur_y, f"QA: {b_txt}", fontsize=sub_fs + 0.2, fontweight="bold", color=b_col, va="top", ha="right")
                        cur_y -= 0.145 / page_h_in

                    if draw_logo and logo_arr is not None:
                        lh_in = min(0.52, h_in - 0.06)
                        lw_in = 1.15
                        ax_logo = cur_fig.add_axes([
                            1.0 - mx - (lw_in / page_w_in),
                            y_hdr_top - (lh_in / page_h_in),
                            lw_in / page_w_in,
                            lh_in / page_h_in,
                        ])
                        ax_logo.set_zorder(3)
                        ax_logo.imshow(logo_arr)
                        ax_logo.axis("off")

                    cur_y = min(cur_y, y_hdr_top - (h_in / page_h_in))
                    cur_y -= 0.06 / page_h_in
                    page_has_content = True

                def draw_text_card(heading: str, body_lines_raw: List[str], *, force_new: bool = False, swatch_hex: Optional[str] = None):
                    nonlocal cur_y, page_has_content
                    fs_h = 8.6
                    fs_b = 7.4
                    wrap_w = max(55, int((cw_in - 0.22) / ((fs_b * 0.55) / 72.0)))
                    wrapped_body: List[str] = []
                    for bl in body_lines_raw:
                        if bl and bl.strip():
                            wrapped_body.extend(textwrap.wrap(bl.strip(), width=wrap_w))
                    pad_in = 0.09
                    h_in = pad_in * 2.0 + (0.17 if heading else 0.0) + 0.145 * len(wrapped_body)
                    ensure_space(h_in + 0.08, force_new=force_new)
                    y_box_top = cur_y
                    y_box_bot = cur_y - (h_in / page_h_in)
                    cur_fig.patches.append(
                        Rectangle(
                            (mx, y_box_bot), cw, h_in / page_h_in,
                            transform=cur_fig.transFigure, facecolor="#FFFFFF", edgecolor="#CFD4DA", linewidth=0.7, zorder=0.2,
                        )
                    )
                    ty = y_box_top - (pad_in / page_h_in)
                    tx = mx + (0.10 / page_w_in)
                    if heading:
                        if swatch_hex:
                            sw_w = 0.10 / page_w_in
                            sw_h = 0.10 / page_h_in
                            cur_fig.patches.append(
                                Rectangle(
                                    (tx, ty - sw_h * 0.95), sw_w, sw_h,
                                    transform=cur_fig.transFigure, facecolor=swatch_hex, edgecolor="#333333", linewidth=0.5,
                                )
                            )
                            cur_fig.text(tx + 0.14 / page_w_in, ty, heading, fontsize=fs_h, fontweight="bold", color="#111315", va="top", ha="left")
                        else:
                            cur_fig.text(tx, ty, heading, fontsize=fs_h, fontweight="bold", color="#111315", va="top", ha="left")
                        ty -= 0.17 / page_h_in
                    for wln in wrapped_body:
                        cur_fig.text(tx, ty, wln, fontsize=fs_b, color="#1A1C1E", va="top", ha="left")
                        ty -= 0.145 / page_h_in
                    cur_y = y_box_bot - (0.09 / page_h_in)
                    page_has_content = True

                def draw_table_section(m_list: List[MeasurementResult], heading: Optional[str], grouped_mode: str):
                    nonlocal cur_y, page_has_content
                    if not cols:
                        return
                    n_cols = len(cols)
                    if n_cols <= 9:
                        fs_tbl = 7.2 if is_land else 6.6
                    elif n_cols <= 13:
                        fs_tbl = 6.6 if is_land else 5.8
                    elif n_cols <= 17:
                        fs_tbl = 5.9 if is_land else 5.0
                    else:
                        fs_tbl = 5.3 if is_land else 4.5

                    raw_w = [col_weights.get(ck, 0.9) for ck in cols]
                    tot_w = sum(raw_w) or 1.0
                    col_w_in = [cw_in * (w / tot_w) for w in raw_w]
                    col_w_norm = [w / page_w_in for w in col_w_in]
                    col_x_norm = []
                    acc_x = mx
                    for wn in col_w_norm:
                        col_x_norm.append(acc_x)
                        acc_x += wn

                    flat_rows: List[Tuple[str, object]] = []
                    if not m_list:
                        flat_rows.append(("empty", t_bi("No measurements matching the filter criteria.", "Brak pomiarów spełniających kryteria filtru.")))
                    else:
                        grouped: Dict[str, List[MeasurementResult]] = {}
                        for m in m_list:
                            if grouped_mode == "Pomiar":
                                gk = f"{m.name} (#{m.index})"
                            elif grouped_mode.startswith("Typ danych"):
                                gk = t_bi("All measurements", "Wszystkie pomiary")
                            elif grouped_mode == "Status QA (PASS / FAIL)":
                                gk = qa_label(m, t_bi("QA not evaluated", "Bez oceny QA"))
                            elif grouped_mode == "Źródło pomiaru":
                                gk = m.source_label
                            else:
                                gk = "__ALL__"
                            grouped.setdefault(gk, []).append(m)
                        for gk, grp_items in grouped.items():
                            if grouped_mode != "Brak":
                                flat_rows.append(("group", f"{gk} ({len(grp_items)})"))
                            for m in grp_items:
                                flat_rows.append(("data", m))

                    hdr_row_h_in = 0.27
                    data_row_h_in = 0.195
                    title_h_in = 0.19 if heading else 0.0

                    wrapped_hdrs: List[str] = []
                    for ck, w_in in zip(cols, col_w_in):
                        lbl = col_map[ck]
                        max_ch = max(4, int((w_in - 0.04) / ((fs_tbl * 0.56) / 72.0)))
                        if len(lbl) > max_ch and " " in lbl:
                            lines_h = textwrap.wrap(lbl, width=max_ch)
                            wrapped_hdrs.append("\n".join(lines_h[:2]))
                        else:
                            wrapped_hdrs.append(self._truncate_text_for_width(lbl, max(0.25, w_in - 0.04), fs_tbl))

                    idx_row = 0
                    first_chunk = True
                    while idx_row < len(flat_rows):
                        min_chunk_h = (title_h_in if first_chunk else (0.19 if heading else 0.0)) + hdr_row_h_in + data_row_h_in + 0.08
                        ensure_space(min_chunk_h)
                        avail_now_in = (cur_y - y_bot_limit) * page_h_in
                        cur_title_h = (0.19 if heading else 0.0)
                        max_fit_rows = max(1, int((avail_now_in - cur_title_h - hdr_row_h_in - 0.08) / data_row_h_in))
                        chunk = flat_rows[idx_row : idx_row + max_fit_rows]
                        idx_row += len(chunk)

                        if heading:
                            hdg_txt = heading if first_chunk else f"{heading} ({t_bi('cont.', 'cd.')})"
                            cur_fig.text(mx, cur_y, hdg_txt, fontsize=8.8, fontweight="bold", color="#111315", va="top", ha="left")
                            cur_y -= cur_title_h / page_h_in
                        first_chunk = False

                        y_r_top = cur_y
                        y_r_bot = y_r_top - (hdr_row_h_in / page_h_in)
                        for h_txt, x_n, w_n in zip(wrapped_hdrs, col_x_norm, col_w_norm):
                            cur_fig.patches.append(
                                Rectangle(
                                    (x_n, y_r_bot), w_n, hdr_row_h_in / page_h_in,
                                    transform=cur_fig.transFigure, facecolor="#F1F3F5", edgecolor="#CFD4DA", linewidth=0.55,
                                )
                            )
                            cur_fig.text(
                                x_n + w_n * 0.5, 0.5 * (y_r_top + y_r_bot), h_txt,
                                fontsize=fs_tbl, fontweight="bold", color="#111315", ha="center", va="center", linespacing=1.05,
                            )
                        cur_y = y_r_bot

                        for r_local, (rk, rval) in enumerate(chunk):
                            y_r_top = cur_y
                            y_r_bot = y_r_top - (data_row_h_in / page_h_in)
                            if rk in ("group", "empty"):
                                bg = "#E9ECEF" if rk == "group" else "#FFFFFF"
                                cur_fig.patches.append(
                                    Rectangle(
                                        (mx, y_r_bot), cw, data_row_h_in / page_h_in,
                                        transform=cur_fig.transFigure, facecolor=bg, edgecolor="#CFD4DA", linewidth=0.5,
                                    )
                                )
                                cur_fig.text(
                                    mx + 0.08 / page_w_in, 0.5 * (y_r_top + y_r_bot), str(rval),
                                    fontsize=fs_tbl, fontweight="bold" if rk == "group" else "normal",
                                    color="#111315", ha="left", va="center",
                                )
                            else:
                                m = rval
                                bg_row = "#FFFFFF" if (r_local % 2 == 0) else "#F8F9FA"
                                col_hex = self.studio._measurement_color(m)
                                for ck, x_n, w_n, w_in in zip(cols, col_x_norm, col_w_norm, col_w_in):
                                    cur_fig.patches.append(
                                        Rectangle(
                                            (x_n, y_r_bot), w_n, data_row_h_in / page_h_in,
                                            transform=cur_fig.transFigure, facecolor=bg_row, edgecolor="#CFD4DA", linewidth=0.45,
                                        )
                                    )
                                    val_str = self._cell_value_for_col(m, ck)
                                    if ck == "color":
                                        sw_in = min(0.085, w_in * 0.16)
                                        sw_w = sw_in / page_w_in
                                        sw_h = sw_in / page_h_in
                                        sx = x_n + (0.035 / page_w_in)
                                        sy = 0.5 * (y_r_top + y_r_bot) - sw_h * 0.5
                                        cur_fig.patches.append(
                                            Rectangle(
                                                (sx, sy), sw_w, sw_h,
                                                transform=cur_fig.transFigure, facecolor=col_hex, edgecolor="#333333", linewidth=0.45,
                                            )
                                        )
                                        txt_fit = self._truncate_text_for_width(val_str, max(0.20, w_in - sw_in - 0.07), fs_tbl)
                                        cur_fig.text(
                                            sx + sw_w + (0.025 / page_w_in), 0.5 * (y_r_top + y_r_bot), txt_fit,
                                            fontsize=fs_tbl, color="#1A1C1E", ha="left", va="center",
                                        )
                                    elif ck == "qa":
                                        q_col = {True: "#137333", False: "#C5221F"}.get(m.qa_pass, "#5F6368")
                                        cur_fig.text(
                                            x_n + w_n * 0.5, 0.5 * (y_r_top + y_r_bot), val_str,
                                            fontsize=fs_tbl, fontweight="bold", color=q_col, ha="center", va="center",
                                        )
                                    else:
                                        txt_fit = self._truncate_text_for_width(val_str, max(0.18, w_in - 0.05), fs_tbl)
                                        cur_fig.text(
                                            x_n + w_n * 0.5, 0.5 * (y_r_top + y_r_bot), txt_fit,
                                            fontsize=fs_tbl, color="#1A1C1E", ha="center", va="center",
                                        )
                            cur_y = y_r_bot

                        cur_y -= 0.11 / page_h_in
                        page_has_content = True

                def draw_chart_specs(
                    specs: List[Tuple[str, str, Optional[MeasurementResult], List[MeasurementResult], int, int, str, str]],
                    force_first_new_page: bool = False,
                ):
                    nonlocal cur_y, page_has_content
                    if not specs:
                        return
                    packed_rows = []
                    cur_r = []
                    cur_w = 0
                    cur_np = False
                    for sp in specs:
                        kind, label, m_one, r_list, w_pct, h_px, align, placement = sp
                        if placement == "Nowa strona":
                            if cur_r:
                                packed_rows.append((cur_np, cur_r))
                                cur_r = []
                                cur_w = 0
                            cur_np = True
                            cur_r = [(kind, label, m_one, r_list, w_pct, h_px, align)]
                            cur_w = w_pct
                            continue
                        if placement == "Nowy wiersz" or (cur_r and cur_w + w_pct > 100):
                            if cur_r:
                                packed_rows.append((cur_np, cur_r))
                            cur_np = False
                            cur_r = [(kind, label, m_one, r_list, w_pct, h_px, align)]
                            cur_w = w_pct
                        else:
                            cur_r.append((kind, label, m_one, r_list, w_pct, h_px, align))
                            cur_w += w_pct
                    if cur_r:
                        packed_rows.append((cur_np, cur_r))

                    gap_x_in = 0.12
                    gap_y_in = 0.12
                    card_hdr_in = 0.22

                    for r_idx, (row_np, r_items) in enumerate(packed_rows):
                        max_h_px = max(it[5] for it in r_items)
                        card_h_in = max(1.75, min(avail_h_in * 0.94, (max_h_px / 96.0) * 1.05 + card_hdr_in))
                        ensure_space(card_h_in + gap_y_in, force_new=(row_np or (force_first_new_page and r_idx == 0)))

                        rem_in = (cur_y - y_bot_limit) * page_h_in - 0.04
                        if card_h_in > rem_in and rem_in >= 1.5:
                            card_h_in = rem_in

                        card_h_norm = card_h_in / page_h_in
                        y_card_top = cur_y
                        y_card_bot = y_card_top - card_h_norm

                        n_cards = len(r_items)
                        tot_pct = sum(it[4] for it in r_items)
                        scale_pct = (100.0 / tot_pct) if tot_pct > 100 else 1.0
                        avail_cards_w_in = cw_in - gap_x_in * max(0, n_cards - 1)
                        widths_in = [avail_cards_w_in * ((it[4] * scale_pct) / 100.0) for it in r_items]

                        if n_cards == 1 and tot_pct < 100:
                            al = r_items[0][6]
                            if al == "Lewo":
                                start_x_in = margin_in
                            elif al == "Prawo":
                                start_x_in = page_w_in - margin_in - widths_in[0]
                            else:
                                start_x_in = margin_in + 0.5 * (cw_in - widths_in[0])
                        else:
                            start_x_in = margin_in

                        x_cursor_in = start_x_in
                        for (kind, label, m_one, r_list, w_pct, h_px, align), card_w_in in zip(r_items, widths_in):
                            cx0 = x_cursor_in / page_w_in
                            cw_n = card_w_in / page_w_in

                            cur_fig.patches.append(
                                Rectangle(
                                    (cx0, y_card_bot), cw_n, card_h_norm,
                                    transform=cur_fig.transFigure, facecolor="#FFFFFF", edgecolor="#CFD4DA",
                                    linewidth=0.75, zorder=0.2,
                                )
                            )
                            lbl_fit = self._truncate_text_for_width(label, max(0.5, card_w_in - 0.16), 7.5)
                            cur_fig.text(
                                cx0 + (0.08 / page_w_in), y_card_top - (0.06 / page_h_in), lbl_fit,
                                fontsize=7.5, fontweight="bold", color="#111315", va="top", ha="left",
                            )

                            inner_y0 = y_card_bot + (0.05 / page_h_in)
                            inner_h = max(0.02, card_h_norm - ((card_hdr_in + 0.06) / page_h_in))
                            inner_x0 = cx0 + (0.04 / page_w_in)
                            inner_w = max(0.02, cw_n - (0.08 / page_w_in))

                            if m_one is not None:
                                is_cmp = card_w_in < 4.5
                                pad_l = min((0.48 if is_cmp else 0.56) / page_w_in, inner_w * 0.28)
                                pad_r = min(0.10 / page_w_in, inner_w * 0.14)
                                pad_b = min((0.36 if is_cmp else 0.40) / page_h_in, inner_h * 0.28)
                                pad_t = min(0.22 / page_h_in, inner_h * 0.22)
                                ax = cur_fig.add_axes([
                                    inner_x0 + pad_l, inner_y0 + pad_b,
                                    max(0.01, inner_w - pad_l - pad_r), max(0.01, inner_h - pad_b - pad_t),
                                ])
                                ax.set_zorder(2)
                                ok = self._draw_single_chart_on_ax(ax, kind, m_one, compact=is_cmp, show_title=True)
                                if not ok:
                                    cur_fig.delaxes(ax)
                            else:
                                self._draw_combined_chart_on_box(
                                    cur_fig, (inner_x0, inner_y0, inner_w, inner_h),
                                    kind, r_list, compact=(card_w_in < 4.8),
                                )

                            x_cursor_in += card_w_in + gap_x_in

                        cur_y = y_card_bot - (gap_y_in / page_h_in)
                        page_has_content = True

                def push_combined_overview_pdf(force_pg: bool = False):
                    if not (rows_data and enabled_charts):
                        return
                    specs = []
                    for ck in enabled_charts:
                        ci = self.cfg["charts"][ck]
                        specs.append((ck, ci["label"], None, rows_data, ci["width_pct"], ci["height_px"], ci["align"], ci["placement"]))
                    draw_chart_specs(specs, force_first_new_page=force_pg)

                def append_overview_pdf():
                    draw_page_header(
                        self.cfg["title"],
                        f"{self.cfg['subtitle']} | {t_bi('Author', 'Autor')}: {self.cfg['author']} | {t_bi('Measurements in report', 'Pomiarów w raporcie')}: {len(rows_data)}",
                        draw_logo=True,
                    )
                    meta_rows = self._project_metadata_rows()
                    if meta_rows:
                        pairs = []
                        for i_m in range(0, len(meta_rows), 2):
                            k1, v1 = meta_rows[i_m]
                            if i_m + 1 < len(meta_rows):
                                k2, v2 = meta_rows[i_m + 1]
                                pairs.append(f"{k1}: {v1}   |   {k2}: {v2}")
                            else:
                                pairs.append(f"{k1}: {v1}")
                        draw_text_card(t_bi("Project & Luminaire Parameters", "Projekt i parametry oprawy"), pairs)

                    if self.cfg.get("notes"):
                        draw_text_card(t_bi("Notes", "Uwagi"), [str(self.cfg["notes"])])
                    if self.cfg["sections"]["summary"]["enabled"]:
                        base_txt = (
                            f"{self.studio.baseline_result.name} ({self.studio.baseline_result.lux:.1f} lx, {self.studio.baseline_result.cct:.0f} K)"
                            if self.studio.baseline_result is not None
                            else t_bi("None", "Brak")
                        )
                        draw_text_card(
                            self.cfg["sections"]["summary"]["label"],
                            [f"{t_bi('Filtered measurements', 'Liczba pomiarów po filtracji')}: {len(rows_data)}   |   {t_bi('Baseline', 'Wzorzec (Baseline)')}: {base_txt}"],
                        )

                    def push_tbl():
                        if self.cfg["sections"]["table"]["enabled"] and cols:
                            draw_table_section(rows_data, self.cfg["sections"]["table"]["label"], grp_mode)

                    def push_charts():
                        if not (rows_data and enabled_charts):
                            return
                        ch_pos = self.cfg.get("charts_position", "Pod tabelą")
                        force_pg_first = (ch_pos == "Osobna strona po tabeli")
                        if grp_mode == "Pomiar":
                            for m_i, m in enumerate(rows_data):
                                col_hex = self.studio._measurement_color(m)
                                draw_text_card(
                                    f"{m.name} (#{m.index}) — CCT: {m.cct:.0f} K | Lux: {m.lux:.1f} lx | Ra: {_fmt_opt(m.ra, '.1f')}",
                                    [], force_new=(force_pg_first and m_i == 0), swatch_hex=col_hex,
                                )
                                specs = [
                                    (ck, self.cfg["charts"][ck]["label"], m, rows_data,
                                     self.cfg["charts"][ck]["width_pct"], self.cfg["charts"][ck]["height_px"],
                                     self.cfg["charts"][ck]["align"], self.cfg["charts"][ck]["placement"])
                                    for ck in enabled_charts
                                ]
                                draw_chart_specs(specs)
                        elif str(grp_mode).startswith("Typ danych"):
                            for g_i, ck in enumerate(enabled_charts):
                                ci = self.cfg["charts"][ck]
                                draw_text_card(
                                    f"{ci['label']} ({len(rows_data)})",
                                    [], force_new=(ci["placement"] == "Nowa strona" or (force_pg_first and g_i == 0)),
                                )
                                pl_item = "Obok poprzedniego" if ci["placement"] == "Nowa strona" else ci["placement"]
                                specs = [
                                    (ck, f"{ci['label']} — {m.name} (#{m.index})", m, rows_data,
                                     ci["width_pct"], ci["height_px"], ci["align"], pl_item)
                                    for m in rows_data
                                ]
                                draw_chart_specs(specs)
                        else:
                            push_combined_overview_pdf(force_pg=force_pg_first)

                    if per_meas_pages:
                        push_tbl()
                        if include_overview_charts:
                            push_combined_overview_pdf(force_pg=False)
                    else:
                        if self.cfg.get("charts_position") == "Nad tabelą":
                            push_charts()
                            push_tbl()
                            if include_overview_charts:
                                push_combined_overview_pdf(force_pg=False)
                        else:
                            push_tbl()
                            if include_overview_charts and (grp_mode == "Pomiar" or str(grp_mode).startswith("Typ danych")):
                                push_combined_overview_pdf(force_pg=False)
                            push_charts()

                    if self.cfg["sections"]["qa_trend"]["enabled"]:
                        draw_text_card(
                            self.cfg["sections"]["qa_trend"]["label"],
                            [self.studio.lbl_series_stats.text(), self.studio.lbl_qa_details.text()],
                        )
                    if self.cfg["sections"]["ies"]["enabled"]:
                        draw_text_card(
                            self.cfg["sections"]["ies"]["label"],
                            [self.studio.lbl_ies_summary.text()],
                        )
                    for blk in self.cfg.get("custom_blocks", []):
                        draw_text_card(
                            blk.get("heading") or t_bi("Block", "Blok"),
                            [blk.get("text") or ""],
                            force_new=bool(blk.get("page_break_before", False)),
                        )

                if per_meas_pages and rows_data:
                    if include_overview:
                        append_overview_pdf()
                    for m_idx, m in enumerate(rows_data):
                        if page_has_content or cur_fig is None:
                            new_page()
                        col_hex = self.studio._measurement_color(m)
                        qa_lbl = qa_label(m, "—")
                        qa_col = {True: "#137333", False: "#C5221F"}.get(m.qa_pass, "#5F6368")
                        sub_line = (
                            f"{t_bi('Measurement', 'Pomiar')} #{m.index} ({m_idx + 1}/{len(rows_data)}) | {t_bi('Time', 'Czas')}: {m.timestamp} | "
                            f"CCT: {m.cct:.0f} K | Δuv: {m.duv:+.4f} | CCI: {m.cci_text} | "
                            f"Lux: {m.lux:.1f} lx | Ee: {m.irradiance_mw_m2:.1f} mW/m²"
                        )
                        draw_page_header(
                            f"{self.cfg['title']} — {m.name}",
                            sub_line, swatch_hex=col_hex, qa_badge=(qa_lbl, qa_col), draw_logo=False,
                        )

                        def _m_tbl():
                            if self.cfg["sections"]["table"]["enabled"] and cols:
                                draw_table_section([m], None, "Brak")

                        def _m_charts():
                            if not enabled_charts:
                                return
                            specs = [
                                (ck, self.cfg["charts"][ck]["label"], m, [m],
                                 self.cfg["charts"][ck]["width_pct"], self.cfg["charts"][ck]["height_px"],
                                 self.cfg["charts"][ck]["align"], self.cfg["charts"][ck]["placement"])
                                for ck in enabled_charts
                            ]
                            draw_chart_specs(specs, force_first_new_page=(self.cfg.get("charts_position") == "Osobna strona po tabeli"))

                        if self.cfg.get("charts_position") == "Nad tabelą":
                            _m_charts()
                            _m_tbl()
                        else:
                            _m_tbl()
                            _m_charts()
                else:
                    append_overview_pdf()

                if not page_figs:
                    new_page()

                total_pages = len(page_figs)
                ts_now = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
                with PdfPages(path) as pdf:
                    for p_idx, fig in enumerate(page_figs):
                        if include_footer:
                            y_line = (margin_in + footer_in - 0.04) / page_h_in
                            fig.lines.append(
                                Line2D([mx, 1.0 - mx], [y_line, y_line], transform=fig.transFigure, color="#D8DCE0", linewidth=0.6)
                            )
                            fig.text(
                                mx, (margin_in + 0.04) / page_h_in,
                                f"{t_bi('Generated in SekonicLAB', 'Wygenerowano w SekonicLAB')} • {ts_now}",
                                fontsize=7.0, color="#5F6368", ha="left", va="bottom",
                            )
                            fig.text(
                                1.0 - mx, (margin_in + 0.04) / page_h_in,
                                f"{t_bi('Page', 'Strona')} {p_idx + 1} / {total_pages}",
                                fontsize=7.2, fontweight="bold", color="#4A5056", ha="right", va="bottom",
                            )
                        pdf.savefig(fig, facecolor="#FFFFFF", dpi=300)
                        fig.clear()

            return Path(path).exists() and Path(path).stat().st_size > 0
        except Exception:
            return False

    def _write_pdf_via_qpdfwriter(self, path: str, html_str: str) -> bool:
        try:
            from PySide6.QtGui import QPdfWriter, QTextDocument, QPageLayout, QPageSize
            from PySide6.QtCore import QMarginsF, QSizeF

            writer = QPdfWriter(path)
            is_land = "Landscape" in self.cfg.get("orientation", "Pozioma (Landscape)")
            orientation = QPageLayout.Landscape if is_land else QPageLayout.Portrait
            margin_mm = float(self.cfg.get("margins_mm", 12))
            layout = QPageLayout(
                QPageSize(QPageSize.A4),
                orientation,
                QMarginsF(margin_mm, margin_mm, margin_mm, margin_mm),
                QPageLayout.Millimeter,
            )
            writer.setPageLayout(layout)
            writer.setResolution(300)

            paint_pt = layout.paintRectPoints()
            doc = QTextDocument()
            doc.setDocumentMargin(0.0)
            doc.setPageSize(QSizeF(paint_pt.width(), paint_pt.height()))
            doc.setHtml(html_str)
            doc.print_(writer)
            return Path(path).exists() and Path(path).stat().st_size > 0
        except Exception:
            return False

    def _write_pdf_via_reportlab(self, path: str, rows_data: List[MeasurementResult]) -> bool:
        try:
            from reportlab.lib import colors
            from reportlab.lib.pagesizes import A4, landscape, portrait
            from reportlab.lib.units import mm
            from reportlab.platypus import SimpleDocTemplate, Paragraph, Spacer, Table, TableStyle, Image as RLImage, PageBreak
            from reportlab.lib.styles import getSampleStyleSheet

            is_land = "Landscape" in self.cfg.get("orientation", "Pozioma (Landscape)")
            base_sz = landscape(A4) if is_land else portrait(A4)
            margin_pt = float(self.cfg.get("margins_mm", 12)) * mm
            avail_w = base_sz[0] - 2 * margin_pt
            avail_h = base_sz[1] - 2 * margin_pt

            doc = SimpleDocTemplate(
                path,
                pagesize=base_sz,
                leftMargin=margin_pt,
                rightMargin=margin_pt,
                topMargin=margin_pt,
                bottomMargin=margin_pt,
            )
            styles = getSampleStyleSheet()
            col_map = _report_col_map()
            cols = [c for c in self.cfg["columns"] if c in col_map]
            enabled_charts = self._enabled_charts_in_order()
            story = []

            def build_rl_table(m_list: List[MeasurementResult]):
                tbl_rows = [[col_map[c] for c in cols]]
                for m in m_list:
                    tbl_rows.append([self._cell_value_for_col(m, c) for c in cols])
                col_w = max(24.0, avail_w / max(1, len(cols)))
                t = Table(tbl_rows, colWidths=[col_w] * len(cols), repeatRows=1)
                t.setStyle(TableStyle([
                    ("BACKGROUND", (0, 0), (-1, 0), colors.HexColor("#F1F3F5")),
                    ("TEXTCOLOR", (0, 0), (-1, 0), colors.HexColor("#111315")),
                    ("FONTSIZE", (0, 0), (-1, -1), 6.8),
                    ("GRID", (0, 0), (-1, -1), 0.4, colors.HexColor("#CFD4DA")),
                    ("ALIGN", (0, 0), (-1, -1), "CENTER"),
                    ("ROWBACKGROUNDS", (0, 1), (-1, -1), [colors.HexColor("#FFFFFF"), colors.HexColor("#F8F9FA")]),
                ]))
                return t

            def append_rl_charts(m_target: Optional[MeasurementResult]):
                if not enabled_charts or not rows_data:
                    return
                if self.cfg.get("charts_position") == "Osobna strona po tabeli":
                    story.append(PageBreak())
                row_imgs: List[Tuple[RLImage, float]] = []
                row_w_pct = 0

                def flush_rl_row():
                    nonlocal row_imgs, row_w_pct
                    if not row_imgs:
                        return
                    if len(row_imgs) == 1:
                        story.append(row_imgs[0][0])
                    else:
                        t_ch = Table([[im for im, _ in row_imgs]], colWidths=[w for _, w in row_imgs])
                        t_ch.setStyle(TableStyle([
                            ("VALIGN", (0, 0), (-1, -1), "TOP"),
                            ("ALIGN", (0, 0), (-1, -1), "CENTER"),
                            ("LEFTPADDING", (0, 0), (-1, -1), 2),
                            ("RIGHTPADDING", (0, 0), (-1, -1), 2),
                        ]))
                        story.append(t_ch)
                    story.append(Spacer(1, 6))
                    row_imgs = []
                    row_w_pct = 0

                for ck in enabled_charts:
                    ci = self.cfg["charts"][ck]
                    png_bytes = (
                        self._render_single_measurement_chart_png_bytes(ck, m_target, dpi=300)
                        if m_target is not None
                        else self._render_combined_chart_png_bytes(ck, rows_data, dpi=300)
                    )
                    if not png_bytes:
                        continue
                    w_pct = int(ci.get("width_pct", 50))
                    h_pt = min(avail_h * 0.72, float(ci.get("height_px", 230)) * 0.75)
                    w_pt = max(80.0, avail_w * (w_pct / 100.0) - 6.0)
                    img = RLImage(io.BytesIO(png_bytes), width=w_pt, height=h_pt)
                    pl = ci.get("placement", "Obok poprzedniego")
                    if pl == "Nowa strona":
                        flush_rl_row()
                        story.append(PageBreak())
                    elif pl == "Nowy wiersz" or (row_imgs and row_w_pct + w_pct > 100):
                        flush_rl_row()
                    row_imgs.append((img, w_pt + 6.0))
                    row_w_pct += w_pct
                flush_rl_row()

            per_meas = bool(self.cfg.get("per_measurement_pages", False))
            include_ov = bool(self.cfg.get("include_overview_page", True))

            if (not per_meas) or include_ov:
                story.append(Paragraph(_xml_escape(str(self.cfg.get("title") or t_bi("Measurement Report", "Raport Pomiarowy"))), styles["Title"]))
                story.append(Paragraph(
                    _xml_escape(f"{self.cfg.get('subtitle', '')} | {t_bi('Author', 'Autor')}: {self.cfg.get('author', '')} | {t_bi('Measurements', 'Pomiarów')}: {len(rows_data)}"),
                    styles["Normal"],
                ))
                story.append(Spacer(1, 8))
                if self.cfg.get("notes"):
                    story.append(Paragraph(_xml_escape(f"{t_bi('Notes', 'Uwagi')}: {self.cfg.get('notes')}"), styles["Normal"]))
                    story.append(Spacer(1, 6))

                if self.cfg["sections"]["table"]["enabled"] and cols:
                    story.append(Paragraph(_xml_escape(str(self.cfg["sections"]["table"]["label"])), styles["Heading2"]))
                    story.append(Spacer(1, 4))
                    story.append(build_rl_table(rows_data))
                    story.append(Spacer(1, 10))

                if not per_meas:
                    append_rl_charts(None)

                for blk in self.cfg.get("custom_blocks", []):
                    if blk.get("page_break_before"):
                        story.append(PageBreak())
                    story.append(Paragraph(_xml_escape(str(blk.get("heading") or t_bi("Block", "Blok"))), styles["Heading3"]))
                    story.append(Paragraph(_xml_escape(str(blk.get("text") or "")), styles["Normal"]))
                    story.append(Spacer(1, 6))

            if per_meas and rows_data:
                for m_idx, m in enumerate(rows_data):
                    if story:
                        story.append(PageBreak())
                    story.append(Paragraph(_xml_escape(f"{self.cfg.get('title') or t_bi('Report', 'Raport')} — {m.name} (#{m.index})"), styles["Heading2"]))
                    story.append(Paragraph(
                        _xml_escape(f"CCT: {m.cct:.0f} K | Δuv: {m.duv:+.4f} | CCI: {m.cci_text} | Lux: {m.lux:.1f} lx | Ee: {m.irradiance_mw_m2:.1f} mW/m²"),
                        styles["Normal"],
                    ))
                    story.append(Spacer(1, 6))
                    if self.cfg["sections"]["table"]["enabled"] and cols:
                        story.append(build_rl_table([m]))
                        story.append(Spacer(1, 8))
                    append_rl_charts(m)

            doc.build(story)
            return Path(path).exists() and Path(path).stat().st_size > 0
        except Exception:
            return False

    def _export_pdf(self):
        rows_data = self._filtered_measurements()
        default_name = f"{self._default_report_stem(rows_data)}.pdf"
        title = t_bi("Export Report to PDF", "Eksportuj raport do PDF")
        path = self.studio._ask_save_path(self, title, default_name, t_bi("PDF Files (*.pdf)", "Pliki PDF (*.pdf)"), ".pdf")
        if path is None:
            return

        if hasattr(self.studio, "flush_dirty_charts"):
            self.studio.flush_dirty_charts(sync=True)

        # Raport powstaje obok i dopiero gotowy zastępuje plik docelowy. Dzięki temu otwarty w czytniku
        # PDF daje zrozumiały komunikat, a stary plik nie udaje świeżo zapisanego.
        dest = Path(path)
        tmp = dest.with_name(f".{dest.stem[:60]}.{secrets.token_hex(4)}.pdf")
        try:
            if self._render_pdf(str(tmp), rows_data):
                os.replace(tmp, dest)
                self.studio.status_bar.showMessage(t_bi(f"Exported PDF report: {path}", f"Wyeksportowano raport PDF: {path}"))
                QMessageBox.information(self, t_bi("PDF Export", "Eksport PDF"), t_bi(f"PDF report saved:\n{path}", f"Raport PDF został zapisany:\n{path}"))
                return
            html_fallback = str(dest.with_suffix(".html"))
            html_str = self.render_html_report(for_qpdf=False)
            _atomic_write(html_fallback, lambda f: f.write(html_str))
        except OSError as exc:
            self.studio._show_save_error(self, title, path, exc)
            return
        finally:
            try:
                tmp.unlink(missing_ok=True)
            except OSError:
                pass
        QMessageBox.information(
            self,
            t_bi("Export to PDF", "Eksport do PDF"),
            t_bi(
                f"Could not render PDF directly in this environment.\nHTML report saved to:\n{html_fallback}\n\nOpen it in a browser and print to PDF (Ctrl+P -> Save as PDF).",
                f"Nie udało się wyrenderować pliku PDF bezpośrednio w bieżącym środowisku.\nZapisano gotowy raport HTML pod adresem:\n{html_fallback}\n\nMożesz go otworzyć w przeglądarce i zapisać jako PDF (Ctrl+P -> Zapisz jako PDF).",
            ),
        )

    def _render_pdf(self, path: str, rows_data: List[MeasurementResult]) -> bool:
        """Kolejne sposoby zapisu PDF, od wektorowego matplotlib po QTextDocument."""
        if self._write_pdf_via_matplotlib_pdfpages(path, rows_data):
            return True
        try:
            import weasyprint  # type: ignore
            weasyprint.HTML(string=self.render_html_report(for_qpdf=False)).write_pdf(path)
            return True
        except Exception:
            pass
        if self._write_pdf_via_reportlab(path, rows_data):
            return True
        return self._write_pdf_via_qpdfwriter(path, self.render_html_report(for_qpdf=True))


ReportDesignerDialog = ReportDesignerWidget



# ==============================================================================
# MENEDŻER STEROWNIKÓW USB WINDOWS (WINUSB <-> ORYGINALNY STEROWNIK, BEZ ZADIGA)
# ==============================================================================
class SekonicWindowsDriverManager:
    r"""
    Dwukierunkowa podmiana sterownika Sekonic C-800 (VID_0A41&PID_7003) na Windows
    bez użycia zewnętrznego programu Zadig:
    - Instalacja wbudowanego, podpisanego przez Microsoft sterownika WinUSB (C:\Windows\INF\winusb.inf)
      poprzez natywne Windows SetupAPI (setupapi.dll + newdev.dll).
    - Automatyczna kopia zapasowa oryginalnego sterownika (metadane + pnputil /export-driver)
      oraz możliwość jego przywrócenia jednym kliknięciem.
    """

    VID_PID_FILTER = "USB\\VID_0A41&PID_7003"

    @classmethod
    def backup_dir(cls) -> Path:
        d = _app_base_dir() / "driver_backup"
        try:
            d.mkdir(parents=True, exist_ok=True)
        except Exception:
            pass
        return d

    @classmethod
    def backup_meta_path(cls) -> Path:
        return cls.backup_dir() / "original_driver.json"

    @classmethod
    def is_admin(cls) -> bool:
        if sys.platform != "win32":
            return False
        try:
            import ctypes
            return bool(ctypes.windll.shell32.IsUserAnAdmin())
        except Exception:
            return False

    @classmethod
    def get_backup_info(cls) -> Optional[dict]:
        try:
            data = _safe_read_json_file(cls.backup_meta_path(), max_bytes=MAX_CONFIG_FILE_BYTES)
            return data if isinstance(data, dict) else None
        except Exception:
            return None

    @classmethod
    def detect_device(cls) -> dict:
        """Wykrywa status Sekonic C-800 w Menedżerze urządzeń Windows (PowerShell PnP)."""
        info = {
            "platform": sys.platform,
            "present": False,
            "instance_id": "",
            "friendly_name": "",
            "service": "",
            "inf_name": "",
            "provider": "",
            "version": "",
            "status": "",
            "is_winusb": False,
            "error": "",
        }
        if sys.platform != "win32":
            info["error"] = "Podmiana sterowników WinUSB dotyczy wyłącznie systemu Windows."
            return info

        ps_script = (
            "$dev = Get-PnpDevice | Where-Object { $_.InstanceId -like 'USB\\VID_0A41&PID_7003*' } | "
            "Sort-Object { if ($_.Status -eq 'OK') { 0 } else { 1 } } | Select-Object -First 1; "
            "if (-not $dev) { Write-Output '{}'; exit 0 }; "
            "$id = $dev.InstanceId; "
            "$props = @{}; "
            "foreach ($k in @('DEVPKEY_Device_Service','DEVPKEY_Device_DriverInfPath','DEVPKEY_Device_DriverProvider','DEVPKEY_Device_DriverVersion','DEVPKEY_Device_DriverDesc')) { "
            "  try { $p = Get-PnpDeviceProperty -InstanceId $id -KeyName $k -ErrorAction SilentlyContinue; if ($p) { $props[$k] = [string]$p.Data } } catch {} "
            "}; "
            "$out = [ordered]@{ "
            "  present = $true; "
            "  instance_id = [string]$id; "
            "  friendly_name = [string]$dev.FriendlyName; "
            "  status = [string]$dev.Status; "
            "  service = [string]$props['DEVPKEY_Device_Service']; "
            "  inf_name = [string]$props['DEVPKEY_Device_DriverInfPath']; "
            "  provider = [string]$props['DEVPKEY_Device_DriverProvider']; "
            "  version = [string]$props['DEVPKEY_Device_DriverVersion']; "
            "  driver_desc = [string]$props['DEVPKEY_Device_DriverDesc'] "
            "}; "
            "$out | ConvertTo-Json -Compress"
        )
        try:
            proc = _run_text(
                [_win_system32_exe(r"WindowsPowerShell\v1.0\powershell.exe"), "-NoProfile", "-ExecutionPolicy", "Bypass", "-Command", ps_script],
                timeout=15,
            )
            raw = (proc.stdout or "").strip()
            if raw:
                parsed = json.loads(raw)
                if isinstance(parsed, dict) and parsed.get("present"):
                    info.update(parsed)
                    svc = str(info.get("service") or "").strip().lower()
                    inf = str(info.get("inf_name") or "").strip().lower()
                    info["is_winusb"] = (svc == "winusb") or ("winusb" in inf)
        except Exception as exc:
            info["error"] = f"Nie udało się odczytać stanu urządzenia PnP: {exc}"
        return info

    # HKLM może zmienić tylko administrator, a folder kopii leży w profilu użytkownika
    BACKUP_HASH_KEY = "SOFTWARE\\SekonicLAB\\DriverBackup"

    @staticmethod
    def _hash_dir(folder: Path) -> str:
        h = hashlib.sha256()
        for p in sorted(folder.rglob("*"), key=lambda q: q.relative_to(folder).as_posix().lower()):
            if p.is_file():
                h.update(p.relative_to(folder).as_posix().lower().encode("utf-8") + b"\0")
                h.update(hashlib.sha256(p.read_bytes()).digest())
        return h.hexdigest()

    @classmethod
    def _store_backup_hash(cls, exported_dir: Path) -> None:
        import winreg  # type: ignore
        with winreg.CreateKeyEx(winreg.HKEY_LOCAL_MACHINE, cls.BACKUP_HASH_KEY, 0, winreg.KEY_SET_VALUE) as key:
            winreg.SetValueEx(key, "Sha256", 0, winreg.REG_SZ, cls._hash_dir(exported_dir))

    @classmethod
    def _trusted_copy_of_backup(cls, exp_inf: Path) -> Optional[Path]:
        """
        Kopiuje pakiet sterownika do katalogu Windows\\Temp (plików administratora zwykły proces tam nie zmieni),
        porównuje sumę z zapisaną przy tworzeniu kopii i zwraca ścieżkę .inf w sprawdzonej kopii.
        """
        exported_dir = cls.backup_dir().resolve() / "exported_oem"
        try:
            import winreg  # type: ignore
            rel_inf = exp_inf.relative_to(exported_dir)
            with winreg.OpenKey(winreg.HKEY_LOCAL_MACHINE, cls.BACKUP_HASH_KEY) as key:
                expected, _ = winreg.QueryValueEx(key, "Sha256")
            safe_dir = _win_system_root() / "Temp" / f"sekoniclab_drv_{secrets.token_hex(12)}"
            shutil.copytree(exported_dir, safe_dir)
            if secrets.compare_digest(cls._hash_dir(safe_dir), str(expected)):
                return safe_dir / rel_inf
            shutil.rmtree(safe_dir, ignore_errors=True)
        except (OSError, ValueError, TypeError):
            pass
        return None

    @classmethod
    def _backup_original_driver(cls, dev_info: dict) -> str:
        """Zapisuje metadane i (jeśli to sterownik OEM) eksportuje pakiet oryginalnego sterownika."""
        if not dev_info.get("present"):
            return "Brak podłączonego urządzenia do wykonania kopii."
        if dev_info.get("is_winusb"):
            return "Obecny sterownik to już WinUSB — zachowano wcześniejszą kopię zapasową."

        bdir = cls.backup_dir()
        exported_dir = bdir / "exported_oem"
        inf_name = str(dev_info.get("inf_name") or "").strip()
        exported_inf_rel = ""

        if inf_name.lower().startswith("oem") and _is_safe_inf_filename(inf_name):
            try:
                if exported_dir.exists():
                    shutil.rmtree(exported_dir, ignore_errors=True)
                exported_dir.mkdir(parents=True, exist_ok=True)
                _run_text(
                    [_win_system32_exe("pnputil.exe"), "/export-driver", inf_name, str(exported_dir)],
                    timeout=30,
                )
                infs = list(exported_dir.rglob("*.inf"))
                if infs:
                    cls._store_backup_hash(exported_dir)
                    exported_inf_rel = str(infs[0].relative_to(bdir))
            except Exception:
                exported_inf_rel = ""

        payload = {
            "saved_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
            "instance_id": dev_info.get("instance_id", ""),
            "friendly_name": dev_info.get("friendly_name", ""),
            "service": dev_info.get("service", ""),
            "inf_name": inf_name,
            "provider": dev_info.get("provider", ""),
            "version": dev_info.get("version", ""),
            "driver_desc": dev_info.get("driver_desc", ""),
            "exported_inf_rel": exported_inf_rel,
        }
        cls.backup_meta_path().write_text(json.dumps(payload, ensure_ascii=False, indent=2), encoding="utf-8")
        if exported_inf_rel:
            return f"Zapisano kopię oryginalnego sterownika ({inf_name} -> {exported_inf_rel})."
        return f"Zapisano metadane oryginalnego sterownika ({inf_name or dev_info.get('service') or 'domyślny'})."

    @classmethod
    def _ensure_winusb_device_interface_guid(cls, instance_id: str) -> None:
        if sys.platform != "win32" or not _is_safe_sekonic_instance_id(instance_id):
            return
        try:
            import winreg  # type: ignore
            subkey = f"SYSTEM\\CurrentControlSet\\Enum\\{instance_id}\\Device Parameters"
            with winreg.CreateKeyEx(winreg.HKEY_LOCAL_MACHINE, subkey, 0, winreg.KEY_SET_VALUE | winreg.KEY_QUERY_VALUE) as key:
                try:
                    existing, _ = winreg.QueryValueEx(key, "DeviceInterfaceGUIDs")
                    if existing:
                        return
                except FileNotFoundError:
                    pass
                winreg.SetValueEx(key, "DeviceInterfaceGUIDs", 0, winreg.REG_MULTI_SZ, [SEKONIC_WINUSB_GUID])
        except Exception:
            pass

    @classmethod
    def _install_inf_via_setupapi(
        cls,
        instance_id: str,
        inf_path: Optional[str],
        prefer_desc_substr: Optional[str] = None,
    ) -> Tuple[bool, str, bool]:
        r"""
        Instaluje konkretny, podpisany plik .inf (np. C:\Windows\INF\winusb.inf lub wyeksportowany
        oryginalny sterownik) na urządzeniu `instance_id` przez natywne SetupAPI + NewDev.dll.
        Gdy `inf_path` jest None, przywraca domyślny najlepszy sterownik z Windows Driver Store.
        """
        if sys.platform != "win32":
            return False, "SetupAPI jest dostępne wyłącznie w systemie Windows.", False

        import ctypes
        from ctypes import wintypes

        class GUID(ctypes.Structure):
            _fields_ = [
                ("Data1", wintypes.DWORD),
                ("Data2", wintypes.WORD),
                ("Data3", wintypes.WORD),
                ("Data4", ctypes.c_ubyte * 8),
            ]

        ULONG_PTR = ctypes.c_uint64 if ctypes.sizeof(ctypes.c_void_p) == 8 else ctypes.c_uint32

        class SP_DEVINFO_DATA(ctypes.Structure):
            _fields_ = [
                ("cbSize", wintypes.DWORD),
                ("ClassGuid", GUID),
                ("DevInst", wintypes.DWORD),
                ("Reserved", ULONG_PTR),
            ]

        class SP_DEVINSTALL_PARAMS_W(ctypes.Structure):
            _fields_ = [
                ("cbSize", wintypes.DWORD),
                ("Flags", wintypes.DWORD),
                ("FlagsEx", wintypes.DWORD),
                ("hwndParent", wintypes.HWND),
                ("InstallMsgHandler", ctypes.c_void_p),
                ("InstallMsgHandlerContext", ctypes.c_void_p),
                ("FileQueue", ctypes.c_void_p),
                ("ClassInstallReserved", ULONG_PTR),
                ("Reserved", wintypes.DWORD),
                ("DriverPath", wintypes.WCHAR * 260),
            ]

        class SP_DRVINFO_DATA_W(ctypes.Structure):
            _fields_ = [
                ("cbSize", wintypes.DWORD),
                ("DriverType", wintypes.DWORD),
                ("Reserved", ULONG_PTR),
                ("Description", wintypes.WCHAR * 256),
                ("MfgName", wintypes.WCHAR * 256),
                ("ProviderName", wintypes.WCHAR * 256),
                ("DriverDate", wintypes.FILETIME),
                ("DriverVersion", ctypes.c_uint64),
            ]

        setupapi = ctypes.WinDLL(_win_system32_exe("setupapi.dll"), use_last_error=True)
        newdev = ctypes.WinDLL(_win_system32_exe("newdev.dll"), use_last_error=True)

        setupapi.SetupDiCreateDeviceInfoList.argtypes = [ctypes.c_void_p, wintypes.HWND]
        setupapi.SetupDiCreateDeviceInfoList.restype = ctypes.c_void_p
        setupapi.SetupDiOpenDeviceInfoW.argtypes = [
            ctypes.c_void_p, wintypes.LPCWSTR, wintypes.HWND, wintypes.DWORD, ctypes.POINTER(SP_DEVINFO_DATA)
        ]
        setupapi.SetupDiOpenDeviceInfoW.restype = wintypes.BOOL
        setupapi.SetupDiGetDeviceInstallParamsW.argtypes = [
            ctypes.c_void_p, ctypes.POINTER(SP_DEVINFO_DATA), ctypes.POINTER(SP_DEVINSTALL_PARAMS_W)
        ]
        setupapi.SetupDiGetDeviceInstallParamsW.restype = wintypes.BOOL
        setupapi.SetupDiSetDeviceInstallParamsW.argtypes = [
            ctypes.c_void_p, ctypes.POINTER(SP_DEVINFO_DATA), ctypes.POINTER(SP_DEVINSTALL_PARAMS_W)
        ]
        setupapi.SetupDiSetDeviceInstallParamsW.restype = wintypes.BOOL
        setupapi.SetupDiBuildDriverInfoList.argtypes = [
            ctypes.c_void_p, ctypes.POINTER(SP_DEVINFO_DATA), wintypes.DWORD
        ]
        setupapi.SetupDiBuildDriverInfoList.restype = wintypes.BOOL
        setupapi.SetupDiEnumDriverInfoW.argtypes = [
            ctypes.c_void_p, ctypes.POINTER(SP_DEVINFO_DATA), wintypes.DWORD, wintypes.DWORD, ctypes.POINTER(SP_DRVINFO_DATA_W)
        ]
        setupapi.SetupDiEnumDriverInfoW.restype = wintypes.BOOL
        setupapi.SetupDiSetSelectedDriverW.argtypes = [
            ctypes.c_void_p, ctypes.POINTER(SP_DEVINFO_DATA), ctypes.POINTER(SP_DRVINFO_DATA_W)
        ]
        setupapi.SetupDiSetSelectedDriverW.restype = wintypes.BOOL
        setupapi.SetupDiDestroyDriverInfoList.argtypes = [
            ctypes.c_void_p, ctypes.POINTER(SP_DEVINFO_DATA), wintypes.DWORD
        ]
        setupapi.SetupDiDestroyDriverInfoList.restype = wintypes.BOOL
        setupapi.SetupDiDestroyDeviceInfoList.argtypes = [ctypes.c_void_p]
        setupapi.SetupDiDestroyDeviceInfoList.restype = wintypes.BOOL

        newdev.DiInstallDevice.argtypes = [
            wintypes.HWND, ctypes.c_void_p, ctypes.POINTER(SP_DEVINFO_DATA),
            ctypes.POINTER(SP_DRVINFO_DATA_W), wintypes.DWORD, ctypes.POINTER(wintypes.BOOL)
        ]
        newdev.DiInstallDevice.restype = wintypes.BOOL

        INVALID_HANDLE_VALUE = ctypes.c_void_p(-1).value
        DI_ENUMSINGLEINF = 0x00010000
        DI_QUIETINSTALL = 0x00800000
        DI_FLAGSEX_ALLOWEXCLUDEDDRVS = 0x00000800
        SPDIT_CLASSDRIVER = 0x00000001
        SPDIT_COMPATDRIVER = 0x00000002

        hdev = setupapi.SetupDiCreateDeviceInfoList(None, None)
        if not hdev or hdev == INVALID_HANDLE_VALUE:
            err = ctypes.get_last_error()
            return False, f"SetupDiCreateDeviceInfoList nie powiódł się (kod {err}).", False

        try:
            dev_data = SP_DEVINFO_DATA()
            dev_data.cbSize = ctypes.sizeof(SP_DEVINFO_DATA)
            if not setupapi.SetupDiOpenDeviceInfoW(hdev, instance_id, None, 0, ctypes.byref(dev_data)):
                err = ctypes.get_last_error()
                return False, f"Nie udało się otworzyć urządzenia '{instance_id}' (kod {err}).", False

            need_reboot = wintypes.BOOL(False)

            if inf_path is None:
                ok = newdev.DiInstallDevice(None, hdev, ctypes.byref(dev_data), None, 0, ctypes.byref(need_reboot))
                if not ok:
                    err = ctypes.get_last_error()
                    return False, f"DiInstallDevice (reset sterownika) nie powiódł się (kod {err}).", False
                return True, "Przywrócono domyślny sterownik z Windows Driver Store.", bool(need_reboot.value)

            inst_params = SP_DEVINSTALL_PARAMS_W()
            inst_params.cbSize = ctypes.sizeof(SP_DEVINSTALL_PARAMS_W)
            if not setupapi.SetupDiGetDeviceInstallParamsW(hdev, ctypes.byref(dev_data), ctypes.byref(inst_params)):
                err = ctypes.get_last_error()
                return False, f"SetupDiGetDeviceInstallParamsW nie powiódł się (kod {err}).", False

            inst_params.Flags |= DI_ENUMSINGLEINF | DI_QUIETINSTALL
            inst_params.FlagsEx |= DI_FLAGSEX_ALLOWEXCLUDEDDRVS
            inst_params.DriverPath = str(inf_path)
            if not setupapi.SetupDiSetDeviceInstallParamsW(hdev, ctypes.byref(dev_data), ctypes.byref(inst_params)):
                err = ctypes.get_last_error()
                return False, f"SetupDiSetDeviceInstallParamsW nie powiódł się (kod {err}).", False

            drv_type = SPDIT_CLASSDRIVER
            if not setupapi.SetupDiBuildDriverInfoList(hdev, ctypes.byref(dev_data), drv_type):
                drv_type = SPDIT_COMPATDRIVER
                if not setupapi.SetupDiBuildDriverInfoList(hdev, ctypes.byref(dev_data), drv_type):
                    err = ctypes.get_last_error()
                    return False, f"SetupDiBuildDriverInfoList dla '{inf_path}' nie powiódł się (kod {err}).", False

            try:
                chosen_drv = None
                first_drv = None
                idx = 0
                while True:
                    drv = SP_DRVINFO_DATA_W()
                    drv.cbSize = ctypes.sizeof(SP_DRVINFO_DATA_W)
                    if not setupapi.SetupDiEnumDriverInfoW(hdev, ctypes.byref(dev_data), drv_type, idx, ctypes.byref(drv)):
                        break
                    if first_drv is None:
                        first_drv = drv
                    if prefer_desc_substr and prefer_desc_substr.lower() in str(drv.Description).lower():
                        chosen_drv = drv
                        break
                    idx += 1

                target_drv = chosen_drv or first_drv
                if target_drv is None:
                    return False, f"Brak pasujących wpisów sterownika w pliku '{inf_path}'.", False

                if not setupapi.SetupDiSetSelectedDriverW(hdev, ctypes.byref(dev_data), ctypes.byref(target_drv)):
                    err = ctypes.get_last_error()
                    return False, f"SetupDiSetSelectedDriverW nie powiódł się (kod {err}).", False

                if not newdev.DiInstallDevice(None, hdev, ctypes.byref(dev_data), ctypes.byref(target_drv), 0, ctypes.byref(need_reboot)):
                    err = ctypes.get_last_error()
                    return False, f"DiInstallDevice dla '{target_drv.Description}' nie powiódł się (kod {err}).", False

                return True, f"Zainstalowano sterownik: {target_drv.Description} ({Path(inf_path).name}).", bool(need_reboot.value)
            finally:
                setupapi.SetupDiDestroyDriverInfoList(hdev, ctypes.byref(dev_data), drv_type)
        finally:
            setupapi.SetupDiDestroyDeviceInfoList(hdev)

    @classmethod
    def _private_tmp_dir(cls) -> Path:
        return _private_app_tmp_dir()

    @classmethod
    def _resolve_safe_backup_inf(cls, exp_rel: str) -> Optional[Path]:
        """Waliduje, że ścieżka .inf z kopii zapasowej leży ściśle w driver_backup i nie jest symlinkiem."""
        if not exp_rel or ".." in exp_rel:
            return None
        bdir_root = cls.backup_dir().resolve()
        try:
            cand = (bdir_root / exp_rel).resolve()
            if (
                cand.is_relative_to(bdir_root)
                and cand.suffix.lower() == ".inf"
                and cand.exists()
                and not cand.is_symlink()
                and cand.is_file()
            ):
                return cand
        except Exception:
            pass
        return None

    @classmethod
    def _resolve_safe_system_inf(cls, inf_name: str) -> Optional[Path]:
        r"""Waliduje, że nazwa .inf jest bezpieczna i leży ściśle w %SystemRoot%\INF."""
        if not _is_safe_inf_filename(inf_name):
            return None
        inf_dir = (_win_system_root() / "INF").resolve()
        try:
            cand = (inf_dir / inf_name).resolve()
            if (
                cand.is_relative_to(inf_dir)
                and cand.exists()
                and not cand.is_symlink()
                and cand.is_file()
            ):
                return cand
        except Exception:
            pass
        return None

    @classmethod
    def _restart_pnp_device(cls, instance_id: str) -> None:
        if sys.platform != "win32" or not _is_safe_sekonic_instance_id(instance_id):
            return
        try:
            _run_text([_win_system32_exe("pnputil.exe"), "/restart-device", instance_id], timeout=15)
        except Exception:
            pass

    @classmethod
    def install_winusb(cls) -> Tuple[bool, str, bool]:
        """Podmienia sterownik Sekonic C-800 na podpisany przez Microsoft WinUSB (z kopią zapasową oryginału)."""
        if sys.platform != "win32":
            return False, "Podmiana sterowników WinUSB dotyczy wyłącznie systemu Windows.", False
        if not cls.is_admin():
            return False, "Operacja wymaga uprawnień Administratora.", False

        dev = cls.detect_device()
        if not dev.get("present") or not _is_safe_sekonic_instance_id(dev.get("instance_id", "")):
            return (
                False,
                "Nie wykryto miernika Sekonic C-800 (VID=0x0A41, PID=0x7003) na USB.\n"
                "Podłącz i włącz miernik, a następnie spróbuj ponownie.",
                False,
            )

        backup_msg = cls._backup_original_driver(dev)
        winusb_inf = cls._resolve_safe_system_inf("winusb.inf")
        if winusb_inf is None:
            return False, "Nie znaleziono systemowego pliku sterownika: winusb.inf", False

        ok, msg, reboot = cls._install_inf_via_setupapi(
            dev["instance_id"], str(winusb_inf), prefer_desc_substr="WinUsb"
        )
        if not ok:
            return False, f"{backup_msg}\n{msg}", reboot

        cls._ensure_winusb_device_interface_guid(dev["instance_id"])
        cls._restart_pnp_device(dev["instance_id"])
        return True, f"{backup_msg}\n{msg}\nMiernik Sekonic C-800 jest gotowy do pracy w SekonicLAB.", reboot

    @classmethod
    def restore_original_driver(cls) -> Tuple[bool, str, bool]:
        """Przywraca oryginalny sterownik Sekonic C-800 z kopii zapasowej lub Windows Driver Store."""
        if sys.platform != "win32":
            return False, "Przywracanie sterowników dotyczy wyłącznie systemu Windows.", False
        if not cls.is_admin():
            return False, "Operacja wymaga uprawnień Administratora.", False

        dev = cls.detect_device()
        if not dev.get("present") or not _is_safe_sekonic_instance_id(dev.get("instance_id", "")):
            return (
                False,
                "Nie wykryto miernika Sekonic C-800 (VID=0x0A41, PID=0x7003) na USB.\n"
                "Podłącz i włącz miernik, aby przywrócić jego sterownik.",
                False,
            )

        backup = cls.get_backup_info() or {}
        exp_rel = str(backup.get("exported_inf_rel") or "").strip()
        orig_inf_name = str(backup.get("inf_name") or "").strip()
        pnputil_exe = _win_system32_exe("pnputil.exe")

        backup_inf = cls._resolve_safe_backup_inf(exp_rel)
        exp_inf = cls._trusted_copy_of_backup(backup_inf) if backup_inf is not None else None
        if exp_inf is not None:
            try:
                try:
                    _run_text([pnputil_exe, "/add-driver", str(exp_inf), "/install"], timeout=30)
                except Exception:
                    pass
                ok, msg, reboot = cls._install_inf_via_setupapi(dev["instance_id"], str(exp_inf))
            finally:
                shutil.rmtree(next(p for p in exp_inf.parents if p.name.startswith("sekoniclab_drv_")), ignore_errors=True)
            if ok:
                cls._restart_pnp_device(dev["instance_id"])
                return True, f"Przywrócono oryginalny sterownik z kopii zapasowej.\n{msg}", reboot

        if orig_inf_name and "winusb" not in orig_inf_name.lower():
            sys_inf = cls._resolve_safe_system_inf(orig_inf_name)
            if sys_inf is not None:
                ok, msg, reboot = cls._install_inf_via_setupapi(dev["instance_id"], str(sys_inf))
                if ok:
                    cls._restart_pnp_device(dev["instance_id"])
                    return True, f"Przywrócono oryginalny sterownik ({orig_inf_name}).\n{msg}", reboot

        ok, msg, reboot = cls._install_inf_via_setupapi(dev["instance_id"], None)
        try:
            _run_text([pnputil_exe, "/scan-devices"], timeout=20)
        except Exception:
            pass
        if ok:
            cls._restart_pnp_device(dev["instance_id"])
            return True, f"Przywrócono oryginalny / domyślny sterownik urządzenia.\n{msg}", reboot

        try:
            p1 = _run_text([pnputil_exe, "/remove-device", dev["instance_id"]], timeout=20)
            _run_text([pnputil_exe, "/scan-devices"], timeout=20)
            if p1.returncode == 0:
                return True, "Usunięto przypisanie WinUSB i przeskanowano magistralę USB — Windows przywrócił domyślny sterownik.", False
        except Exception:
            pass

        hint = ""
        if backup_inf is not None and exp_inf is None:
            hint = (
                "\nKopia sterownika nie ma potwierdzonej sumy kontrolnej (powstała w starszej wersji programu albo pliki się zmieniły), "
                f"więc program jej nie użył. Możesz ją zainstalować ręcznie: {backup_inf}"
            )
        return False, f"Nie udało się automatycznie przywrócić oryginalnego sterownika.\n{msg}{hint}", reboot

    @classmethod
    def run_elevated_action(cls, action: str) -> Tuple[bool, str, bool]:
        """Uruchamia operację sterownikową z podniesieniem uprawnień UAC (lub bezpośrednio jako Admin)."""
        if sys.platform != "win32":
            return False, "Menedżer sterowników WinUSB działa wyłącznie w systemie Windows.", False
        if action not in ("install-winusb", "restore-original"):
            return False, f"Nieznana akcja sterownika: {action}", False

        if cls.is_admin():
            if action == "install-winusb":
                return cls.install_winusb()
            return cls.restore_original_driver()

        import ctypes

        tmp_dir = cls._private_tmp_dir()
        out_file = tmp_dir / f"sekoniclab_drv_{secrets.token_hex(12)}.json"
        fd = os.open(str(out_file), os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600)
        os.close(fd)

        if getattr(sys, "frozen", False):
            exe = str(Path(sys.executable).resolve())
            params = f'--driver-action {action} --driver-out "{out_file}"'
        else:
            exe = str(Path(sys.executable).resolve())
            script = str(Path(__file__).resolve())
            params = f'"{script}" --driver-action {action} --driver-out "{out_file}"'

        ret = ctypes.windll.shell32.ShellExecuteW(None, "runas", exe, params, str(_app_base_dir()), 0)
        if ret <= 32:
            try:
                out_file.unlink(missing_ok=True)
            except Exception:
                pass
            if ret == 5 or ret == 1223:
                return False, "Anulowano podniesienie uprawnień Administratora (UAC).", False
            return False, f"Nie udało się uruchomić procesu z uprawnieniami Administratora (kod {ret}).", False

        app = QApplication.instance()
        deadline = time.monotonic() + 120.0
        while time.monotonic() < deadline:
            if out_file.exists() and not out_file.is_symlink():
                try:
                    raw = out_file.read_text(encoding="utf-8").strip()
                    if raw:
                        res = json.loads(raw)
                        try:
                            out_file.unlink(missing_ok=True)
                        except Exception:
                            pass
                        return (
                            bool(res.get("ok", False)),
                            str(res.get("message", "")),
                            bool(res.get("need_reboot", False)),
                        )
                except Exception:
                    pass
            # Okno ma się odświeżać podczas czekania, ale bez przyjmowania kliknięć w trakcie podmiany sterownika
            if app is not None:
                app.processEvents(QEventLoop.ExcludeUserInputEvents)
            time.sleep(0.1)

        try:
            out_file.unlink(missing_ok=True)
        except Exception:
            pass
        return False, "Przekroczono czas oczekiwania na zakończenie operacji sterownika.", False


class DriverManagerDialog(QDialog):
    """Okno dwukierunkowej podmiany sterowników USB dla Sekonic C-800 (WinUSB <-> Oryginalny) bez Zadiga."""

    def __init__(self, studio: "SekonicLAB", parent: Optional[QWidget] = None):
        super().__init__(parent or studio)
        self.studio = studio
        self.setWindowTitle(f"Sterowniki USB (Sekonic C-800) — {APP_DISPLAY_NAME}")
        self.resize(560, 400)
        self.setStyleSheet(studio.styleSheet())

        lay = QVBoxLayout(self)
        lay.setContentsMargins(12, 12, 12, 12)
        lay.setSpacing(8)

        lbl_intro = QLabel(
            t_bi(
                "Internal USB driver manager for Sekonic C-800. To use SekonicLAB, replace the driver using the Replace button. "
                "If you need to use the original Sekonic software, click Restore. To test the connection, click the Test USB button.",
                "Wewnętrzny manager sterowników USB dla Sekonic C-800. Aby korzystać z SekonicLAB należy podmienić sterownik za pomocą przycisku Podmień. "
                "W przypadku potrzeby korzystania z orginalnego oprogramowania Sekonic naciśnij przywróć. Aby przeprowadzić test poprawności połączenia naciśnij przycisk Test USB",
            )
        )
        lbl_intro.setWordWrap(True)
        lbl_intro.setStyleSheet(f"color: {GEMINI_TEXT_MUTED}; font-size: 11.5px;")
        lay.addWidget(lbl_intro)

        grp = QGroupBox("Aktualny status miernika i sterownika")
        form = QFormLayout(grp)
        form.setSpacing(5)
        self.lbl_dev = QLabel("Sprawdzanie…")
        self.lbl_drv = QLabel("—")
        self.lbl_inf = QLabel("—")
        self.lbl_backup = QLabel("—")
        form.addRow("Urządzenie USB:", self.lbl_dev)
        form.addRow("Aktywny sterownik:", self.lbl_drv)
        form.addRow("Plik INF / Dostawca:", self.lbl_inf)
        form.addRow("Kopia oryginału:", self.lbl_backup)
        lay.addWidget(grp)

        btn_row = QHBoxLayout()
        btn_row.setSpacing(6)

        self.btn_install_winusb = QPushButton("⚡ Podmień na WinUSB (dla SekonicLAB)")
        self.btn_install_winusb.setObjectName("PrimaryBtn")
        self.btn_install_winusb.clicked.connect(lambda: self._run_action("install-winusb"))

        self.btn_restore_orig = QPushButton("↩ Przywróć oryginalny sterownik")
        self.btn_restore_orig.clicked.connect(lambda: self._run_action("restore-original"))

        self.btn_refresh = QPushButton("↻ Odśwież")
        self.btn_refresh.clicked.connect(self.refresh_status)

        btn_row.addWidget(self.btn_install_winusb, 1)
        btn_row.addWidget(self.btn_restore_orig, 1)
        btn_row.addWidget(self.btn_refresh)
        lay.addLayout(btn_row)

        self.txt_log = QTextEdit()
        self.txt_log.setReadOnly(True)
        self.txt_log.setMinimumHeight(110)
        self.txt_log.setStyleSheet(
            f"QTextEdit {{ background-color: {GEMINI_SURFACE}; border: 1px solid {GEMINI_BORDER}; border-radius: 6px; padding: 6px; font-size: 11px; }}"
        )
        lay.addWidget(self.txt_log, 1)

        foot = QHBoxLayout()
        foot.addStretch()
        btn_close = QPushButton("Zamknij")
        btn_close.clicked.connect(self.accept)
        foot.addWidget(btn_close)
        lay.addLayout(foot)

        self.refresh_status()

    def _log(self, text: str):
        ts = datetime.now().strftime("%H:%M:%S")
        self.txt_log.append(f"[{ts}] {_log_html(text)}")

    def refresh_status(self):
        if sys.platform != "win32":
            self.lbl_dev.setText("System inny niż Windows (macOS / Linux)")
            self.lbl_drv.setText("Nie wymaga podmiany (używa natywnego libusb)")
            self.lbl_inf.setText("—")
            self.lbl_backup.setText("Nie dotyczy")
            self.btn_install_winusb.setEnabled(False)
            self.btn_restore_orig.setEnabled(False)
            self._log("Na macOS i Linux podmiana sterowników (Zadig / WinUSB) nie jest potrzebna.")
            return

        dev = SekonicWindowsDriverManager.detect_device()
        backup = SekonicWindowsDriverManager.get_backup_info()

        if dev.get("present"):
            self.lbl_dev.setText(f"{dev.get('friendly_name') or 'Sekonic C-800'} ({dev.get('status')})")
            self.lbl_dev.setStyleSheet(f"color: {GEMINI_GREEN}; font-weight: 700;")
            if dev.get("is_winusb"):
                self.lbl_drv.setText(f"WinUSB (gotowy dla SekonicLAB) [usługa: {dev.get('service') or 'WINUSB'}]")
                self.lbl_drv.setStyleSheet(f"color: {GEMINI_GREEN}; font-weight: 700;")
            else:
                self.lbl_drv.setText(f"Oryginalny / inny [usługa: {dev.get('service') or 'brak'}]")
                self.lbl_drv.setStyleSheet(f"color: {GEMINI_AMBER}; font-weight: 700;")
            self.lbl_inf.setText(f"{dev.get('inf_name') or '—'} | {dev.get('provider') or '—'} ({dev.get('version') or '—'})")
        else:
            self.lbl_dev.setText("Nie wykryto miernika Sekonic C-800 (podłącz i włącz urządzenie)")
            self.lbl_dev.setStyleSheet(f"color: {GEMINI_RED}; font-weight: 700;")
            self.lbl_drv.setText("—")
            self.lbl_drv.setStyleSheet("")
            self.lbl_inf.setText(dev.get("error") or "—")

        if backup:
            b_inf = backup.get("inf_name") or backup.get("service") or "domyślny"
            b_dt = backup.get("saved_at") or ""
            self.lbl_backup.setText(f"Zapisana ({b_inf}, {b_dt})")
            self.lbl_backup.setStyleSheet(f"color: {GEMINI_GREEN};")
        else:
            self.lbl_backup.setText("Brak (utworzy się automatycznie przed pierwszą podmianą na WinUSB)")
            self.lbl_backup.setStyleSheet(f"color: {GEMINI_TEXT_DIM};")

    def _run_action(self, action: str):
        if self.studio._meter_busy():
            self._log("Najpierw zatrzymaj pomiar.")
            return
        label = "podmiany na WinUSB" if action == "install-winusb" else "przywracania oryginalnego sterownika"
        try:
            self.studio.adapter.close()
        except Exception:
            pass

        self._log(f"Uruchamianie {label} (może pojawić się okno UAC Administratora)…")
        QApplication.processEvents()
        self.btn_install_winusb.setEnabled(False)
        self.btn_restore_orig.setEnabled(False)
        try:
            ok, msg, need_reboot = SekonicWindowsDriverManager.run_elevated_action(action)
        finally:
            self.btn_install_winusb.setEnabled(True)
            self.btn_restore_orig.setEnabled(True)

        self._log(msg)
        self.refresh_status()
        if ok:
            extra = "\n\nWindows zasugerował ponowne uruchomienie komputera." if need_reboot else ""
            QMessageBox.information(self, "Sterowniki USB — Sukces", f"{msg}{extra}")
        else:
            QMessageBox.warning(self, "Sterowniki USB — Uwaga", msg)


# ==============================================================================
# AKTUALIZACJA PROGRAMU ONLINE + KOPIE ZAPASOWE I POWRÓT DO POPRZEDNIEJ WERSJI
# ==============================================================================
class OnlineUpdater:
    """Obsługuje sprawdzanie, pobieranie, archiwizację, weryfikację SHA-256 oraz powrót do poprzedniej wersji."""

    @staticmethod
    def config_path() -> Path:
        return _app_base_dir() / "update_config.json"

    @staticmethod
    def backups_dir() -> Path:
        d = _app_base_dir() / "update_backups"
        try:
            d.mkdir(parents=True, exist_ok=True)
        except Exception:
            pass
        return d

    @classmethod
    def load_config(cls) -> dict:
        cfg = {
            "manifest_url": DEFAULT_UPDATE_MANIFEST_URL,
            "auto_check_on_startup": False,
        }
        try:
            loaded = _safe_read_json_file(cls.config_path(), max_bytes=MAX_CONFIG_FILE_BYTES)
            if isinstance(loaded, dict):
                cfg.update(loaded)
        except Exception:
            pass
        if not str(cfg.get("manifest_url") or "").strip():
            cfg["manifest_url"] = DEFAULT_UPDATE_MANIFEST_URL
        return cfg

    @classmethod
    def save_config(cls, cfg: dict) -> None:
        try:
            cls.config_path().write_text(json.dumps(cfg, ensure_ascii=False, indent=2), encoding="utf-8")
        except Exception:
            pass

    @staticmethod
    def parse_version(ver_str: str) -> Tuple[int, ...]:
        cleaned = str(ver_str or "").strip().lstrip("vV")
        nums = [int(x) for x in re.findall(r"\d+", cleaned)]
        return tuple(nums) if nums else (0,)

    @classmethod
    def compare_versions(cls, ver_a: str, ver_b: str) -> int:
        a = list(cls.parse_version(ver_a))
        b = list(cls.parse_version(ver_b))
        n = max(len(a), len(b))
        a += [0] * (n - len(a))
        b += [0] * (n - len(b))
        if tuple(a) > tuple(b):
            return 1
        if tuple(a) < tuple(b):
            return -1
        return 0

    @classmethod
    def is_newer(cls, remote_ver: str, local_ver: str = APP_VERSION) -> bool:
        return cls.compare_versions(remote_ver, local_ver) > 0

    @staticmethod
    def _extract_asset_sha256(asset: dict) -> str:
        digest = str(asset.get("digest") or "").strip()
        if digest.lower().startswith("sha256:"):
            digest = digest.split(":", 1)[1].strip()
        return digest.lower() if _SHA256_HEX_RE.match(digest) else ""

    @classmethod
    def _parse_single_release_entry(cls, data: dict) -> dict:
        if "tag_name" in data and "assets" in data:
            ver = str(data.get("tag_name") or "").strip().lstrip("vV")
            notes = str(data.get("body") or "").strip()
            html_url = str(data.get("html_url") or "").strip()
            published_at = str(data.get("published_at") or "").strip()[:10]
            win_setup_url = win_portable_url = mac_url = src_url = ""
            win_setup_sha = win_portable_sha = mac_sha = src_sha = ""
            checksums_url = ""
            for asset in data.get("assets") or []:
                if not isinstance(asset, dict):
                    continue
                aname = str(asset.get("name") or "").lower()
                aurl = str(asset.get("browser_download_url") or "").strip()
                if not aurl:
                    continue
                asha = cls._extract_asset_sha256(asset)
                if aname in ("sha256sums", "sha256sums.txt", "checksums.txt", "sha256.txt") and not checksums_url:
                    checksums_url = aurl
                elif aname.endswith(".py") and not src_url:
                    src_url, src_sha = aurl, asha
                elif (aname.endswith(".dmg") or "mac" in aname) and not mac_url:
                    mac_url, mac_sha = aurl, asha
                elif aname.endswith(".exe") and ("setup" in aname or "install" in aname):
                    if not win_setup_url:
                        win_setup_url, win_setup_sha = aurl, asha
                elif (aname.endswith(".exe") or aname.endswith(".zip") or "win" in aname):
                    if not win_portable_url:
                        win_portable_url, win_portable_sha = aurl, asha
            prefer_setup = _is_windows_installed_app()
            if prefer_setup and win_setup_url:
                win_url, win_sha = win_setup_url, win_setup_sha
            elif win_portable_url:
                win_url, win_sha = win_portable_url, win_portable_sha
            else:
                win_url, win_sha = win_setup_url, win_setup_sha
            return {
                "version": ver or APP_VERSION,
                "date": published_at,
                "notes": notes,
                "release_page": html_url,
                "windows_url": win_url,
                "windows_setup_url": win_setup_url,
                "macos_url": mac_url,
                "source_url": src_url,
                "sha256_windows": win_sha,
                "sha256_macos": mac_sha,
                "sha256_source": src_sha,
                "checksums_url": checksums_url,
            }

        ver = str(data.get("version") or "").strip().lstrip("vV")
        if not ver:
            raise ValueError("Manifest aktualizacji nie zawiera pola 'version'.")
        return {
            "version": ver,
            "date": str(data.get("date") or "").strip(),
            "notes": str(data.get("notes") or data.get("changelog") or "").strip(),
            "release_page": str(data.get("release_page") or data.get("url") or "").strip(),
            "windows_url": str(data.get("windows_url") or "").strip(),
            "macos_url": str(data.get("macos_url") or "").strip(),
            "source_url": str(data.get("source_url") or "").strip(),
            "sha256_windows": str(data.get("sha256_windows") or "").strip().lower(),
            "sha256_macos": str(data.get("sha256_macos") or "").strip().lower(),
            "sha256_source": str(data.get("sha256_source") or "").strip().lower(),
            "checksums_url": str(data.get("checksums_url") or "").strip(),
        }

    @classmethod
    def parse_manifest_payload(cls, data) -> dict:
        """
        Parsuje odpowiedź z:
        - własnego manifestu JSON (z opcjonalną listą 'releases' zawierającą starsze wersje),
        - GitHub Releases API (/releases/latest — pojedynczy obiekt lub /releases — lista wydań).
        Zawsze zwraca słownik najnowszego wydania rozszerzony o pole 'releases': List[dict].
        """
        releases: List[dict] = []

        if isinstance(data, list):
            for item in data:
                if not isinstance(item, dict):
                    continue
                if item.get("draft") or item.get("prerelease"):
                    continue
                try:
                    releases.append(cls._parse_single_release_entry(item))
                except Exception:
                    continue
            if not releases:
                raise ValueError("Lista wydań jest pusta lub ma niepoprawny format.")
            releases.sort(key=lambda rel: cls.parse_version(rel["version"]), reverse=True)
            latest = dict(releases[0])
            latest["releases"] = releases
            return latest

        if not isinstance(data, dict):
            raise ValueError("Niepoprawny format odpowiedzi aktualizacji (oczekiwano obiektu lub listy JSON).")

        latest = cls._parse_single_release_entry(data)
        releases.append(dict(latest))

        extra_rels = data.get("releases") or data.get("previous_versions") or []
        if isinstance(extra_rels, list):
            seen_vers = {latest["version"]}
            for item in extra_rels:
                if not isinstance(item, dict):
                    continue
                try:
                    parsed = cls._parse_single_release_entry(item)
                    if parsed["version"] not in seen_vers:
                        seen_vers.add(parsed["version"])
                        releases.append(parsed)
                except Exception:
                    continue

        latest["releases"] = releases
        return latest

    @classmethod
    def pick_download_target(cls, release: dict) -> Tuple[str, str]:
        """Dobiera właściwy (url, sha256) dla bieżącej platformy i trybu uruchomienia (frozen vs .py)."""
        if not getattr(sys, "frozen", False):
            if release.get("source_url"):
                return release["source_url"], release.get("sha256_source", "")
        if sys.platform == "darwin":
            if release.get("macos_url"):
                return release["macos_url"], release.get("sha256_macos", "")
        elif sys.platform == "win32":
            if release.get("windows_url"):
                return release["windows_url"], release.get("sha256_windows", "")
        for k_url, k_sha in (
            ("windows_url", "sha256_windows"),
            ("macos_url", "sha256_macos"),
            ("source_url", "sha256_source"),
        ):
            if release.get(k_url):
                return release[k_url], release.get(k_sha, "")
        return "", ""

    @classmethod
    def _http_get_text_https(cls, url: str, timeout: int = 12, accept: str = "*/*", max_bytes: int = MAX_MANIFEST_BYTES) -> str:
        safe_url = _require_https_url(url)
        req = urllib.request.Request(
            safe_url,
            headers={"User-Agent": f"SekonicLAB/{APP_VERSION}", "Accept": accept},
        )
        with _https_urlopen(req, timeout=timeout) as resp:
            raw = resp.read(max_bytes + 1)
            if len(raw) > max_bytes:
                raise RuntimeError("Odpowiedź serwera aktualizacji przekroczyła dozwolony rozmiar.")
            return raw.decode("utf-8", errors="replace")

    @classmethod
    def _http_get_json(cls, url: str, timeout: int = 12):
        return json.loads(cls._http_get_text_https(url, timeout=timeout, accept="application/json"))

    @classmethod
    def _hydrate_release_checksums(cls, manifest: dict, timeout: int = 10) -> None:
        """Jeśli wydanie zawiera plik SHA256SUMS.txt i brakuje hashów w metadanych, pobiera je po HTTPS."""
        for rel in (manifest.get("releases") or [manifest]):
            if not isinstance(rel, dict):
                continue
            cs_url = str(rel.get("checksums_url") or "").strip()
            if not cs_url:
                continue
            if all(rel.get(k) for k in ("sha256_windows", "sha256_macos", "sha256_source")):
                continue
            try:
                txt = cls._http_get_text_https(cs_url, timeout=min(timeout, 8), max_bytes=256 * 1024)
                sums: Dict[str, str] = {}
                for line in txt.splitlines():
                    m_ln = re.match(r"^([0-9a-fA-F]{64})\s+\*?(.+?)\s*$", line.strip())
                    if m_ln:
                        sums[Path(m_ln.group(2).strip()).name.lower()] = m_ln.group(1).lower()
                for k_url, k_sha in (
                    ("windows_url", "sha256_windows"),
                    ("macos_url", "sha256_macos"),
                    ("source_url", "sha256_source"),
                ):
                    if not rel.get(k_sha) and rel.get(k_url):
                        fname = Path(urllib.parse.urlparse(rel[k_url]).path).name.lower()
                        if fname in sums:
                            rel[k_sha] = sums[fname]
            except Exception:
                continue

    @classmethod
    def fetch_manifest(cls, url: str, timeout: int = 12) -> dict:
        clean_url = _require_https_url(url)
        manifest = None
        if re.search(r"api\.github\.com/repos/[^/]+/[^/]+/releases/latest/?$", clean_url, re.IGNORECASE):
            list_url = re.sub(r"/latest/?$", "?per_page=20", clean_url, flags=re.IGNORECASE)
            try:
                list_data = cls._http_get_json(list_url, timeout=timeout)
                if isinstance(list_data, list) and list_data:
                    manifest = cls.parse_manifest_payload(list_data)
            except Exception:
                manifest = None
        if manifest is None:
            manifest = cls.parse_manifest_payload(cls._http_get_json(clean_url, timeout=timeout))
        cls._hydrate_release_checksums(manifest, timeout=timeout)
        return manifest

    @staticmethod
    def compute_sha256(file_path: Path) -> str:
        h = hashlib.sha256()
        with file_path.open("rb") as f:
            for chunk in iter(lambda: f.read(65536), b""):
                h.update(chunk)
        return h.hexdigest().lower()

    @classmethod
    def verify_sha256(cls, file_path: Path, expected_sha256: str) -> bool:
        """Ścisła weryfikacja SHA-256 (zwraca False dla pustej lub niepoprawnej sumy kontrolnej)."""
        exp = str(expected_sha256 or "").strip().lower()
        if not _SHA256_HEX_RE.match(exp):
            return False
        return cls.compute_sha256(file_path) == exp

    @classmethod
    def create_local_backup(cls, label_note: str = "") -> Optional[Path]:
        """
        Archiwizuje bieżącą wersję programu w katalogu `update_backups/v<wersja>_<timestamp>/`
        przed wykonaniem aktualizacji, aby umożliwić późniejszy powrót jednym kliknięciem.
        """
        ts = datetime.now().strftime("%Y%m%d_%H%M%S")
        b_root = cls.backups_dir()
        b_dir = b_root / f"v{_sanitize_filename(APP_VERSION)}_{ts}"
        b_dir.mkdir(parents=True, exist_ok=True)

        meta = {
            "version": APP_VERSION,
            "created_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
            "note": label_note,
            "platform": sys.platform,
        }

        if not getattr(sys, "frozen", False):
            target_py = Path(__file__).resolve()
            shutil.copy2(target_py, b_dir / target_py.name)
            meta["mode"] = "py"
            meta["filename"] = target_py.name
            (b_dir / "backup_meta.json").write_text(json.dumps(meta, ensure_ascii=False, indent=2), encoding="utf-8")
            return b_dir

        if sys.platform == "win32":
            exe_path = Path(sys.executable).resolve()
            app_dir = exe_path.parent
            internal_dir = app_dir / "_internal"
            if internal_dir.exists() and internal_dir.is_dir():
                # Tryb folderowy (onedir) — archiwizujemy EXE + _internal (bez katalogów backupów)
                app_copy = b_dir / "app_files"
                app_copy.mkdir(parents=True, exist_ok=True)
                shutil.copy2(exe_path, app_copy / exe_path.name)
                shutil.copytree(internal_dir, app_copy / "_internal", dirs_exist_ok=True)
                meta["mode"] = "win_dir"
                meta["exe_name"] = exe_path.name
            else:
                # Tryb pojedynczego pliku (onefile)
                shutil.copy2(exe_path, b_dir / exe_path.name)
                meta["mode"] = "win_exe"
                meta["exe_name"] = exe_path.name
            (b_dir / "backup_meta.json").write_text(json.dumps(meta, ensure_ascii=False, indent=2), encoding="utf-8")
            return b_dir

        return None

    @classmethod
    def list_local_backups(cls) -> List[dict]:
        """Zwraca listę lokalnych kopii zapasowych poprzednich wersji (od najnowszej)."""
        b_root = cls.backups_dir()
        items: List[dict] = []
        if not b_root.exists():
            return items
        for sub in sorted(b_root.iterdir(), key=lambda p: p.name, reverse=True):
            if not sub.is_dir():
                continue
            meta_p = sub / "backup_meta.json"
            if not meta_p.exists():
                continue
            try:
                meta = json.loads(meta_p.read_text(encoding="utf-8"))
                if not isinstance(meta, dict):
                    continue
                meta["path"] = str(sub)
                items.append(meta)
            except Exception:
                continue
        return items

    # Tylko ASCII: Windows PowerShell 5.1 czyta plik bez BOM w kodowaniu systemowym
    _PS_JOB_RUNNER = r"""param([Parameter(Mandatory=$true)][string]$JobFile)
$ErrorActionPreference = 'Stop'
$job = Get-Content -LiteralPath $JobFile -Raw -Encoding UTF8 | ConvertFrom-Json

function Write-Log([string]$text) {
  try { Add-Content -LiteralPath $job.log -Encoding UTF8 -Value ((Get-Date -Format 'yyyy-MM-dd HH:mm:ss') + '  ' + $text) } catch {}
}
function Show-Failure([string]$detail) {
  Write-Log ('FAILED: ' + $detail)
  if ($job.quiet) { return }
  try { [void](New-Object -ComObject WScript.Shell).Popup(($job.fail_text + "`r`n`r`n" + $detail), 0, 'SekonicLAB', 48) } catch {}
}
# Pliki programu bywaja jeszcze chwile zablokowane (antywirus, konczacy sie proces)
function Invoke-Retry([scriptblock]$action) {
  for ($n = 1; ; $n++) {
    try { & $action; return } catch { if ($n -ge 20) { throw }; Start-Sleep -Milliseconds 500 }
  }
}
# Stare pliki sa odsuwane na bok i wracaja na miejsce, gdy cokolwiek sie nie uda
function Install-Items([object[]]$items) {
  $suffix = '.sl_old'
  $moved = New-Object System.Collections.ArrayList
  $added = New-Object System.Collections.ArrayList
  try {
    foreach ($it in $items) {
      $target = $it.target
      $old = $target + $suffix
      if (Test-Path -LiteralPath $old) { Remove-Item -LiteralPath $old -Recurse -Force }
      if (Test-Path -LiteralPath $target) {
        Invoke-Retry { Move-Item -LiteralPath $target -Destination $old }
        [void]$moved.Add($target)
      }
      [void]$added.Add($target)
      Copy-Item -LiteralPath $it.source -Destination $target -Recurse -Force
    }
  } catch {
    $reason = $_.Exception.Message
    foreach ($target in $added) {
      if (Test-Path -LiteralPath $target) { Remove-Item -LiteralPath $target -Recurse -Force -ErrorAction SilentlyContinue }
    }
    foreach ($target in $moved) { Invoke-Retry { Move-Item -LiteralPath ($target + $suffix) -Destination $target } }
    throw $reason
  }
  foreach ($target in $moved) { Remove-Item -LiteralPath ($target + $suffix) -Recurse -Force -ErrorAction SilentlyContinue }
}

$start = $true
try {
  Write-Log ('job ' + $job.mode + ' from ' + $job.src)
  $parentPid = [int]$job.pid
  for ($i = 0; $i -lt 240; $i++) {
    if (-not (Get-Process -Id $parentPid -ErrorAction SilentlyContinue)) { break }
    Start-Sleep -Milliseconds 500
  }
  if (Get-Process -Id $parentPid -ErrorAction SilentlyContinue) { $start = $false; throw 'SekonicLAB is still running.' }

  if ($job.mode -eq 'copy_dir') {
    $items = @(Get-ChildItem -LiteralPath $job.src -Force | ForEach-Object {
      [pscustomobject]@{ source = $_.FullName; target = (Join-Path $job.dst $_.Name) }
    })
    if (-not ($items | Where-Object { $_.target -eq $job.exe })) { throw 'The package does not contain the program file.' }
    Install-Items $items
  } elseif ($job.mode -eq 'copy_exe') {
    Install-Items @([pscustomobject]@{ source = $job.src; target = $job.dst })
  } elseif ($job.mode -eq 'run_installer') {
    $p = Start-Process -FilePath $job.src -ArgumentList @('/CLOSEAPPLICATIONS', '/RESTARTAPPLICATIONS') -Wait -PassThru
    Write-Log ('installer exit code ' + $p.ExitCode)
    # Po udanej instalacji program uruchamia kreator; po anulowaniu wraca dotychczasowa wersja
    if ($p.ExitCode -eq 0) { $start = $false }
  } else {
    throw ('Unknown job mode: ' + $job.mode)
  }
  Write-Log 'done'
} catch {
  Show-Failure $_.Exception.Message
} finally {
  if ($start) { try { Start-Process -FilePath $job.exe } catch { Write-Log ('start failed: ' + $_.Exception.Message) } }
  foreach ($dir in @($job.cleanup_dl, $job.cleanup_stage)) {
    if ($dir -and (Test-Path -LiteralPath $dir)) { Remove-Item -LiteralPath $dir -Recurse -Force -ErrorAction SilentlyContinue }
  }
}
"""

    @classmethod
    def _launch_windows_update_job(cls, stage_dir: Path, job_payload: dict) -> None:
        """Uruchamia statyczny skrypt PowerShell z pliku JSON (eliminuje wstrzykiwanie komend .bat/cmd)."""
        job_file = stage_dir / "update_job.json"
        ps1_file = stage_dir / "apply_update.ps1"
        payload = {
            **job_payload,
            "log": str(_app_base_dir() / "update.log"),
            "fail_text": t_bi(
                "The update was not installed. The previous version stays in place.",
                "Aktualizacja nie została zainstalowana. Zostaje poprzednia wersja programu.",
            ),
        }
        job_file.write_text(json.dumps(payload, ensure_ascii=False, indent=2), encoding="utf-8")
        ps1_file.write_bytes(cls._PS_JOB_RUNNER.replace("\n", "\r\n").encode("ascii"))
        subprocess.Popen(
            [
                _win_system32_exe(r"WindowsPowerShell\v1.0\powershell.exe"),
                "-NoProfile",
                "-ExecutionPolicy",
                "Bypass",
                "-File",
                str(ps1_file),
                "-JobFile",
                str(job_file),
            ],
            creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0),
        )

    @classmethod
    def restore_local_backup(cls, backup_dir: Path) -> Tuple[bool, str, bool]:
        """Przywraca wybraną lokalną kopię zapasową poprzedniej wersji programu (z walidacją ścieżek)."""
        b_root = cls.backups_dir().resolve()
        try:
            b_resolved = backup_dir.resolve()
        except Exception:
            return False, "Niepoprawna ścieżka kopii zapasowej.", False
        if not b_resolved.is_relative_to(b_root) or b_resolved == b_root or b_resolved.is_symlink():
            return False, "Wybrany folder kopii zapasowej znajduje się poza bezpiecznym katalogiem update_backups.", False

        meta_p = b_resolved / "backup_meta.json"
        if not meta_p.exists() or meta_p.is_symlink():
            return False, "Wybrany folder nie zawiera poprawnej kopii zapasowej (brak backup_meta.json).", False
        try:
            meta = json.loads(meta_p.read_text(encoding="utf-8"))
        except Exception as exc:
            return False, f"Nie można odczytać metadanych kopii zapasowej: {exc}", False

        mode = str(meta.get("mode") or "")
        ver = str(meta.get("version") or "?")

        if mode == "py" and not getattr(sys, "frozen", False):
            fname = str(meta.get("filename") or "sekoniclab.py")
            if Path(fname).name != fname or not fname.lower().endswith(".py"):
                return False, "Niebezpieczna nazwa pliku źródłowego w metadanych kopii zapasowej.", False
            src_py = (b_resolved / fname).resolve()
            if not src_py.is_relative_to(b_resolved) or not src_py.exists() or src_py.is_symlink():
                return False, f"Brak pliku źródłowego w kopii zapasowej: {src_py}", False
            target_py = Path(__file__).resolve()
            shutil.copy2(src_py, target_py)
            return True, f"Przywrócono poprzednią wersję v{ver} ({target_py.name}).\nUruchom ponownie program.", True

        if sys.platform == "win32" and getattr(sys, "frozen", False):
            exe_path = Path(sys.executable).resolve()
            app_dir = exe_path.parent
            pid = os.getpid()
            upd_stage = Path(tempfile.mkdtemp(prefix="sekoniclab_rollback_", dir=str(_private_app_tmp_dir())))

            if mode == "win_dir":
                src_dir = (b_resolved / "app_files").resolve()
                if not src_dir.is_relative_to(b_resolved) or not src_dir.exists() or src_dir.is_symlink():
                    return False, f"Brak katalogu app_files w kopii zapasowej: {src_dir}", False
                cls._launch_windows_update_job(
                    upd_stage,
                    {"pid": pid, "mode": "copy_dir", "src": str(src_dir), "dst": str(app_dir), "exe": str(exe_path), "cleanup_stage": str(upd_stage), "cleanup_dl": ""},
                )
                return True, f"Przywracanie wersji v{ver} — aplikacja zostanie zamknięta, cofnięta i uruchomiona ponownie.", True

            if mode == "win_exe":
                exe_name = str(meta.get("exe_name") or exe_path.name)
                if Path(exe_name).name != exe_name or not exe_name.lower().endswith(".exe"):
                    return False, "Niebezpieczna nazwa pliku EXE w metadanych kopii zapasowej.", False
                src_exe = (b_resolved / exe_name).resolve()
                if not src_exe.is_relative_to(b_resolved) or not src_exe.exists() or src_exe.is_symlink():
                    return False, f"Brak pliku EXE w kopii zapasowej: {src_exe}", False
                cls._launch_windows_update_job(
                    upd_stage,
                    {"pid": pid, "mode": "copy_exe", "src": str(src_exe), "dst": str(exe_path), "exe": str(exe_path), "cleanup_stage": str(upd_stage), "cleanup_dl": ""},
                )
                return True, f"Przywracanie wersji v{ver} — aplikacja zostanie zamknięta, cofnięta i uruchomiona ponownie.", True

        return False, "Ta kopia zapasowa nie pasuje do bieżącego trybu uruchomienia programu.", False

    @classmethod
    def apply_downloaded_update(cls, downloaded_path: Path, target_version: str = "") -> Tuple[bool, str, bool]:
        """
        Tworzy automatyczną kopię zapasową bieżącej wersji w `update_backups/`, a następnie
        instaluje pobraną wersję (bezpieczne rozpakowanie ZIP i statyczny skrypt PowerShell bez cmd/.bat):
        - Tryb .py: archiwizuje bieżący plik w `update_backups/` i podmienia `sekoniclab.py`.
        - Tryb Windows .exe/.zip: archiwizuje bieżącą wersję i uruchamia statyczny `apply_update.ps1` z `update_job.json`.
        - Tryb macOS .dmg/.zip: zapisuje do ~/Downloads i otwiera w Finderze (nie nadpisuje automatycznie).
        Zwraca (ok, komunikat, should_exit_app).
        """
        low = downloaded_path.name.lower()
        ver_note = f"Przed instalacją v{target_version}" if target_version else "Przed aktualizacją"

        if not getattr(sys, "frozen", False) and low.endswith(".py"):
            b_dir = cls.create_local_backup(label_note=ver_note)
            target_py = Path(__file__).resolve()
            shutil.copy2(downloaded_path, target_py)
            b_info = f"\nKopia poprzedniej wersji zapisana w: {b_dir}" if b_dir else ""
            return True, f"Zainstalowano {target_py.name}.{b_info}\nUruchom ponownie program, aby wczytać zmianę.", True

        if sys.platform == "win32" and getattr(sys, "frozen", False):
            b_dir = cls.create_local_backup(label_note=ver_note)
            exe_path = Path(sys.executable).resolve()
            app_dir = exe_path.parent
            pid = os.getpid()
            upd_stage = Path(tempfile.mkdtemp(prefix="sekoniclab_upd_", dir=str(_private_app_tmp_dir())))
            dl_parent = str(downloaded_path.resolve().parent) if downloaded_path.resolve().parent.name.startswith("sekoniclab_dl_") else ""
            b_info = f"\nKopia zapasowa bieżącej wersji: {b_dir.name}" if b_dir else ""

            if low.endswith(".zip"):
                extract_dir = upd_stage / "extracted"
                _safe_extract_zip(downloaded_path, extract_dir)
                entries = list(extract_dir.iterdir())
                src_dir = entries[0] if (len(entries) == 1 and entries[0].is_dir()) else extract_dir
                cls._launch_windows_update_job(
                    upd_stage,
                    {"pid": pid, "mode": "copy_dir", "src": str(src_dir), "dst": str(app_dir), "exe": str(exe_path), "cleanup_stage": str(upd_stage), "cleanup_dl": dl_parent},
                )
                return True, f"Pakiet gotowy — aplikacja zostanie zamknięta, zaktualizowana i uruchomiona ponownie.{b_info}", True

            if low.endswith(".exe"):
                is_installer_exe = ("setup" in low) or ("install" in low)
                if is_installer_exe:
                    cls._launch_windows_update_job(
                        upd_stage,
                        {"pid": pid, "mode": "run_installer", "src": str(downloaded_path.resolve()), "dst": "", "exe": str(exe_path), "cleanup_stage": str(upd_stage), "cleanup_dl": dl_parent},
                    )
                    return True, t_bi(
                        f"Installer ready — SekonicLAB will now close and launch the Setup wizard.{b_info}",
                        f"Instalator gotowy — SekonicLAB zostanie teraz zamknięty i uruchomi kreator instalacji.{b_info}",
                    ), True

                cls._launch_windows_update_job(
                    upd_stage,
                    {"pid": pid, "mode": "copy_exe", "src": str(downloaded_path.resolve()), "dst": str(exe_path), "exe": str(exe_path), "cleanup_stage": str(upd_stage), "cleanup_dl": dl_parent},
                )
                return True, f"Plik gotowy — aplikacja zostanie zamknięta, podmieniona i uruchomiona ponownie.{b_info}", True

        dl_dir = Path.home() / "Downloads"
        dl_dir.mkdir(parents=True, exist_ok=True)
        dest = dl_dir / _sanitize_filename(downloaded_path.name)
        shutil.copy2(downloaded_path, dest)
        try:
            if downloaded_path.resolve().parent.name.startswith("sekoniclab_dl_"):
                shutil.rmtree(downloaded_path.resolve().parent, ignore_errors=True)
        except Exception:
            pass
        if sys.platform == "darwin":
            if dest.suffix.lower() == ".dmg":
                try:
                    subprocess.Popen(["/usr/bin/open", str(dest)])
                except Exception:
                    pass
                return True, f"Pobrano pakiet do:\n{dest}\nOtworzono obraz .dmg — przeciągnij SekonicLAB.app do folderu Applications.", False
            try:
                subprocess.Popen(["/usr/bin/open", "-R", str(dest)])
            except Exception:
                pass
            return True, f"Pobrano pakiet do:\n{dest}\nZaznaczono plik w Finderze (ze względów bezpieczeństwa automatycznie montowane są wyłącznie obrazy .dmg).", False
        return True, f"Pobrano pakiet do:\n{dest}", False


class UpdateCheckWorker(QThread):
    checked = Signal(dict)
    failed = Signal(str)

    def __init__(self, url: str):
        super().__init__()
        self.url = url

    def run(self):
        try:
            manifest = OnlineUpdater.fetch_manifest(self.url)
            self.checked.emit(manifest)
        except Exception as exc:
            self.failed.emit(str(exc))


class UpdateDownloadWorker(QThread):
    progress = Signal(int)
    finished_file = Signal(str)
    failed = Signal(str)

    def __init__(self, url: str, expected_sha256: str = ""):
        super().__init__()
        self.url = url
        self.expected_sha256 = str(expected_sha256 or "").strip().lower()
        self.actual_sha256: str = ""
        self.sha256_verified: bool = False

    def run(self):
        out_path: Optional[Path] = None
        try:
            safe_url = _require_https_url(self.url)
            req = urllib.request.Request(safe_url, headers={"User-Agent": f"SekonicLAB/{APP_VERSION}"})
            fname = Path(urllib.parse.urlparse(safe_url).path).name or "sekoniclab_update.bin"
            _cleanup_stale_tmp_dirs()
            out_dir = Path(tempfile.mkdtemp(prefix="sekoniclab_dl_", dir=str(_private_app_tmp_dir())))
            out_path = out_dir / _sanitize_filename(fname)
            with _https_urlopen(req, timeout=45) as resp:
                total = int(resp.headers.get("Content-Length") or 0)
                if total > MAX_UPDATE_DOWNLOAD_BYTES:
                    raise RuntimeError("Plik aktualizacji przekracza maksymalny dopuszczalny rozmiar (500 MB).")
                done = 0
                with out_path.open("wb") as f:
                    while True:
                        chunk = resp.read(65536)
                        if not chunk:
                            break
                        done += len(chunk)
                        if done > MAX_UPDATE_DOWNLOAD_BYTES:
                            raise RuntimeError("Pobieranie przerwane — przekroczono limit rozmiaru (500 MB).")
                        f.write(chunk)
                        if total > 0:
                            self.progress.emit(min(100, int(done * 100 / total)))
            self.progress.emit(100)
            self.actual_sha256 = OnlineUpdater.compute_sha256(out_path)
            if self.expected_sha256:
                if not OnlineUpdater.verify_sha256(out_path, self.expected_sha256):
                    try:
                        out_path.unlink(missing_ok=True)
                    except Exception:
                        pass
                    raise RuntimeError("Suma kontrolna SHA-256 pobranego pliku nie zgadza się z manifestem! Plik został usunięty.")
                self.sha256_verified = True
            else:
                self.sha256_verified = False
            self.finished_file.emit(str(out_path))
        except Exception as exc:
            if out_path is not None:
                try:
                    out_path.unlink(missing_ok=True)
                except Exception:
                    pass
            self.failed.emit(str(exc))


class OnlineUpdateDialog(QDialog):
    """Okno aktualizacji online, instalacji dowolnej starszej wersji z serwera oraz przywracania kopii lokalnej."""

    def __init__(self, studio: "SekonicLAB", parent: Optional[QWidget] = None):
        super().__init__(parent or studio)
        self.studio = studio
        self.setWindowTitle(t_bi(f"Update & Versions — {APP_DISPLAY_NAME}", f"Aktualizacja i wersje — {APP_DISPLAY_NAME}"))
        self.resize(600, 520)
        self.setStyleSheet(studio.styleSheet())
        self._cfg = OnlineUpdater.load_config()
        self._manifest: Optional[dict] = None
        self._releases: List[dict] = []
        self._selected_release: Optional[dict] = None
        self._check_worker: Optional[UpdateCheckWorker] = None
        self._dl_worker: Optional[UpdateDownloadWorker] = None

        lay = QVBoxLayout(self)
        lay.setContentsMargins(12, 12, 12, 12)
        lay.setSpacing(8)

        lbl_ver = QLabel(
            t_bi(
                f"Installed version: <b>{APP_DISPLAY_NAME}</b>  "
                f"<span style='color:{GEMINI_TEXT_DIM};font-size:11px;'>(automatic backup is created in update_backups/ before each update)</span>",
                f"Zainstalowana wersja: <b>{APP_DISPLAY_NAME}</b>  "
                f"<span style='color:{GEMINI_TEXT_DIM};font-size:11px;'>(przed każdą aktualizacją tworzona jest kopia w update_backups/)</span>",
            )
        )
        lbl_ver.setStyleSheet("font-size: 13px; color: #FFFFFF;")
        lay.addWidget(lbl_ver)

        form = QFormLayout()
        self.ed_url = QLineEdit(str(self._cfg.get("manifest_url") or ""))
        self.ed_url.setPlaceholderText("https://api.github.com/repos/OWNER/REPO/releases/latest  /  https://.../update_manifest.json")
        self.chk_auto = QCheckBox(t_bi("Check for updates automatically on startup", "Sprawdzaj aktualizacje automatycznie przy starcie programu"))
        self.chk_auto.setChecked(bool(self._cfg.get("auto_check_on_startup", False)))

        self.cmb_version = QComboBox()
        self.cmb_version.setEnabled(False)
        self.cmb_version.currentIndexChanged.connect(self._on_version_selected)

        form.addRow(t_bi("Manifest / GitHub URL:", "Adres manifestu / GitHub:"), self.ed_url)
        form.addRow("", self.chk_auto)
        form.addRow(t_bi("Available online versions:", "Dostępne wersje online:"), self.cmb_version)
        lay.addLayout(form)

        row_btn = QHBoxLayout()
        self.btn_check = QPushButton(t_bi("🔍 Check Versions", "🔍 Sprawdź wersje"))
        self.btn_check.setObjectName("PrimaryBtn")
        self.btn_check.clicked.connect(self._on_check)

        self.btn_install = QPushButton(t_bi("⬇ Install Selected Version", "⬇ Zainstaluj wybraną wersję"))
        self.btn_install.setObjectName("StartSeriesBtn")
        self.btn_install.setEnabled(False)
        self.btn_install.clicked.connect(self._on_download_and_install)

        self.btn_example = QPushButton(t_bi("JSON Example", "Wzór JSON"))
        self.btn_example.setToolTip(t_bi("Show sample update_manifest.json with previous versions", "Pokaż przykładowy plik update_manifest.json z listą poprzednich wersji"))
        self.btn_example.clicked.connect(self._show_manifest_example)

        row_btn.addWidget(self.btn_check)
        row_btn.addWidget(self.btn_install)
        row_btn.addWidget(self.btn_example)
        lay.addLayout(row_btn)

        self.lbl_status = QLabel(t_bi("Enter a JSON manifest URL or GitHub Releases API URL and click 'Check Versions'.", "Wpisz adres manifestu JSON lub GitHub Releases API i kliknij 'Sprawdź wersje'."))
        self.lbl_status.setWordWrap(True)
        self.lbl_status.setStyleSheet(f"color: {GEMINI_TEXT_MUTED}; font-weight: 600;")
        lay.addWidget(self.lbl_status)

        self.progress = QProgressBar()
        self.progress.setRange(0, 100)
        self.progress.setValue(0)
        self.progress.setVisible(False)
        lay.addWidget(self.progress)

        self.txt_notes = QTextEdit()
        self.txt_notes.setReadOnly(True)
        self.txt_notes.setPlaceholderText(t_bi("Release notes (changelog) for the selected version will appear here…", "Opis zmian (changelog) wybranej wersji pojawi się tutaj…"))
        self.txt_notes.setStyleSheet(
            f"QTextEdit {{ background-color: {GEMINI_SURFACE}; border: 1px solid {GEMINI_BORDER}; border-radius: 6px; padding: 6px; }}"
        )
        lay.addWidget(self.txt_notes, 1)

        grp_bak = QGroupBox(t_bi("Local backups of previous versions (offline rollback)", "Lokalne kopie poprzednich wersji (powrót bez internetu)"))
        bak_lay = QHBoxLayout(grp_bak)
        bak_lay.setSpacing(6)
        self.cmb_backups = QComboBox()
        self.btn_restore_bak = QPushButton(t_bi("↩ Restore Selected Backup", "↩ Przywróć wybraną kopię"))
        self.btn_restore_bak.clicked.connect(self._on_restore_local_backup)
        self.btn_refresh_bak = QPushButton("↻")
        self.btn_refresh_bak.setFixedWidth(30)
        self.btn_refresh_bak.setToolTip(t_bi("Refresh local backups list", "Odśwież listę lokalnych kopii"))
        self.btn_refresh_bak.clicked.connect(self._refresh_local_backups)
        bak_lay.addWidget(self.cmb_backups, 1)
        bak_lay.addWidget(self.btn_restore_bak)
        bak_lay.addWidget(self.btn_refresh_bak)
        lay.addWidget(grp_bak)

        foot = QHBoxLayout()
        foot.addStretch()
        btn_close = QPushButton(t_bi("Close", "Zamknij"))
        btn_close.clicked.connect(self.accept)
        foot.addWidget(btn_close)
        lay.addLayout(foot)

        self._refresh_local_backups()

    def _save_ui_config(self):
        self._cfg["manifest_url"] = self.ed_url.text().strip()
        self._cfg["auto_check_on_startup"] = self.chk_auto.isChecked()
        OnlineUpdater.save_config(self._cfg)

    def _refresh_local_backups(self):
        self.cmb_backups.clear()
        backups = OnlineUpdater.list_local_backups()
        if not backups:
            self.cmb_backups.addItem(
                t_bi(
                    "No local backups saved (created automatically during updates)",
                    "Brak zapisanych kopii lokalnych (tworzą się automatycznie przy aktualizacji)",
                ),
                "",
            )
            self.btn_restore_bak.setEnabled(False)
            return
        for b in backups:
            ver = b.get("version", "?")
            dt = b.get("created_at", "")
            note = b.get("note", "")
            label = f"v{ver}  ({dt})" + (f" — {note}" if note else "")
            self.cmb_backups.addItem(label, b.get("path", ""))
        self.btn_restore_bak.setEnabled(True)

    def _on_restore_local_backup(self):
        b_path_str = str(self.cmb_backups.currentData() or "").strip()
        if not b_path_str:
            return
        reply = QMessageBox.question(
            self,
            t_bi("Restore Previous Version", "Przywracanie poprzedniej wersji"),
            t_bi(
                f"Are you sure you want to restore the selected backup:\n{self.cmb_backups.currentText()}?",
                f"Czy na pewno chcesz przywrócić wybraną kopię zapasową:\n{self.cmb_backups.currentText()}?",
            ),
            QMessageBox.Yes | QMessageBox.No,
            QMessageBox.No,
        )
        if reply != QMessageBox.Yes:
            return
        if not self.studio.confirm_unsaved_before_exit():
            return
        try:
            ok, msg, should_exit = OnlineUpdater.restore_local_backup(Path(b_path_str))
        except OSError as exc:
            ok, msg, should_exit = False, str(exc), False
        if ok:
            QMessageBox.information(self, t_bi("Rollback to Previous Version", "Powrót do poprzedniej wersji"), msg)
            if should_exit:
                self.studio._exit_confirmed = True
                self.accept()
                QApplication.quit()
        else:
            QMessageBox.warning(self, t_bi("Rollback to Previous Version", "Powrót do poprzedniej wersji"), msg)

    def _on_check(self):
        self._save_ui_config()
        url = self.ed_url.text().strip()
        if not url:
            QMessageBox.information(
                self,
                t_bi("Missing Update URL", "Brak adresu aktualizacji"),
                t_bi(
                    "Enter the URL of update_manifest.json or GitHub Releases API\n"
                    "(e.g. https://api.github.com/repos/owner/repo/releases/latest).",
                    "Podaj adres URL pliku update_manifest.json lub GitHub Releases API\n"
                    "(np. https://api.github.com/repos/uzytkownik/sekoniclab/releases/latest).",
                ),
            )
            return

        self.btn_check.setEnabled(False)
        self.btn_install.setEnabled(False)
        self.cmb_version.setEnabled(False)
        self.lbl_status.setText(t_bi("Checking available online versions…", "Sprawdzanie dostępnych wersji online…"))
        self.lbl_status.setStyleSheet(f"color: {GEMINI_TEXT_MUTED}; font-weight: 600;")
        self._check_worker = UpdateCheckWorker(url)
        self._check_worker.checked.connect(self._on_checked)
        self._check_worker.failed.connect(self._on_check_failed)
        self._check_worker.start()

    def _on_checked(self, manifest: dict):
        self.btn_check.setEnabled(True)
        self._manifest = manifest
        self._releases = list(manifest.get("releases") or [manifest])

        self.cmb_version.blockSignals(True)
        self.cmb_version.clear()
        for rel in self._releases:
            rver = rel.get("version", "?")
            cmp = OnlineUpdater.compare_versions(rver, APP_VERSION)
            tag = (
                t_bi("newer", "nowsza")
                if cmp > 0
                else (t_bi("current", "obecna") if cmp == 0 else t_bi("previous", "poprzednia"))
            )
            dt = f", {rel['date']}" if rel.get("date") else ""
            self.cmb_version.addItem(f"SekonicLAB v{rver} ({tag}{dt})")
        self.cmb_version.setEnabled(len(self._releases) > 0)
        self.cmb_version.setCurrentIndex(0)
        self.cmb_version.blockSignals(False)
        self._on_version_selected(0)

    def _on_version_selected(self, idx: int):
        if not (0 <= idx < len(self._releases)):
            self._selected_release = None
            self.btn_install.setEnabled(False)
            return
        rel = self._releases[idx]
        self._selected_release = rel
        rver = rel.get("version", "?")
        dl_url, _ = OnlineUpdater.pick_download_target(rel)
        self.txt_notes.setPlainText(rel.get("notes") or t_bi("(No release notes in manifest)", "(Brak opisu zmian w manifeście)"))

        cmp = OnlineUpdater.compare_versions(rver, APP_VERSION)
        if not dl_url:
            if cmp == 0:
                self.lbl_status.setText(
                    t_bi(
                        f"You have the latest version SekonicLAB v{rver}",
                        f"Masz najnowszą wersję SekonicLAB v{rver}",
                    )
                )
                self.lbl_status.setStyleSheet(f"color: {GEMINI_GREEN}; font-weight: 700;")
            else:
                self.lbl_status.setText(
                    t_bi(
                        f"Version v{rver} has no download link for this platform.",
                        f"Wersja v{rver} nie zawiera linku pobierania dla tej platformy.",
                    )
                )
                self.lbl_status.setStyleSheet(f"color: {GEMINI_AMBER}; font-weight: 600;")
            self.btn_install.setEnabled(False)
            return

        if cmp > 0:
            self.lbl_status.setText(
                t_bi(
                    f"A newer version is available: SekonicLAB v{rver} (current: v{APP_VERSION}).",
                    f"Dostępna jest nowsza wersja: SekonicLAB v{rver} (obecna: v{APP_VERSION}).",
                )
            )
            self.lbl_status.setStyleSheet(f"color: {GEMINI_RED}; font-weight: 700;")
            self.btn_install.setText(t_bi(f"⬇ Update to v{rver}", f"⬇ Aktualizuj do v{rver}"))
            self.btn_install.setEnabled(True)
        elif cmp < 0:
            self.lbl_status.setText(
                t_bi(
                    f"Selected older version: SekonicLAB v{rver} (rollback from v{APP_VERSION}).",
                    f"Wybrano starszą wersję: SekonicLAB v{rver} (cofnięcie z v{APP_VERSION}).",
                )
            )
            self.lbl_status.setStyleSheet(f"color: {GEMINI_AMBER}; font-weight: 700;")
            self.btn_install.setText(t_bi(f"↩ Install previous v{rver}", f"↩ Zainstaluj poprzednią v{rver}"))
            self.btn_install.setEnabled(True)
        else:
            self.lbl_status.setText(
                t_bi(
                    f"You have the latest version SekonicLAB v{rver}",
                    f"Masz najnowszą wersję SekonicLAB v{rver}",
                )
            )
            self.lbl_status.setStyleSheet(f"color: {GEMINI_GREEN}; font-weight: 700;")
            self.btn_install.setText(t_bi(f"↻ Reinstall v{rver}", f"↻ Przeinstaluj v{rver}"))
            self.btn_install.setEnabled(True)

    def _on_check_failed(self, err: str):
        self.btn_check.setEnabled(True)
        self.lbl_status.setText(t_bi(f"Error checking updates: {err}", f"Błąd sprawdzania aktualizacji: {err}"))
        self.lbl_status.setStyleSheet(f"color: {GEMINI_RED}; font-weight: 600;")

    def _on_download_and_install(self):
        rel = self._selected_release or self._manifest
        if not rel:
            return
        rver = str(rel.get("version") or "?")
        dl_url, sha = OnlineUpdater.pick_download_target(rel)
        if not dl_url:
            QMessageBox.warning(self, t_bi("Update", "Aktualizacja"), t_bi("No download URL for the current platform.", "Brak adresu pobierania dla bieżącej platformy."))
            return

        if OnlineUpdater.compare_versions(rver, APP_VERSION) < 0:
            ans = QMessageBox.question(
                self,
                t_bi("Install Older Version", "Instalacja starszej wersji"),
                t_bi(
                    f"You are about to install an older version SekonicLAB v{rver} (replacing v{APP_VERSION}).\n"
                    "The current version will be backed up in update_backups/.\n\nContinue?",
                    f"Zamierzasz zainstalować starszą wersję SekonicLAB v{rver} (zamiast v{APP_VERSION}).\n"
                    "Obecna wersja zostanie wcześniej zarchiwizowana w katalogu update_backups/.\n\nKontynuować?",
                ),
                QMessageBox.Yes | QMessageBox.No,
                QMessageBox.No,
            )
            if ans != QMessageBox.Yes:
                return

        self.btn_check.setEnabled(False)
        self.btn_install.setEnabled(False)
        self.cmb_version.setEnabled(False)
        self.progress.setVisible(True)
        self.progress.setValue(0)
        self.lbl_status.setText(t_bi(f"Downloading SekonicLAB v{rver} from {dl_url}…", f"Pobieranie SekonicLAB v{rver} z {dl_url}…"))

        self._dl_worker = UpdateDownloadWorker(dl_url, sha)
        self._dl_worker.progress.connect(self.progress.setValue)
        self._dl_worker.finished_file.connect(self._on_download_finished)
        self._dl_worker.failed.connect(self._on_download_failed)
        self._dl_worker.start()

    def _on_download_finished(self, path_str: str):
        self.btn_check.setEnabled(True)
        self.cmb_version.setEnabled(bool(self._releases))
        rel = self._selected_release or self._manifest or {}
        rver = str(rel.get("version") or "")
        dl_path = Path(path_str)
        actual_sha = getattr(self._dl_worker, "actual_sha256", "") if self._dl_worker else ""
        sha_ok = bool(getattr(self._dl_worker, "sha256_verified", False)) if self._dl_worker else False
        if not sha_ok:
            dl_url, _ = OnlineUpdater.pick_download_target(rel)
            ans = QMessageBox.warning(
                self,
                t_bi("Unverified Package Checksum", "Brak sumy kontrolnej SHA-256"),
                t_bi(
                    f"The update manifest/release did not provide a SHA-256 checksum for this file.\n\n"
                    f"File: {dl_path.name}\nSource: {dl_url}\nComputed SHA-256:\n{actual_sha}\n\n"
                    "Only proceed if you trust this release source. Continue installation?",
                    f"Manifest / wydanie nie zawiera sumy kontrolnej SHA-256 dla pobranego pliku.\n\n"
                    f"Plik: {dl_path.name}\nŹródło: {dl_url}\nObliczone SHA-256:\n{actual_sha}\n\n"
                    "Kontynuuj wyłącznie, jeśli ufasz temu wydaniu. Czy zainstalować pakiet?",
                ),
                QMessageBox.Yes | QMessageBox.No,
                QMessageBox.No,
            )
            if ans != QMessageBox.Yes:
                try:
                    dl_path.unlink(missing_ok=True)
                except Exception:
                    pass
                self.lbl_status.setText(t_bi("Installation cancelled by user (unverified SHA-256).", "Anulowano instalację (brak weryfikacji SHA-256)."))
                self.lbl_status.setStyleSheet(f"color: {GEMINI_AMBER}; font-weight: 600;")
                self.btn_install.setEnabled(True)
                return
        if not self.studio.confirm_unsaved_before_exit():
            self.lbl_status.setText(t_bi("Installation cancelled — unsaved measurements.", "Przerwano instalację — są niezapisane pomiary."))
            self.btn_install.setEnabled(True)
            return
        try:
            ok, msg, should_exit = OnlineUpdater.apply_downloaded_update(dl_path, target_version=rver)
        except (OSError, RuntimeError, zipfile.BadZipFile) as exc:
            ok, msg, should_exit = False, t_bi(f"Update failed: {exc}", f"Aktualizacja nie powiodła się: {exc}"), False
            self.btn_install.setEnabled(True)
        self._refresh_local_backups()
        if ok:
            self.lbl_status.setText(t_bi("Package downloaded and ready.", "Pakiet został pobrany i przygotowany."))
            QMessageBox.information(self, t_bi("Online Update", "Aktualizacja online"), msg)
            if should_exit:
                self.studio._exit_confirmed = True
                self.accept()
                QApplication.quit()
        else:
            self.lbl_status.setText(msg)
            QMessageBox.warning(self, t_bi("Online Update", "Aktualizacja online"), msg)

    def _on_download_failed(self, err: str):
        self.btn_check.setEnabled(True)
        self.btn_install.setEnabled(True)
        self.cmb_version.setEnabled(bool(self._releases))
        self.lbl_status.setText(t_bi(f"Download error: {err}", f"Błąd pobierania: {err}"))
        self.lbl_status.setStyleSheet(f"color: {GEMINI_RED}; font-weight: 600;")

    def _show_manifest_example(self):
        example = {
            "version": "1.1.0",
            "date": "2026-12-20",
            "notes": "- Nowe funkcje i poprawki stabilności",
            "windows_url": "https://twoj-serwer.pl/sekoniclab/SekonicLAB_win_1.1.0.zip",
            "macos_url": "https://twoj-serwer.pl/sekoniclab/SekonicLAB_1.1.0.dmg",
            "source_url": "https://twoj-serwer.pl/sekoniclab/sekoniclab.py",
            "sha256_windows": "",
            "sha256_macos": "",
            "sha256_source": "",
            "releases": [
                {
                    "version": "1.0.0",
                    "date": "2026-12-19",
                    "notes": "- Pierwsze wydanie SekonicLAB v1.0.0",
                    "windows_url": "https://twoj-serwer.pl/sekoniclab/SekonicLAB_win_1.0.0.zip",
                    "macos_url": "https://twoj-serwer.pl/sekoniclab/SekonicLAB_1.0.0.dmg",
                    "source_url": "https://twoj-serwer.pl/sekoniclab/sekoniclab_1.0.0.py"
                }
            ]
        }
        self.txt_notes.setPlainText(
            "Przykładowy plik update_manifest.json z listą poprzednich wersji "
            "(przy GitHub Releases API lista starszych wydań pobierana jest automatycznie):\n\n"
            + json.dumps(example, ensure_ascii=False, indent=2)
        )

class SekonicLAB(QMainWindow):
    # Indeksy kolumn złączonej tabeli pomiarów (Measurement Manager + Tabela wyników)
    COL_VIS = 0
    COL_FLAG = 1
    COL_NR = 2
    COL_NAME = 3
    COL_HEX = 4
    COL_TIME = 5
    COL_DT = 6
    COL_QA = 7
    COL_CCT = 8
    COL_CIE_XY = 9
    COL_CCI = 10
    COL_DUV = 11
    COL_LUX = 12
    COL_EE = 13
    COL_Y = 14
    COL_PPFD = 15
    COL_MEL = 16
    COL_RA = 17
    COL_R9 = 18
    COL_TLCI = 19
    COL_SSI = 20
    COL_TM30 = 21
    COL_WL = 22
    FIRST_TOGGLE_COL = 4

    INSPECTOR_CATEGORIES = [
        ("project", "Project &\nMetadata", "Project & Metadata"),
        ("kpi", "Current\nMeasurement", "Current Measurement — KPI Indicators"),
        ("export", "Export &\nImport", "Export & Import Data"),
        ("reports", "Reports", "Reports — Designer & Export"),
        ("setup", "Setup", "Setup"),
    ]

    @classmethod
    def inspector_categories_localized(cls) -> List[Tuple[str, str, str]]:
        return [
            ("project", t_bi("Project &\nMetadata", "Projekt i\nMetadane"), t_bi("Project & Metadata", "Projekt i Metadane")),
            ("kpi", t_bi("Current\nMeasurement", "Pomiar\nbieżący"), t_bi("Current Measurement — KPI Indicators", "Pomiar bieżący — Wskaźniki KPI")),
            ("export", t_bi("Export &\nImport", "Eksport i\nImport"), t_bi("Export & Import Data", "Eksport i Import danych")),
            ("reports", t_bi("Reports", "Raporty"), t_bi("Reports — Designer & Export", "Raporty — Kreator i Eksport")),
            ("setup", "Setup", "Setup"),
        ]

    def __init__(self):
        super().__init__()
        self.setWindowTitle(APP_DISPLAY_NAME)
        self.setMinimumSize(1180, 680)
        self.resize(1480, 900)

        self.adapter = SekonicHardwareAdapter()
        self.engine = ColorimetryEngine()
        self.ies_builder = IESPhotometryBuilder()

        self.measurements: List[MeasurementResult] = []
        self._next_measurement_id = 1
        self._name_counters: Dict[str, int] = {}
        self._syncing_tables = False
        self._syncing_metadata = False
        self._dirty_data = False
        self._exit_confirmed = False   # aktualizacja zapytała już o niezapisane pomiary
        self._dirty_tabs: Set[int] = set()
        self._sync_draw = False
        self._last_series_plot_time = 0.0
        self._series_plot_min_interval = 0.15
        self.current_result: Optional[MeasurementResult] = None
        self.baseline_result: Optional[MeasurementResult] = None
        self.dark_spd: Optional[np.ndarray] = None
        self.worker: Optional[MeasurementWorker] = None
        self._active_workers: List[MeasurementWorker] = []
        self._background_tasks: List[BackgroundTask] = []
        self._driver_status_task: Optional[BackgroundTask] = None
        self._last_saved_mono: Optional[float] = None
        self._dark_source: str = ""
        self._gl_scan_worker: Optional[GLSpectisWiFiScannerWorker] = None
        self._saved_ies_col_widths: List[int] = []

        self.project_metadata: Dict[str, object] = self._default_project_metadata()
        self._export_base_dir: Optional[str] = None
        self._floating_table_win: Optional[_FloatingTableWindow] = None
        self._saved_left_v_sizes: List[int] = [520, 260]
        self._is_table_floating: bool = False

        self.series_running = False
        self.series_target_count = 0
        self.series_done_count = 0
        self.series_start_time = 0.0
        self.next_shot_time = 0.0
        self.series_base_name = ""
        self.series_save_to_history = True
        self._series_token = 0           # numer bieżącej serii; wynik ze starszym numerem nie liczy się do nowej
        self._series_errors_in_row = 0
        self._series_lost_count = 0
        self._series_retry_pending = False
        self._series_shot: Optional[Tuple[int, str]] = None

        self.gonio_measuring_active = False
        self._gonio_cell: Tuple[int, int] = (0, 0)   # komórka (γ, C) wybrana w chwili startu pomiaru
        self.ies_v_angles = np.arange(0.0, 95.0, 5.0)
        self.ies_h_angles = np.array([0.0])
        self.ies_candela_matrix = np.zeros((1, len(self.ies_v_angles)), dtype=float)
        self._ies_measured_cells: Set[Tuple[int, int]] = set()   # komórki (C, γ) zmierzone lub wpisane ręcznie
        self._ies_grid_choice: Tuple[int, int] = (0, 0)

        self.series_timer = QTimer(self)
        self.series_timer.setInterval(15)
        self.series_timer.timeout.connect(self._on_series_tick)

        self._plot_debounce = QTimer(self)
        self._plot_debounce.setSingleShot(True)
        self._plot_debounce.setInterval(50)
        self._plot_debounce.timeout.connect(self._on_plot_debounce_timeout)

        self.current_lang: str = "en"
        set_app_lang("en")
        self._apply_dark_theme()
        self._build_ui()
        self._sync_project_metadata_to_ies()
        self._rebuild_ies_grid_and_recalculate(synthesize=True)
        self._load_ui_layout_config()
        self.set_language(self.current_lang, save=False)
        self._update_session_summary_ui()

        shortcut_space = QShortcut(QKeySequence(Qt.Key_Space), self)
        shortcut_space.activated.connect(self.trigger_single_measurement)

        self._startup_update_worker: Optional[UpdateCheckWorker] = None
        QTimer.singleShot(2500, self._check_updates_silently)

    @staticmethod
    def _default_project_metadata() -> Dict[str, object]:
        return {
            "project_name": "Nowy Projekt Pomiarowy",
            "fixture_name": "LED Stage & Studio Luminaire",
            "manufacturer": "Custom Lighting",
            "light_source": "High-CRI COB LED 5600K",
            "source_power_w": 200.0,
            "total_power_w": 250.0,
            "author": "SekonicLAB",
            "date": datetime.now().strftime("%Y-%m-%d"),
            "notes": "",
            "logo_path": "",
        }

    def _layout_config_path(self) -> Path:
        return _app_base_dir() / "ui_layout_config.json"

    def _save_ui_layout_config(self):
        try:
            gl_host, gl_port, gl_timeout = self.adapter.gl_wifi.get_config()
            ies_col_w = (
                [int(self.table_ies.columnWidth(c)) for c in range(self.table_ies.columnCount())]
                if hasattr(self, "table_ies") and self.table_ies.columnCount() > 0
                else list(self._saved_ies_col_widths)
            )
            payload = {
                "main_h_splitter": self.main_h_splitter.sizes() if hasattr(self, "main_h_splitter") else [980, 460],
                "left_v_splitter": (
                    self._saved_left_v_sizes
                    if self._is_table_floating
                    else (self.left_v_splitter.sizes() if hasattr(self, "left_v_splitter") else [520, 260])
                ),
                "report_v_splitter": (
                    self.report_widget.report_v_splitter.sizes()
                    if hasattr(self, "report_widget") and hasattr(self.report_widget, "report_v_splitter")
                    else [250, 310]
                ),
                "qa_h_splitter": self.qa_h_splitter.sizes() if hasattr(self, "qa_h_splitter") else [300, 680],
                "ies_h_splitter": self.ies_h_splitter.sizes() if hasattr(self, "ies_h_splitter") else [310, 290, 380],
                "ies_col_widths": ies_col_w,
                "active_inspector_tab": int(self.inspector_stack.currentIndex()) if hasattr(self, "inspector_stack") else 0,
                "export_base_dir": self._export_base_dir or "",
                "language": getattr(self, "current_lang", "en"),
                "gl_wifi_ip": gl_host,
                "gl_wifi_port": int(gl_port),
                "gl_wifi_timeout": float(gl_timeout),
            }
            self._layout_config_path().write_text(json.dumps(payload, indent=2), encoding="utf-8")
        except Exception:
            pass

    def _load_ui_layout_config(self):
        cfg_p = self._layout_config_path()
        try:
            data = _safe_read_json_file(cfg_p, max_bytes=MAX_CONFIG_FILE_BYTES)
            if not isinstance(data, dict):
                return
            mh = data.get("main_h_splitter")
            if isinstance(mh, list) and len(mh) == 2 and all(isinstance(x, (int, float)) and x > 100 for x in mh):
                self.main_h_splitter.setSizes([int(mh[0]), int(mh[1])])
            lv = data.get("left_v_splitter")
            if isinstance(lv, list) and len(lv) == 2 and all(isinstance(x, (int, float)) and x > 80 for x in lv):
                self._saved_left_v_sizes = [int(lv[0]), int(lv[1])]
                self.left_v_splitter.setSizes(self._saved_left_v_sizes)
            rv = data.get("report_v_splitter")
            if (
                isinstance(rv, list)
                and len(rv) == 2
                and all(isinstance(x, (int, float)) and x > 60 for x in rv)
                and hasattr(self, "report_widget")
            ):
                self.report_widget.report_v_splitter.setSizes([int(rv[0]), int(rv[1])])
            qas = data.get("qa_h_splitter")
            if (
                isinstance(qas, list)
                and len(qas) == 2
                and all(isinstance(x, (int, float)) and x > 80 for x in qas)
                and hasattr(self, "qa_h_splitter")
            ):
                self.qa_h_splitter.setSizes([int(qas[0]), int(qas[1])])
            iess = data.get("ies_h_splitter")
            if (
                isinstance(iess, list)
                and len(iess) == 3
                and all(isinstance(x, (int, float)) and x > 80 for x in iess)
                and hasattr(self, "ies_h_splitter")
            ):
                self.ies_h_splitter.setSizes([int(iess[0]), int(iess[1]), int(iess[2])])
            icw = data.get("ies_col_widths")
            if isinstance(icw, list) and all(isinstance(x, (int, float)) and x >= 36 for x in icw):
                self._saved_ies_col_widths = [int(x) for x in icw]
                if hasattr(self, "table_ies"):
                    for c_i, w_px in enumerate(self._saved_ies_col_widths):
                        if c_i < self.table_ies.columnCount():
                            self.table_ies.setColumnWidth(c_i, w_px)
            tab_idx = data.get("active_inspector_tab", 0)
            if isinstance(tab_idx, int) and 0 <= tab_idx < len(self.INSPECTOR_CATEGORIES):
                self.inspector_nav.setCurrentRow(tab_idx)
            exp_base = str(data.get("export_base_dir") or "").strip()
            if exp_base and Path(exp_base).exists() and Path(exp_base).is_dir():
                self._export_base_dir = exp_base
            saved_lang = str(data.get("language") or "en").strip().lower()
            self.current_lang = "pl" if saved_lang.startswith("pl") else "en"

            gl_ip = str(data.get("gl_wifi_ip") or "").strip()
            gl_port = int(data.get("gl_wifi_port") or GL_SPECTIS_DEFAULT_PORT)
            gl_to = float(data.get("gl_wifi_timeout") or 5.0)
            self.adapter.gl_wifi.configure(gl_ip, gl_port, gl_to)
            if hasattr(self, "ed_gl_ip"):
                self.ed_gl_ip.blockSignals(True)
                self.ed_gl_ip.setText(gl_ip)
                self.ed_gl_ip.blockSignals(False)
            if hasattr(self, "spin_gl_port"):
                self.spin_gl_port.blockSignals(True)
                self.spin_gl_port.setValue(max(1, min(65535, gl_port)))
                self.spin_gl_port.blockSignals(False)
            if hasattr(self, "spin_gl_timeout"):
                self.spin_gl_timeout.blockSignals(True)
                self.spin_gl_timeout.setValue(max(1.0, min(60.0, gl_to)))
                self.spin_gl_timeout.blockSignals(False)
        except Exception:
            pass

    def _project_folder_name(self) -> str:
        raw = str(self.project_metadata.get("project_name") or "").strip()
        return _sanitize_folder_name(raw, fallback="Nowy_Projekt")

    def _get_export_base_dir(self) -> Path:
        if self._export_base_dir:
            p_base = Path(self._export_base_dir)
            if p_base.exists() and p_base.is_dir():
                return p_base
        return _default_export_base_dir()

    def _get_project_export_dir(self, base_dir: Optional[Path] = None, *, create: bool = True) -> Path:
        root = Path(base_dir) if base_dir is not None else self._get_export_base_dir()
        folder_name = self._project_folder_name()
        if root.name.lower() == folder_name.lower():
            proj_dir = root
        else:
            proj_dir = root / folder_name
        if create:
            proj_dir.mkdir(parents=True, exist_ok=True)
        return proj_dir

    def _prepare_save_dialog_path(self, default_filename: str) -> Tuple[str, Path, bool]:
        proj_dir = self._get_project_export_dir(create=False)
        existed = proj_dir.exists()
        proj_dir.mkdir(parents=True, exist_ok=True)
        return str(proj_dir / default_filename), proj_dir, existed

    def _resolve_project_file_path(self, chosen_path: str) -> Path:
        p_chosen = Path(chosen_path)
        proj_dir = self._get_project_export_dir(p_chosen.parent, create=True)
        return proj_dir / p_chosen.name

    def _ask_save_path(
        self, parent: QWidget, title: str, default_filename: str, file_filter: str, suffix: str
    ) -> Optional[str]:
        """
        Pokazuje okno zapisu i zwraca ostateczną ścieżkę (w folderze projektu, z rozszerzeniem) albo None.
        System pyta o zastąpienie tylko dla ścieżki wybranej w oknie, więc gdy ostateczna jest inna,
        pytanie zadaje program.
        """
        initial_path, init_proj_dir, init_existed = self._prepare_save_dialog_path(default_filename)
        chosen, _ = QFileDialog.getSaveFileName(parent, title, initial_path, file_filter)
        if not chosen:
            self._cleanup_unused_project_dir(init_proj_dir, init_existed)
            return None
        path = chosen if chosen.lower().endswith(suffix) else f"{chosen}{suffix}"
        try:
            final_path = self._resolve_project_file_path(path)
        except OSError as exc:
            self._show_save_error(parent, title, path, exc)
            return None
        if final_path.parent != init_proj_dir:
            self._cleanup_unused_project_dir(init_proj_dir, init_existed)
        if final_path != Path(chosen) and final_path.exists():
            answer = QMessageBox.question(
                parent,
                title,
                t_bi(f"The file already exists:\n{final_path}\n\nReplace it?", f"Plik już istnieje:\n{final_path}\n\nZastąpić go?"),
                QMessageBox.Yes | QMessageBox.No,
                QMessageBox.No,
            )
            if answer != QMessageBox.Yes:
                return None
        self._remember_export_base_from_project_dir(final_path.parent)
        return str(final_path)

    def _show_save_error(self, parent: QWidget, title: str, path: str, exc: Exception):
        self.status_bar.showMessage(t_bi(f"File not saved: {path}", f"Nie zapisano pliku: {path}"))
        QMessageBox.critical(
            parent,
            title,
            t_bi(
                f"Could not save the file:\n{path}\n\n{exc}\n\n"
                "Check that it is not open in another program and that the disk has free space. "
                "The measurements are still in the program.",
                f"Nie udało się zapisać pliku:\n{path}\n\n{exc}\n\n"
                "Sprawdź, czy plik nie jest otwarty w innym programie i czy na dysku jest miejsce. "
                "Pomiary nadal są w programie.",
            ),
        )

    @staticmethod
    def _cleanup_unused_project_dir(proj_dir: Path, existed_before: bool):
        if existed_before:
            return
        try:
            if proj_dir.exists() and proj_dir.is_dir() and not any(proj_dir.iterdir()):
                proj_dir.rmdir()
        except Exception:
            pass

    def _remember_export_base_from_project_dir(self, proj_dir: Path):
        try:
            parent_dir = proj_dir.parent
            if parent_dir.exists() and parent_dir.is_dir():
                self._export_base_dir = str(parent_dir)
                self._save_ui_layout_config()
                self._update_session_summary_ui()
        except Exception:
            pass

    def _choose_export_base_dir(self):
        chosen = QFileDialog.getExistingDirectory(
            self,
            "Wybierz folder bazowy dla folderów projektów",
            str(self._get_export_base_dir()),
        )
        if not chosen:
            return
        self._export_base_dir = chosen
        self._save_ui_layout_config()
        self._update_session_summary_ui()
        self.status_bar.showMessage(f"Ustawiono folder bazowy eksportu: {chosen}")

    def _confirm_save_before_action(
        self, title: str, message: str, discard_label: str, icon=QMessageBox.Question
    ) -> bool:
        box = QMessageBox(self)
        box.setIcon(icon)
        box.setWindowTitle(title)
        box.setText(message)
        btn_json = box.addButton("Zapisz projekt JSON", QMessageBox.AcceptRole)
        btn_csv = box.addButton("Zapisz CSV", QMessageBox.AcceptRole)
        btn_discard = box.addButton(discard_label, QMessageBox.DestructiveRole)
        btn_cancel = box.addButton("Anuluj", QMessageBox.RejectRole)
        box.setDefaultButton(btn_json)
        box.exec()
        clicked = box.clickedButton()
        if clicked is None or clicked == btn_cancel:
            return False
        if clicked == btn_json:
            return bool(self.export_json())
        if clicked == btn_csv:
            return bool(self.export_csv())
        return clicked == btn_discard

    def confirm_unsaved_before_exit(self) -> bool:
        """Pyta o niezapisane pomiary. False oznacza, że program ma zostać otwarty."""
        if not (self.measurements and self._dirty_data):
            return True
        return self._confirm_save_before_action(
            "Zapis danych przed zamknięciem",
            f"W projekcie znajduje się {len(self.measurements)} niezapisanych pomiarów.\n"
            "Czy chcesz zapisać dane przed zamknięciem programu?",
            "Zamknij bez zapisu",
            icon=QMessageBox.Question,
        )

    def closeEvent(self, event):
        if not self._exit_confirmed and not self.confirm_unsaved_before_exit():
            event.ignore()
            return

        self._save_ui_layout_config()
        if self.series_running:
            self.stop_series()
        if hasattr(self, "report_widget"):
            self.report_widget.stop_timers()
        if self._floating_table_win is not None:
            self._floating_table_win._closing_to_redock = True
            self._floating_table_win.close()
        self.hide()
        self.adapter.gl_wifi.cancel()
        if self._gl_scan_worker is not None and self._gl_scan_worker.isRunning():
            self._gl_scan_worker.request_stop()
        # Jeden wspólny limit: odczyt USB trwający w chwili zamknięcia musi się skończyć przed zamknięciem urządzenia
        deadline = time.monotonic() + 8.0
        for th in [*self._active_workers, *self._background_tasks, self._gl_scan_worker, self._startup_update_worker]:
            if th is not None and th.isRunning():
                th.wait(max(1, int((deadline - time.monotonic()) * 1000)))
        self.adapter.close()
        super().closeEvent(event)

    def _apply_dark_theme(self):
        self.setStyleSheet(
            f"""
            QMainWindow, QWidget {{
                background-color: {GEMINI_BG};
                color: {GEMINI_TEXT};
                font-family: "Segoe UI", Arial, sans-serif;
                font-size: 12px;
            }}
            QFrame#TopToolbarFrame {{
                background-color: {GEMINI_SURFACE};
                border: 1px solid {GEMINI_BORDER};
                border-radius: 8px;
            }}
            QFrame#InspectorPanel {{
                background-color: {GEMINI_SURFACE};
                border: 1px solid {GEMINI_BORDER};
                border-top: 2px solid {GEMINI_BORDER_LIGHT};
                border-radius: 8px;
            }}
            QFrame#HistoryPanelFrame {{
                background-color: {GEMINI_BG};
                border: 1px solid {GEMINI_BORDER};
                border-radius: 8px;
            }}
            QListWidget#InspectorNav {{
                background-color: {GEMINI_BG};
                border: none;
                border-right: 1px solid {GEMINI_BORDER};
                outline: 0;
                padding: 4px 2px;
            }}
            QListWidget#InspectorNav::item {{
                color: {GEMINI_TEXT_MUTED};
                padding: 6px 6px;
                margin: 2px 3px;
                border-radius: 6px;
                font-weight: 600;
                font-size: 11px;
            }}
            QListWidget#InspectorNav::item:hover {{
                background-color: {GEMINI_CONTROL};
                color: #FFFFFF;
            }}
            QListWidget#InspectorNav::item:selected {{
                background-color: {GEMINI_PRIMARY_BG};
                color: #FFFFFF;
                border-left: 3px solid {GEMINI_AMBER};
            }}
            QGroupBox {{
                background-color: {GEMINI_BG};
                border: 1px solid {GEMINI_BORDER};
                border-radius: 8px;
                margin-top: 7px;
                padding-top: 8px;
                font-weight: 600;
                color: {GEMINI_TEXT_MUTED};
            }}
            QGroupBox::title {{
                subcontrol-origin: margin;
                left: 10px;
                padding: 0 5px;
            }}
            QPushButton {{
                background-color: {GEMINI_CONTROL};
                border: 1px solid {GEMINI_BORDER};
                border-radius: 7px;
                padding: 4px 9px;
                font-weight: 600;
                color: {GEMINI_TEXT};
            }}
            QPushButton:hover {{
                background-color: {GEMINI_CONTROL_HOV};
                border-color: {GEMINI_BORDER_LIGHT};
            }}
            QPushButton:checked {{
                background-color: {GEMINI_PRIMARY_BG};
                border-color: {GEMINI_ACCENT_SOFT};
                color: #FFFFFF;
            }}
            QPushButton:disabled {{
                color: {GEMINI_DISABLED};
                background-color: {GEMINI_SURFACE};
                border-color: #2D2F31;
            }}
            QPushButton#PrimaryBtn {{
                background-color: {GEMINI_PRIMARY_BG};
                border: 1px solid {GEMINI_ACCENT_SOFT};
                color: #FFFFFF;
            }}
            QPushButton#PrimaryBtn:hover {{
                background-color: {GEMINI_PRIMARY_HOV};
                border-color: {GEMINI_TEXT_MUTED};
            }}
            QPushButton#StartSeriesBtn {{
                background-color: {GEMINI_GREEN_BTN};
                border: 1px solid #4F7A5D;
                color: {GEMINI_TEXT};
            }}
            QPushButton#StartSeriesBtn:hover {{
                background-color: {GEMINI_GREEN_BTN_HV};
                border-color: {GEMINI_GREEN};
            }}
            QPushButton#StopSeriesBtn {{
                background-color: {GEMINI_RED_BTN};
                border: 1px solid #9A4D49;
                color: {GEMINI_TEXT};
            }}
            QPushButton#StopSeriesBtn:hover {{
                background-color: {GEMINI_RED_BTN_HV};
                border-color: {GEMINI_RED};
            }}
            QComboBox, QDoubleSpinBox, QSpinBox, QLineEdit {{
                background-color: {GEMINI_SURFACE};
                border: 1px solid {GEMINI_BORDER};
                border-radius: 6px;
                padding: 3px 6px;
                color: {GEMINI_TEXT};
                selection-background-color: {GEMINI_PRIMARY_BG};
                selection-color: #FFFFFF;
            }}
            QDoubleSpinBox::up-button, QSpinBox::up-button,
            QDoubleSpinBox::down-button, QSpinBox::down-button {{
                width: 16px;
                background-color: {GEMINI_CONTROL};
                border-left: 1px solid {GEMINI_BORDER};
            }}
            QDoubleSpinBox::up-button:hover, QSpinBox::up-button:hover,
            QDoubleSpinBox::down-button:hover, QSpinBox::down-button:hover {{
                background-color: {GEMINI_CONTROL_HOV};
            }}
            QComboBox:hover, QDoubleSpinBox:hover, QSpinBox:hover, QLineEdit:hover {{
                border-color: {GEMINI_BORDER_LIGHT};
            }}
            QComboBox QAbstractItemView {{
                background-color: {GEMINI_SURFACE};
                border: 1px solid {GEMINI_BORDER_LIGHT};
                color: {GEMINI_TEXT};
                selection-background-color: {GEMINI_CONTROL_HOV};
                selection-color: #FFFFFF;
                outline: 0;
            }}
            QCheckBox {{
                color: {GEMINI_TEXT_MUTED};
                spacing: 5px;
            }}
            QCheckBox::indicator {{
                width: 14px;
                height: 14px;
                border-radius: 3px;
                border: 1px solid {GEMINI_BORDER_LIGHT};
                background-color: {GEMINI_SURFACE};
            }}
            QCheckBox::indicator:checked {{
                background-color: {GEMINI_BORDER_LIGHT};
                border-color: {GEMINI_TEXT_MUTED};
            }}
            QTabWidget::pane {{
                border: 1px solid {GEMINI_BORDER};
                border-radius: 8px;
                background-color: {GEMINI_BG};
            }}
            QTabBar::tab {{
                background-color: {GEMINI_SURFACE};
                border: 1px solid {GEMINI_BORDER};
                padding: 6px 12px;
                margin-right: 3px;
                border-top-left-radius: 7px;
                border-top-right-radius: 7px;
                color: {GEMINI_TEXT_DIM};
                font-weight: 600;
            }}
            QTabBar::tab:hover {{
                background-color: {GEMINI_CONTROL};
                color: {GEMINI_TEXT_MUTED};
            }}
            QTabBar::tab:selected {{
                background-color: {GEMINI_CONTROL_HOV};
                color: #FFFFFF;
                border-color: {GEMINI_BORDER_LIGHT};
                border-bottom: 2px solid {GEMINI_TEXT_MUTED};
            }}
            QTableWidget, QTreeWidget, QListWidget {{
                background-color: {GEMINI_SURFACE};
                alternate-background-color: {GEMINI_SURFACE_ALT};
                gridline-color: {GEMINI_BORDER};
                border: 1px solid {GEMINI_BORDER};
                border-radius: 6px;
                color: {GEMINI_TEXT};
                selection-background-color: {GEMINI_CONTROL_HOV};
                selection-color: #FFFFFF;
            }}
            QTableWidget::item:selected, QTreeWidget::item:selected {{
                background-color: {GEMINI_CONTROL_HOV};
                color: #FFFFFF;
            }}
            QHeaderView::section {{
                background-color: {GEMINI_CONTROL};
                color: {GEMINI_TEXT_MUTED};
                padding: 4px;
                border: 1px solid {GEMINI_BORDER};
                font-weight: 600;
            }}
            QTableCornerButton::section {{
                background-color: {GEMINI_CONTROL};
                border: 1px solid {GEMINI_BORDER};
            }}
            QProgressBar {{
                border: 1px solid {GEMINI_BORDER};
                border-radius: 6px;
                text-align: center;
                background-color: {GEMINI_BG};
                color: {GEMINI_TEXT};
                font-size: 11px;
            }}
            QProgressBar::chunk {{
                background-color: {GEMINI_BORDER_LIGHT};
                border-radius: 5px;
            }}
            QStatusBar {{
                background-color: {GEMINI_SURFACE};
                color: {GEMINI_TEXT_MUTED};
                border-top: 1px solid {GEMINI_BORDER};
            }}
            QSplitter::handle {{
                background-color: {GEMINI_BORDER};
            }}
            QSplitter::handle:hover {{
                background-color: {GEMINI_BORDER_LIGHT};
            }}
            QScrollArea {{
                background-color: transparent;
            }}
            QScrollBar:vertical, QScrollBar:horizontal {{
                background-color: {GEMINI_BG};
                border: none;
                width: 9px;
                height: 9px;
            }}
            QScrollBar::handle:vertical, QScrollBar::handle:horizontal {{
                background-color: {GEMINI_PRIMARY_BG};
                border-radius: 4px;
                min-height: 24px;
                min-width: 24px;
            }}
            QScrollBar::handle:vertical:hover, QScrollBar::handle:horizontal:hover {{
                background-color: {GEMINI_BORDER_LIGHT};
            }}
            QScrollBar::add-line, QScrollBar::sub-line {{
                width: 0px;
                height: 0px;
            }}
            QToolTip {{
                background-color: {GEMINI_CONTROL};
                color: {GEMINI_TEXT};
                border: 1px solid {GEMINI_BORDER_LIGHT};
                padding: 4px;
            }}
            QMessageBox {{
                background-color: {GEMINI_SURFACE};
                color: {GEMINI_TEXT};
            }}
            QMenu {{
                background-color: {GEMINI_SURFACE};
                color: {GEMINI_TEXT};
                border: 1px solid {GEMINI_BORDER_LIGHT};
                padding: 4px;
            }}
            QMenu::item {{
                padding: 5px 18px;
                border-radius: 4px;
            }}
            QMenu::item:selected {{
                background-color: {GEMINI_CONTROL_HOV};
                color: #FFFFFF;
            }}
            QMenu::separator {{
                height: 1px;
                background-color: {GEMINI_BORDER};
                margin: 4px 6px;
            }}
            """
        )

    def _build_ui(self):
        central = QWidget()
        self.setCentralWidget(central)
        main_layout = QVBoxLayout(central)
        main_layout.setContentsMargins(6, 5, 6, 4)
        main_layout.setSpacing(5)

        # ======================================================================
        # 1. KOMPAKTOWY GÓRNY PASEK NARZĘDZIOWY (AKWIZYCJA I SERIA)
        # ======================================================================
        top_frame = QFrame()
        top_frame.setObjectName("TopToolbarFrame")
        top_lay = QHBoxLayout(top_frame)
        top_lay.setContentsMargins(7, 4, 7, 4)
        top_lay.setSpacing(5)

        self.ed_meas_name = QLineEdit()
        self.ed_meas_name.setPlaceholderText("Measurement name…")
        self.ed_meas_name.setMinimumWidth(130)
        self.ed_meas_name.setMaximumWidth(200)
        self.ed_meas_name.setToolTip(
            "Base measurement name (e.g. 'Lee 204 CTO'). Subsequent measurements are\n"
            "numbered automatically ('Lee 204 CTO #1', '#2', …)."
        )

        self.btn_measure_single = QPushButton("▶ Measure [Space]")
        self.btn_measure_single.setObjectName("PrimaryBtn")
        self.btn_measure_single.clicked.connect(self.trigger_single_measurement)

        self.btn_dark_cal = QPushButton("Dark / Zero")
        self.btn_dark_cal.setToolTip("Save current signal as dark background")
        self.btn_dark_cal.clicked.connect(self.capture_dark_calibration)

        self.btn_set_baseline = QPushButton("Set Baseline")
        self.btn_set_baseline.setToolTip("Set current measurement as reference (Baseline A)")
        self.btn_set_baseline.clicked.connect(self.set_current_as_baseline)

        sep_top = QFrame()
        sep_top.setFrameShape(QFrame.VLine)
        sep_top.setStyleSheet(f"color: {GEMINI_BORDER};")

        self.lbl_dt = QLabel("Interval Δt:")
        self.lbl_dt.setStyleSheet(f"color: {GEMINI_TEXT_MUTED}; background: transparent; font-weight: 600;")
        self.spin_interval = QDoubleSpinBox()
        self.spin_interval.setRange(0.01, 86400.0)
        self.spin_interval.setDecimals(2)
        self.spin_interval.setSingleStep(0.05)
        self.spin_interval.setValue(0.05)
        self.spin_interval.setSuffix(" s")
        self.spin_interval.setFixedWidth(105)

        self.lbl_n = QLabel("Measurements N:")
        self.lbl_n.setStyleSheet(f"color: {GEMINI_TEXT_MUTED}; background: transparent; font-weight: 600;")
        self.spin_count = QSpinBox()
        self.spin_count.setRange(0, 100000)
        self.spin_count.setValue(1)
        self.spin_count.setToolTip("Number of samples in series (0 = infinite)")
        self.spin_count.setFixedWidth(82)

        self.chk_continuous_mode = QCheckBox("Continuous")
        self.chk_continuous_mode.setStyleSheet("background: transparent;")
        self.chk_continuous_mode.setToolTip("Continuous measurement mode (N=∞ until you click Stop)")
        self.chk_continuous_mode.toggled.connect(self._on_continuous_mode_toggled)

        self.chk_series_save = QCheckBox("Save")
        self.chk_series_save.setStyleSheet("background: transparent;")
        self.chk_series_save.setChecked(True)
        self.chk_series_save.setToolTip("Append series samples to table (unchecked = live preview without saving)")

        self.btn_start_series = QPushButton("● Start")
        self.btn_start_series.setObjectName("StartSeriesBtn")
        self.btn_start_series.clicked.connect(self.start_series)

        self.btn_stop_series = QPushButton("■ Stop")
        self.btn_stop_series.setObjectName("StopSeriesBtn")
        self.btn_stop_series.setEnabled(False)
        self.btn_stop_series.clicked.connect(self.stop_series)

        self.progress_series = QProgressBar()
        self.progress_series.setFixedWidth(94)
        self.progress_series.setFixedHeight(22)
        self.progress_series.setValue(0)
        self.progress_series.setFormat("Ready")

        for w in (
            self.ed_meas_name, self.btn_measure_single, self.btn_dark_cal, self.btn_set_baseline,
            sep_top, self.lbl_dt, self.spin_interval, self.lbl_n, self.spin_count,
            self.chk_continuous_mode, self.chk_series_save,
            self.btn_start_series, self.btn_stop_series, self.progress_series,
        ):
            top_lay.addWidget(w)
        top_lay.addStretch()
        main_layout.addWidget(top_frame)

        # ======================================================================
        # 2. GŁÓWNY PODZIAŁ POZIOMY: LEWA CZĘŚĆ ROBOCZA (~68%) | PRAWY INSPEKTOR (~32%)
        # ======================================================================
        self.main_h_splitter = QSplitter(Qt.Horizontal)
        self.main_h_splitter.setChildrenCollapsible(False)

        # --- LEWA STRONA: PIONOWY SPLITTER (GÓRA: WYKRESY | DÓŁ: ZŁĄCZONA TABELA) ---
        self.left_v_splitter = QSplitter(Qt.Vertical)
        self.left_v_splitter.setChildrenCollapsible(False)

        self.tabs = self._build_charts_tabs()
        self.history_panel = self._build_unified_table_panel()

        self.left_v_splitter.addWidget(self.tabs)
        self.left_v_splitter.addWidget(self.history_panel)
        self.left_v_splitter.setStretchFactor(0, 3)
        self.left_v_splitter.setStretchFactor(1, 2)
        self.left_v_splitter.setSizes([520, 260])

        # --- PRAWA STRONA: PANEL INSPEKTORA W STYLU CAPTURE ---
        self.inspector_frame = self._build_capture_inspector_panel()

        self.main_h_splitter.addWidget(self.left_v_splitter)
        self.main_h_splitter.addWidget(self.inspector_frame)
        self.main_h_splitter.setStretchFactor(0, 68)
        self.main_h_splitter.setStretchFactor(1, 32)
        self.main_h_splitter.setSizes([990, 470])
        main_layout.addWidget(self.main_h_splitter, 1)

        # Skróty klawiszowe w złączonej tabeli
        sc_del = QShortcut(QKeySequence(Qt.Key_Delete), self.table)
        sc_del.setContext(Qt.WidgetWithChildrenShortcut)
        sc_del.activated.connect(self.delete_selected_measurement)

        sc_ren = QShortcut(QKeySequence(Qt.Key_F2), self.table)
        sc_ren.setContext(Qt.WidgetWithChildrenShortcut)
        sc_ren.activated.connect(self.rename_selected_measurement)

        self.status_bar = QStatusBar()
        self.setStatusBar(self.status_bar)
        self.status_bar.showMessage(
            "Gotowy. Kliknij Test USB, aby zweryfikować Sekonic C-800, lub naciśnij Spację aby wykonać pomiar."
        )
        self._refresh_kpi_grid_layout()
        self._draw_empty_charts()

    def _build_charts_tabs(self) -> QTabWidget:
        tabs = QTabWidget()
        tabs.setMinimumHeight(140)
        tabs.currentChanged.connect(self._on_tab_changed)

        # Zakładka 1: SPD
        tab_spd = QWidget()
        tab_spd_lay = QVBoxLayout(tab_spd)
        tab_spd_lay.setContentsMargins(6, 6, 6, 6)
        spd_ctrl = QHBoxLayout()
        spd_ctrl.setSpacing(8)

        self.chk_spd_overlay = QCheckBox("Wszystkie widoczne")
        self.chk_spd_overlay.setChecked(True)
        self.chk_spd_overlay.setToolTip("Nakłada na wykresie SPD wszystkie pomiary zaznaczone w kolumnie ✓ tabeli")
        self.chk_spd_overlay.toggled.connect(lambda _=None: self._refresh_current_plots(tabs={0}, force=True))

        self.cmb_spd_scale = QComboBox()
        self.cmb_spd_scale.addItems(["Skala: Względna (do max pomiaru)", "Skala: Bezwzględna (mW/m²/nm)"])
        self.cmb_spd_scale.currentIndexChanged.connect(lambda _=None: self._refresh_current_plots(tabs={0}, force=True))

        self.chk_show_ref_spd = QCheckBox("Blackbody / Daylight")
        self.chk_show_ref_spd.setChecked(True)
        self.chk_show_ref_spd.toggled.connect(lambda _=None: self._refresh_current_plots(tabs={0}, force=True))

        self.chk_show_baseline_spd = QCheckBox("Wzorzec i ΔSPD")
        self.chk_show_baseline_spd.setChecked(True)
        self.chk_show_baseline_spd.toggled.connect(lambda _=None: self._refresh_current_plots(tabs={0}, force=True))

        self.lbl_band_summary = QLabel("Pasma: B:—% G:—% R:—% FR:—%")
        self.lbl_band_summary.setStyleSheet("color: #8E918F; font-weight: 600; font-size: 11px;")

        spd_ctrl.addWidget(self.chk_spd_overlay)
        spd_ctrl.addWidget(self.cmb_spd_scale)
        spd_ctrl.addWidget(self.chk_show_ref_spd)
        spd_ctrl.addWidget(self.chk_show_baseline_spd)
        spd_ctrl.addStretch()
        spd_ctrl.addWidget(self.lbl_band_summary)
        tab_spd_lay.addLayout(spd_ctrl)

        self.fig_spd = Figure(figsize=(10, 4), dpi=100, facecolor="#131314")
        self.fig_spd.margins_px = (66, 14, 32, 48, 0, 46)
        self.canvas_spd = FigureCanvas(self.fig_spd)
        tab_spd_lay.addWidget(self.canvas_spd)
        tabs.addTab(tab_spd, "1. Spektrogram SPD")

        # Zakładka 2: CIE 1931
        tab_cie = QWidget()
        tab_cie_lay = QVBoxLayout(tab_cie)
        tab_cie_lay.setContentsMargins(6, 6, 6, 6)
        cie_ctrl = QHBoxLayout()
        self.chk_cie_overlay = QCheckBox("Wszystkie widoczne pomiary na diagramie CIE")
        self.chk_cie_overlay.setChecked(True)
        self.chk_cie_overlay.toggled.connect(lambda _=None: self._refresh_current_plots(tabs={1}, force=True))

        self.chk_cie_labels = QCheckBox("Etykiety nazw na zbliżeniu")
        self.chk_cie_labels.setChecked(True)
        self.chk_cie_labels.toggled.connect(lambda _=None: self._refresh_current_plots(tabs={1}, force=True))

        cie_ctrl.addWidget(self.chk_cie_overlay)
        cie_ctrl.addWidget(self.chk_cie_labels)
        cie_ctrl.addStretch()
        tab_cie_lay.addLayout(cie_ctrl)

        self.fig_cie = Figure(figsize=(10, 4.2), dpi=100, facecolor="#131314")
        self.fig_cie.margins_px = (62, 14, 32, 48, 78, 0)
        self.canvas_cie = FigureCanvas(self.fig_cie)
        tab_cie_lay.addWidget(self.canvas_cie)
        tabs.addTab(tab_cie, "2. CIE 1931 && SDCM")

        # Zakładka 3: TM-30
        tab_tm30 = QWidget()
        tab_tm30_lay = QVBoxLayout(tab_tm30)
        tab_tm30_lay.setContentsMargins(6, 6, 6, 6)
        tm30_ctrl = QHBoxLayout()
        self.chk_tm30_overlay = QCheckBox("Porównaj wszystkie widoczne pomiary na wykresie TM-30")
        self.chk_tm30_overlay.setChecked(True)
        self.chk_tm30_overlay.toggled.connect(lambda _=None: self._refresh_current_plots(tabs={2}, force=True))
        tm30_ctrl.addWidget(self.chk_tm30_overlay)
        tm30_ctrl.addStretch()
        tab_tm30_lay.addLayout(tm30_ctrl)

        self.fig_tm30 = Figure(figsize=(10, 4.2), dpi=100, facecolor="#131314")
        self.fig_tm30.margins_px = (20, 14, 32, 48, 78, 0)
        self.canvas_tm30 = FigureCanvas(self.fig_tm30)
        tab_tm30_lay.addWidget(self.canvas_tm30)
        tabs.addTab(tab_tm30, "3. TM-30")

        # Zakładka 4: CRI
        tab_cri = QWidget()
        tab_cri_lay = QVBoxLayout(tab_cri)
        tab_cri_lay.setContentsMargins(6, 6, 6, 6)
        cri_ctrl = QHBoxLayout()
        self.chk_cri_overlay = QCheckBox("Porównaj wszystkie widoczne pomiary na wykresie CRI")
        self.chk_cri_overlay.setChecked(True)
        self.chk_cri_overlay.toggled.connect(lambda _=None: self._refresh_current_plots(tabs={3}, force=True))
        cri_ctrl.addWidget(self.chk_cri_overlay)
        cri_ctrl.addStretch()
        tab_cri_lay.addLayout(cri_ctrl)

        self.fig_cri = Figure(figsize=(10, 4), dpi=100, facecolor="#131314")
        self.fig_cri.margins_px = (62, 14, 32, 60, 0, 0)
        self.canvas_cri = FigureCanvas(self.fig_cri)
        tab_cri_lay.addWidget(self.canvas_cri)
        tabs.addTab(tab_cri, "4. CRI (R1–R15)")

        # Zakładka 5: QA PASS/FAIL & Burn-in
        tabs.addTab(self._build_qa_and_burnin_tab(), "5. QA & Stabilność")

        # Zakładka 6: Kreator .IES
        tabs.addTab(self._build_ies_creator_tab(), "6. Kreator .IES")

        for _cv in (self.canvas_spd, self.canvas_cie, self.canvas_tm30, self.canvas_cri, self.canvas_trend, self.canvas_ies):
            _cv.setMinimumHeight(80)
            # Wykres zabiera całe wolne miejsce. Bez tego puste pasy zostawały nad nim i pod nim.
            _cv.setSizePolicy(QSizePolicy.Expanding, QSizePolicy.Expanding)
            _cv.mpl_connect("resize_event", lambda event: _fit_figure_margins(event.canvas.figure))
        return tabs

    def _build_unified_table_panel(self) -> QFrame:
        """Buduje ZŁĄCZONĄ tabelę (Measurement Manager + Tabela wyników pomiarów) z jednym wspólnym paskiem sterowania."""
        panel = QFrame()
        panel.setObjectName("HistoryPanelFrame")
        panel.setMinimumHeight(135)
        tbl_lay = QVBoxLayout(panel)
        tbl_lay.setContentsMargins(6, 5, 6, 5)
        tbl_lay.setSpacing(4)

        self._custom_col_presets: Dict[str, dict] = {}
        self._load_column_presets_config()

        # Wiersz 1 paska: widoczność Measurement Managera + akcje wiersza + Odepnij (Floating)
        row1 = QHBoxLayout()
        row1.setSpacing(4)

        self.btn_mgr_all = QPushButton("Wszystkie")
        self.btn_mgr_all.setToolTip("Włącz widoczność wszystkich pomiarów na wykresach")
        self.btn_mgr_all.clicked.connect(lambda: self.set_all_measurements_visible(True))

        self.btn_mgr_none = QPushButton("Żaden")
        self.btn_mgr_none.setToolTip("Ukryj wszystkie pomiary na wykresach")
        self.btn_mgr_none.clicked.connect(lambda: self.set_all_measurements_visible(False))

        self.btn_mgr_solo = QPushButton("Tylko ten")
        self.btn_mgr_solo.setToolTip("Pokaż na wykresach wyłącznie zaznaczony pomiar")
        self.btn_mgr_solo.clicked.connect(self.solo_selected_measurement)

        self.lbl_mgr_count = QLabel("(0/0 widocznych)")
        self.lbl_mgr_count.setStyleSheet(f"color: {GEMINI_TEXT_MUTED}; font-weight: 600; font-size: 11px; padding: 0 4px;")

        sep_m = QFrame()
        sep_m.setFrameShape(QFrame.VLine)
        sep_m.setStyleSheet(f"color: {GEMINI_BORDER};")

        self.btn_mgr_rename = QPushButton("Nazwa [F2]")
        self.btn_mgr_rename.setToolTip("Zmień nazwę zaznaczonego pomiaru (dwuklik lub F2)")
        self.btn_mgr_rename.clicked.connect(self.rename_selected_measurement)

        self.btn_mgr_base = QPushButton("Wzorzec")
        self.btn_mgr_base.setToolTip("Ustaw zaznaczony pomiar jako wzorzec odniesienia (Baseline A)")
        self.btn_mgr_base.clicked.connect(self.set_current_as_baseline)

        self.btn_mgr_delete = QPushButton("Usuń [Del]")
        self.btn_mgr_delete.setObjectName("StopSeriesBtn")
        self.btn_mgr_delete.setToolTip("Usuń zaznaczony pomiar z tabeli i wykresów")
        self.btn_mgr_delete.clicked.connect(self.delete_selected_measurement)

        self.btn_float_table = QPushButton("🗗 Odepnij (Floating)")
        self.btn_float_table.setToolTip("Odepnij tabelę wyników jako osobne pływające okno lub zadokuj ją ponownie pod wykresami")
        self.btn_float_table.clicked.connect(self._toggle_history_floating)

        for w in (
            self.btn_mgr_all, self.btn_mgr_none, self.btn_mgr_solo, self.lbl_mgr_count,
            sep_m, self.btn_mgr_rename, self.btn_mgr_base, self.btn_mgr_delete,
        ):
            row1.addWidget(w)
        row1.addStretch()
        row1.addWidget(self.btn_float_table)
        tbl_lay.addLayout(row1)

        # Wiersz 2 paska: kolumny tabeli + presety kolumn
        row2 = QHBoxLayout()
        row2.setSpacing(4)
        self.btn_tbl_cols = QPushButton("Widoczne wartości ▾")
        self.btn_tbl_cols.setCheckable(True)
        self.btn_tbl_cols.setToolTip("Pokaż/ukryj panel wyboru kolumn, kolejności i szerokości")

        self.btn_preset_all = QPushButton("Wszystkie")
        self.btn_preset_all.setToolTip("Stały preset — pokazuje wszystkie kolumny pomiarów")
        self.btn_preset_all.clicked.connect(lambda: self._apply_history_columns_preset(set(self.tbl_col_checkboxes.keys())))

        self.preset_buttons_lay = QHBoxLayout()
        self.preset_buttons_lay.setSpacing(3)

        self.btn_add_preset = QPushButton("+ Dodaj preset")
        self.btn_add_preset.setToolTip("Zapisz bieżący układ i widoczność kolumn jako nowy preset")
        self.btn_add_preset.clicked.connect(self._save_current_as_custom_preset)

        self.lbl_tbl_cols_count = QLabel("Kolumny: 19/19")
        self.lbl_tbl_cols_count.setStyleSheet("color: #8E918F; font-size: 11px;")

        row2.addWidget(self.btn_tbl_cols)
        row2.addWidget(self.btn_preset_all)
        row2.addLayout(self.preset_buttons_lay)
        row2.addWidget(self.btn_add_preset)
        row2.addStretch()
        row2.addWidget(self.lbl_tbl_cols_count)
        tbl_lay.addLayout(row2)

        # Rozwijany panel wyboru kolumn i szerokości
        self.tbl_cols_frame = QFrame()
        self.tbl_cols_frame.setStyleSheet(
            "QFrame { background-color: #1E1F20; border: 1px solid #3C4043; border-radius: 6px; padding: 3px; }"
            "QCheckBox { background: transparent; border: none; }"
        )
        cols_panel_lay = QVBoxLayout(self.tbl_cols_frame)
        cols_panel_lay.setContentsMargins(8, 5, 8, 5)
        cols_panel_lay.setSpacing(5)

        cols_grid = QGridLayout()
        cols_grid.setHorizontalSpacing(10)
        cols_grid.setVerticalSpacing(3)
        cols_panel_lay.addLayout(cols_grid)

        width_bar = QHBoxLayout()
        width_bar.setSpacing(6)
        self.lbl_width_col = QLabel("Width:")
        width_bar.addWidget(self.lbl_width_col)
        self.cmb_width_col = QComboBox()
        self.cmb_width_col.setMinimumWidth(135)
        self.cmb_width_col.currentIndexChanged.connect(self._sync_width_spin_from_column)

        self.spin_col_width = QSpinBox()
        self.spin_col_width.setRange(28, 500)
        self.spin_col_width.setSuffix(" px")
        self.spin_col_width.setFixedWidth(80)
        self.spin_col_width.valueChanged.connect(self._on_spin_col_width_changed)

        self.btn_reset_order = QPushButton("Reset Order")
        self.btn_reset_order.clicked.connect(self._reset_history_column_order)

        self.btn_auto_widths = QPushButton("Auto-Fit Widths")
        self.btn_auto_widths.clicked.connect(self._auto_fit_history_column_widths)

        width_bar.addWidget(self.cmb_width_col)
        width_bar.addWidget(self.spin_col_width)
        width_bar.addStretch()
        width_bar.addWidget(self.btn_reset_order)
        width_bar.addWidget(self.btn_auto_widths)
        cols_panel_lay.addLayout(width_bar)

        self.tbl_cols_frame.setVisible(False)
        self.btn_tbl_cols.toggled.connect(self.tbl_cols_frame.setVisible)
        tbl_lay.addWidget(self.tbl_cols_frame)

        # Jedna wspólna tabela (23 kolumny: ✓, ★, Nr, Nazwa + 19 metryk)
        headers = [
            "✓",
            "★",
            "Nr",
            "Nazwa pomiaru",
            "Kolor HEX",
            "Czas",
            "Δt [s]",
            "QA",
            "CCT [K]",
            "CIE (x, y)",
            "CCI",
            "Δuv",
            "Lux [lx]",
            "Ee [mW/m²]",
            "Y (vs Wzorzec)",
            "PPFD",
            "Mel EDI",
            "CRI Ra",
            "R9",
            "TLCI szac.",
            "SSIt / SSId",
            "TM-30 Rf/Rg",
            "λp / λd [nm]",
        ]
        self._history_headers = headers
        self.table = QTableWidget(0, len(headers))
        self.table.setAlternatingRowColors(True)
        self.table.setSelectionBehavior(QAbstractItemView.SelectRows)
        self.table.setSelectionMode(QAbstractItemView.SingleSelection)
        self.table.setEditTriggers(QAbstractItemView.DoubleClicked | QAbstractItemView.EditKeyPressed)
        self.table.setHorizontalHeaderLabels(headers)
        self.table.verticalHeader().setVisible(False)
        self.table.verticalHeader().setDefaultSectionSize(25)

        default_widths = {
            0: 30, 1: 38, 2: 42, 3: 155, 4: 94, 5: 78, 6: 60, 7: 54,
            8: 72, 9: 108, 10: 64, 11: 78, 12: 80, 13: 84, 14: 92,
            15: 72, 16: 76, 17: 68, 18: 58, 19: 64, 20: 94, 21: 98, 22: 100,
        }
        self._default_col_widths = default_widths

        hdr = self.table.horizontalHeader()
        hdr.setSectionsMovable(True)
        for c in range(len(headers)):
            hdr.setSectionResizeMode(c, QHeaderView.Fixed if c in (0, 1) else QHeaderView.Interactive)
            self.table.setColumnWidth(c, default_widths.get(c, 82))
        hdr.setStretchLastSection(False)
        hdr.sectionResized.connect(self._on_history_section_resized)
        hdr.setContextMenuPolicy(Qt.CustomContextMenu)
        hdr.customContextMenuRequested.connect(self._show_history_header_menu)

        self.tbl_col_checkboxes: Dict[int, QCheckBox] = {}
        for pos, col in enumerate(range(self.FIRST_TOGGLE_COL, len(headers))):
            chk = QCheckBox(headers[col])
            chk.setChecked(True)
            chk.toggled.connect(lambda checked, c=col: self._set_history_column_visible(c, checked))
            self.tbl_col_checkboxes[col] = chk
            cols_grid.addWidget(chk, pos // 7, pos % 7)

        for col, title in enumerate(headers):
            self.cmb_width_col.addItem(f"{title} (kol. {col + 1})", col)
        self._sync_width_spin_from_column()
        self._rebuild_preset_buttons()

        self.table.setContextMenuPolicy(Qt.CustomContextMenu)
        self.table.customContextMenuRequested.connect(self._show_history_context_menu)
        self.table.itemSelectionChanged.connect(self._on_table_row_selected)
        self.table.itemChanged.connect(self._on_history_item_changed)

        tbl_lay.addWidget(self.table, 1)
        self._update_history_columns_label()
        return panel

    def _build_capture_inspector_panel(self) -> QFrame:
        """Buduje prawy panel inspektora w stylu Capture (nagłówek + pionowy pasek kategorii + QStackedWidget)."""
        frame = QFrame()
        frame.setObjectName("InspectorPanel")
        frame.setMinimumWidth(390)   # po ustawieniu języka i czcionki: _fit_inspector_width()
        outer = QVBoxLayout(frame)
        outer.setContentsMargins(0, 0, 0, 0)
        outer.setSpacing(0)

        # Nagłówek aktywnej kategorii (jak belka tytułowa okna "Projekt" w Capture)
        hdr_bar = QFrame()
        hdr_bar.setStyleSheet(
            f"background-color: {GEMINI_CONTROL}; border-bottom: 1px solid {GEMINI_BORDER};"
            "border-top-left-radius: 6px; border-top-right-radius: 6px;"
        )
        hdr_lay = QHBoxLayout(hdr_bar)
        hdr_lay.setContentsMargins(10, 6, 10, 6)
        self.lbl_inspector_title = QLabel(self.INSPECTOR_CATEGORIES[0][2])
        self.lbl_inspector_title.setStyleSheet("font-weight: 700; font-size: 13px; color: #FFFFFF; background: transparent; border: none;")
        hdr_lay.addWidget(self.lbl_inspector_title)
        hdr_lay.addStretch()
        outer.addWidget(hdr_bar)

        # Wnętrze: pionowa lista kategorii po lewej | QStackedWidget po prawej
        body = QHBoxLayout()
        body.setContentsMargins(0, 0, 0, 0)
        body.setSpacing(0)

        self.inspector_nav = QListWidget()
        self.inspector_nav.setObjectName("InspectorNav")
        self.inspector_nav.setFixedWidth(148)
        self.inspector_nav.setIconSize(QSize(18, 18))
        self.inspector_nav.setSpacing(2)
        self.inspector_nav.setWordWrap(True)
        self.inspector_nav.setTextElideMode(Qt.ElideNone)
        self.inspector_nav.setHorizontalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        for icon_kind, short_lbl, full_lbl in self.INSPECTOR_CATEGORIES:
            it = QListWidgetItem(_make_inspector_icon(icon_kind, 18, GEMINI_TEXT_MUTED), short_lbl)
            it.setToolTip(full_lbl)
            it.setSizeHint(QSize(136, 48))
            self.inspector_nav.addItem(it)

        self.inspector_stack = QStackedWidget()
        self.inspector_stack.setMinimumWidth(220)
        self.inspector_stack.addWidget(self._build_category_project_metadata())
        self.inspector_stack.addWidget(self._build_category_kpi_cards())
        self.inspector_stack.addWidget(self._build_category_export_import())
        self.report_widget = ReportDesignerWidget(self)
        self.inspector_stack.addWidget(self.report_widget)
        self.inspector_stack.addWidget(self._build_category_setup())

        self.inspector_nav.currentRowChanged.connect(self._on_inspector_category_changed)
        self.inspector_nav.setCurrentRow(0)

        body.addWidget(self.inspector_nav)
        body.addWidget(self.inspector_stack, 1)
        outer.addLayout(body, 1)
        return frame

    def _fit_inspector_width(self):
        """Panel boczny nie może być węższy niż jego najszerszy przycisk, bo treść byłaby ucięta z prawej strony."""
        needed = 0
        for i in range(self.inspector_stack.count()):
            page = self.inspector_stack.widget(i)
            content = page.widget() if isinstance(page, QScrollArea) else page
            content.ensurePolished()
            needed = max(needed, content.minimumSizeHint().width())
        scroll_bar = self.style().pixelMetric(QStyle.PM_ScrollBarExtent)
        self.inspector_frame.setMinimumWidth(min(620, max(390, self.inspector_nav.width() + needed + scroll_bar + 6)))
        for splitter in (self.qa_h_splitter, self.ies_h_splitter):
            column = splitter.widget(0)
            column.widget().ensurePolished()
            column.setMinimumWidth(min(380, max(210, column.widget().minimumSizeHint().width() + scroll_bar + 2)))
        # Bez tego kolumny zakładki 6 nachodziły na siebie w wąskim oknie
        columns = [self.ies_h_splitter.widget(i).minimumWidth() for i in range(self.ies_h_splitter.count())]
        self.tabs.setMinimumWidth(sum(columns) + 2 * self.ies_h_splitter.handleWidth() + 26)
        # Węższe okno nakładałoby na siebie przyciski górnego paska; na mniejszym ekranie okno i tak musi się zmieścić
        self.centralWidget().layout().activate()
        needed = self.centralWidget().minimumSizeHint().width()
        self.setMinimumWidth(max(1180, min(needed, self.screen().availableGeometry().width())))

    def showEvent(self, event):
        super().showEvent(event)
        self._fit_inspector_width()

    def _on_inspector_category_changed(self, row: int):
        cats = self.inspector_categories_localized()
        if 0 <= row < len(cats):
            self.inspector_stack.setCurrentIndex(row)
            self.lbl_inspector_title.setText(cats[row][2])
            if row == 2:
                self._update_session_summary_ui()
            elif row == 4:
                self._refresh_setup_driver_status()

    def _build_category_project_metadata(self) -> QWidget:
        """Kategoria 1: Projekt i Metadane w układzie tabeli właściwości Klucz | Wartość (styl Capture)."""
        page = QWidget()
        lay = QVBoxLayout(page)
        lay.setContentsMargins(8, 8, 8, 8)
        lay.setSpacing(6)

        self.lbl_meta_sub = QLabel("Project and fixture properties")
        self.lbl_meta_sub.setStyleSheet(f"color: {GEMINI_TEXT_MUTED}; font-weight: 700; font-size: 11.5px;")
        lay.addWidget(self.lbl_meta_sub)

        fields = [
            ("project_name", "Nazwa projektu", "text"),
            ("fixture_name", "Nazwa lampy", "text"),
            ("manufacturer", "Producent", "text"),
            ("light_source", "Źródło światła", "text"),
            ("source_power_w", "Moc źródła [W]", "float"),
            ("total_power_w", "Moc całkowita lampy [W]", "float"),
            ("author", "Operator / Autor", "text"),
            ("date", "Data", "text"),
            ("notes", "Uwagi / Optyka", "text"),
            ("logo_path", "Logo projektu", "logo"),
        ]

        self.meta_table = QTableWidget(len(fields), 2)
        self.meta_table.setHorizontalHeaderLabels(["Właściwość", "Wartość"])
        self.meta_table.verticalHeader().setVisible(False)
        self.meta_table.setAlternatingRowColors(True)
        self.meta_table.setSelectionMode(QAbstractItemView.NoSelection)
        self.meta_table.setFocusPolicy(Qt.NoFocus)
        self.meta_table.horizontalHeader().setSectionResizeMode(0, QHeaderView.Interactive)
        self.meta_table.horizontalHeader().setSectionResizeMode(1, QHeaderView.Stretch)
        self.meta_table.setColumnWidth(0, 138)

        self._meta_editors: Dict[str, QWidget] = {}
        for row_idx, (key, label, ftype) in enumerate(fields):
            k_item = QTableWidgetItem(label)
            k_item.setFlags(Qt.ItemIsEnabled)
            k_item.setForeground(QColor(GEMINI_TEXT_MUTED))
            self.meta_table.setItem(row_idx, 0, k_item)

            if ftype == "text":
                self.meta_table.setRowHeight(row_idx, 30)
                ed = QLineEdit(str(self.project_metadata.get(key, "")))
                ed.setFrame(False)
                ed.setStyleSheet("QLineEdit { background: transparent; border: none; padding: 2px 5px; }")
                ed.textChanged.connect(lambda val, k=key: self._on_project_metadata_edited(k, val))
                self.meta_table.setCellWidget(row_idx, 1, ed)
                self._meta_editors[key] = ed
            elif ftype == "float":
                self.meta_table.setRowHeight(row_idx, 30)
                sp = QDoubleSpinBox()
                sp.setRange(0.0, 50000.0)
                sp.setDecimals(1)
                sp.setSuffix(" W")
                sp.setValue(float(self.project_metadata.get(key, 0.0) or 0.0))
                sp.setFrame(False)
                sp.setStyleSheet("QDoubleSpinBox { background: transparent; border: none; padding: 2px 4px; }")
                sp.valueChanged.connect(lambda val, k=key: self._on_project_metadata_edited(k, float(val)))
                self.meta_table.setCellWidget(row_idx, 1, sp)
                self._meta_editors[key] = sp
            elif ftype == "logo":
                self.meta_table.setRowHeight(row_idx, 68)
                logo_cell = QWidget()
                logo_cell.setStyleSheet("background: transparent;")
                lc_lay = QHBoxLayout(logo_cell)
                lc_lay.setContentsMargins(4, 3, 4, 3)
                lc_lay.setSpacing(5)

                self.lbl_logo_thumb = QLabel("Brak")
                self.lbl_logo_thumb.setFixedSize(56, 56)
                self.lbl_logo_thumb.setAlignment(Qt.AlignCenter)
                self.lbl_logo_thumb.setStyleSheet(
                    f"background-color: {GEMINI_BG}; border: 1px dashed {GEMINI_BORDER_LIGHT}; "
                    f"border-radius: 4px; color: {GEMINI_TEXT_DIM}; font-size: 10px;"
                )

                btn_col = QVBoxLayout()
                btn_col.setSpacing(3)
                self.btn_choose_logo = QPushButton("Wybierz…")
                self.btn_choose_logo.setStyleSheet("padding: 2px 6px; font-size: 11px;")
                self.btn_choose_logo.clicked.connect(self._choose_project_logo)

                self.btn_clear_logo = QPushButton("Usuń")
                self.btn_clear_logo.setStyleSheet("padding: 2px 6px; font-size: 11px;")
                self.btn_clear_logo.clicked.connect(self._clear_project_logo)

                btn_col.addWidget(self.btn_choose_logo)
                btn_col.addWidget(self.btn_clear_logo)
                btn_col.addStretch()

                lc_lay.addWidget(self.lbl_logo_thumb)
                lc_lay.addLayout(btn_col)
                lc_lay.addStretch()
                self.meta_table.setCellWidget(row_idx, 1, logo_cell)

        lay.addWidget(self.meta_table, 1)

        self.lbl_meta_info = QLabel(
            "Metadata is automatically saved with the JSON project and pre-filled "
            "in Reports (PDF/HTML) and tab 6. .IES Creator."
        )
        self.lbl_meta_info.setWordWrap(True)
        self.lbl_meta_info.setStyleSheet(f"color: {GEMINI_TEXT_DIM}; font-size: 10.5px;")
        lay.addWidget(self.lbl_meta_info)
        return page

    def _refresh_logo_thumbnail(self):
        if not hasattr(self, "lbl_logo_thumb"):
            return
        lp = str(self.project_metadata.get("logo_path") or "").strip()
        if lp and Path(lp).exists():
            pm = QPixmap(lp)
            if not pm.isNull():
                self.lbl_logo_thumb.setPixmap(pm.scaled(52, 52, Qt.KeepAspectRatio, Qt.SmoothTransformation))
                self.lbl_logo_thumb.setToolTip(lp)
                return
        self.lbl_logo_thumb.setPixmap(QPixmap())
        self.lbl_logo_thumb.setText(t_bi("None", "Brak"))
        self.lbl_logo_thumb.setToolTip(t_bi("No project logo selected", "Brak wybranego logo projektu"))

    def _choose_project_logo(self):
        path, _ = QFileDialog.getOpenFileName(
            self, "Wybierz logo projektu", "", "Obrazy (*.png *.jpg *.jpeg)"
        )
        if not path:
            return
        self._on_project_metadata_edited("logo_path", path)
        self._refresh_logo_thumbnail()

    def _clear_project_logo(self):
        self._on_project_metadata_edited("logo_path", "")
        self._refresh_logo_thumbnail()

    def _on_project_metadata_edited(self, key: str, value):
        if self._syncing_metadata:
            return
        self.project_metadata[key] = value
        self._dirty_data = True
        self._sync_project_metadata_to_ies()
        if hasattr(self, "report_widget"):
            self.report_widget.sync_from_project_metadata(refresh=True)
        self._update_session_summary_ui()

    def _apply_project_metadata_to_ui(self):
        self._syncing_metadata = True
        try:
            for key, widget in getattr(self, "_meta_editors", {}).items():
                val = self.project_metadata.get(key, "")
                if isinstance(widget, QLineEdit):
                    widget.setText(str(val or ""))
                elif isinstance(widget, QDoubleSpinBox):
                    widget.setValue(float(val or 0.0))
            self._refresh_logo_thumbnail()
        finally:
            self._syncing_metadata = False
        self._sync_project_metadata_to_ies()
        if hasattr(self, "report_widget"):
            self.report_widget.sync_from_project_metadata(refresh=True)

    def _sync_project_metadata_to_ies(self):
        if not hasattr(self, "ed_ies_manufac"):
            return
        man = str(self.project_metadata.get("manufacturer") or "").strip()
        fix = str(self.project_metadata.get("fixture_name") or "").strip()
        src = str(self.project_metadata.get("light_source") or "").strip()
        p_tot = float(self.project_metadata.get("total_power_w") or 0.0)
        p_src = float(self.project_metadata.get("source_power_w") or 0.0)
        eff_w = p_tot if p_tot > 0 else p_src

        if man:
            self.ed_ies_manufac.setText(man)
        if fix:
            self.ed_ies_luminaire.setText(fix)
        if src:
            self.ed_ies_lamp.setText(src)
        if eff_w > 0:
            self.spin_ies_watts.setValue(eff_w)

    def _build_category_kpi_cards(self) -> QWidget:
        """Kategoria 2: Pomiar bieżący — wszystkie 12 kart KPI w 2-kolumnowej przewijanej siatce."""
        page = QWidget()
        lay = QVBoxLayout(page)
        lay.setContentsMargins(6, 6, 6, 6)
        lay.setSpacing(6)

        ctrl_row = QHBoxLayout()
        ctrl_row.setSpacing(4)
        self.cmb_kpi_tile = QComboBox()
        self.cmb_kpi_tile.setMinimumWidth(115)
        self.cmb_kpi_tile.setFixedHeight(24)

        self.btn_kpi_left = QPushButton("◀")
        self.btn_kpi_left.setFixedSize(26, 24)
        self.btn_kpi_left.setStyleSheet("padding: 0px;")
        self.btn_kpi_left.setToolTip("Przesuń wybrany kafelek wyżej / w lewo")

        self.btn_kpi_right = QPushButton("▶")
        self.btn_kpi_right.setFixedSize(26, 24)
        self.btn_kpi_right.setStyleSheet("padding: 0px;")
        self.btn_kpi_right.setToolTip("Przesuń wybrany kafelek niżej / w prawo")

        self.btn_kpi_reset = QPushButton("Reset")
        self.btn_kpi_reset.setFixedHeight(24)
        self.btn_kpi_reset.setStyleSheet("padding: 1px 7px; font-size: 11px;")

        ctrl_row.addWidget(self.cmb_kpi_tile, 1)
        ctrl_row.addWidget(self.btn_kpi_left)
        ctrl_row.addWidget(self.btn_kpi_right)
        ctrl_row.addWidget(self.btn_kpi_reset)
        lay.addLayout(ctrl_row)

        self.chk_kpi_sync_table = QCheckBox("Pokaż tylko kafelki dla widocznych kolumn tabeli")
        self.chk_kpi_sync_table.setChecked(False)
        self.chk_kpi_sync_table.setStyleSheet("font-size: 11px;")
        self.chk_kpi_sync_table.toggled.connect(lambda _=None: self._refresh_kpi_grid_layout())
        lay.addWidget(self.chk_kpi_sync_table)

        scroll = QScrollArea()
        scroll.setWidgetResizable(True)
        scroll.setFrameShape(QFrame.NoFrame)
        scroll.setHorizontalScrollBarPolicy(Qt.ScrollBarAlwaysOff)

        self.kpi_cards_container = QWidget()
        self._kpi_grid = QGridLayout(self.kpi_cards_container)
        self._kpi_grid.setContentsMargins(0, 0, 2, 0)
        self._kpi_grid.setSpacing(6)
        self._kpi_grid.setColumnStretch(0, 1)
        self._kpi_grid.setColumnStretch(1, 1)

        self.card_cct = MetricCard("CCT (Temp. barwowa)", "K", GEMINI_ACCENT_SOFT)
        self.card_cci = MetricCard("CCI / Δuv (M ← 0 → G)", "", GEMINI_BORDER_LIGHT, show_cci_bar=True)
        self.card_lux = MetricCard("Illuminance Ev", "lx", GEMINI_ACCENT_SOFT)
        self.card_irr = MetricCard("Irradiance Ee", "mW/m²", GEMINI_BORDER_LIGHT)
        self.card_ppfd = MetricCard("PAR PPFD (400–700)", "µmol/m²/s", GEMINI_BORDER_LIGHT)
        self.card_mel = MetricCard("Melanopic EDI (S 026)", "lx", GEMINI_BORDER_LIGHT)
        self.card_ra = MetricCard("CRI Ra / R9", "", GEMINI_ACCENT_SOFT)
        self.card_tlci = MetricCard("TLCI (szacunek)", "/ 100", GEMINI_ACCENT_SOFT)
        self.card_ssi = MetricCard("SSIt / SSId", "", GEMINI_BORDER_LIGHT)
        self.card_tm30 = MetricCard("TM-30 Rf / Rg", "", GEMINI_BORDER_LIGHT)
        self.card_wl = MetricCard("Pik λp / Dom. λd", "nm", GEMINI_BORDER_LIGHT)
        self.card_delta = MetricCard("Porównanie vs Wzorzec", "", GEMINI_BORDER_LIGHT)

        self._kpi_tiles_meta: List[Tuple[str, MetricCard, Tuple[int, ...]]] = [
            ("CCT", self.card_cct, (self.COL_CCT, self.COL_CIE_XY)),
            ("CCI / Δuv", self.card_cci, (self.COL_CCI, self.COL_DUV)),
            ("Illuminance Ev", self.card_lux, (self.COL_LUX,)),
            ("Irradiance Ee", self.card_irr, (self.COL_EE,)),
            ("PAR PPFD", self.card_ppfd, (self.COL_PPFD,)),
            ("Melanopic EDI", self.card_mel, (self.COL_MEL,)),
            ("CRI Ra / R9", self.card_ra, (self.COL_RA, self.COL_R9)),
            ("TLCI", self.card_tlci, (self.COL_TLCI,)),
            ("SSIt / SSId", self.card_ssi, (self.COL_SSI,)),
            ("TM-30 Rf/Rg", self.card_tm30, (self.COL_TM30,)),
            ("Pik / Dom. λ", self.card_wl, (self.COL_WL,)),
            ("vs Wzorzec", self.card_delta, (self.COL_Y,)),
        ]
        self._kpi_order: List[str] = [k for k, _, _ in self._kpi_tiles_meta]

        for key_id, card_widget, _ in self._kpi_tiles_meta:
            self.cmb_kpi_tile.addItem(card_widget.lbl_title.text(), key_id)

        self.btn_kpi_left.clicked.connect(lambda: self._move_selected_kpi_tile(-1))
        self.btn_kpi_right.clicked.connect(lambda: self._move_selected_kpi_tile(1))
        self.btn_kpi_reset.clicked.connect(self._reset_kpi_tile_order)

        # Dane, które ma tylko pomiar z GL SPECTIS (widoczne tylko przy takim pomiarze)
        self.grp_gl_data = QGroupBox("GL SPECTIS")
        gl_lay = QVBoxLayout(self.grp_gl_data)
        self.lbl_gl_data = QLabel()
        self.lbl_gl_data.setTextFormat(Qt.RichText)
        self.lbl_gl_data.setWordWrap(True)
        self.lbl_gl_data.setTextInteractionFlags(Qt.TextSelectableByMouse)
        self.lbl_gl_data.setStyleSheet("font-size: 11px;")
        gl_lay.addWidget(self.lbl_gl_data)
        self.grp_gl_data.hide()

        content = QWidget()
        content_lay = QVBoxLayout(content)
        content_lay.setContentsMargins(0, 0, 0, 0)
        content_lay.setSpacing(6)
        content_lay.addWidget(self.kpi_cards_container, 1)
        content_lay.addWidget(self.grp_gl_data)
        scroll.setWidget(content)
        lay.addWidget(scroll, 1)
        return page

    def _update_gl_data_ui(self, res: Optional[MeasurementResult]):
        """Wskaźniki GL spoza kafelków i stan miernika dla pomiaru z GL SPECTIS."""
        self.grp_gl_data.setVisible(res is not None and bool(res.gl_data))
        if res is None or not res.gl_data:
            return
        results = {name: value for name, _, value in _gl_results(res)}
        rows: List[Tuple[str, str]] = []
        for name, label, unit in GL_PANEL_RESULTS:
            number = _safe_float(results.get(name))
            if number is not None:
                rows.append((label, f"{number:.6g} {unit}".strip()))
        device = {name: value.strip() for name, _, value in res.gl_data["status"]}
        rows += [(name, value) for name, value in device.items() if value and not name.startswith("coefficient_y")]
        table = "".join(
            f"<tr><td>{html.escape(label)}</td><td align='right'>{html.escape(value)}</td></tr>" for label, value in rows
        )
        note = "" if device else "<p>" + t_bi(
            "The meter did not send its own data (temperatures, integration time, calibration).",
            "Miernik nie przysłał swoich danych (temperatury, czas integracji, kalibracja).",
        ) + "</p>"
        self.lbl_gl_data.setText(f"<table width='100%' cellspacing='0' cellpadding='2'>{table}</table>{note}")

    def _build_category_export_import(self) -> QWidget:
        """Kategoria 3: Eksport i Import + podsumowanie bieżącej sesji."""
        scroll = QScrollArea()
        scroll.setWidgetResizable(True)
        scroll.setFrameShape(QFrame.NoFrame)

        page = QWidget()
        lay = QVBoxLayout(page)
        lay.setContentsMargins(8, 8, 8, 8)
        lay.setSpacing(10)

        # Podsumowanie sesji
        self.grp_sess_sum = QGroupBox("Current Session Summary")
        sum_lay = QFormLayout(self.grp_sess_sum)
        sum_lay.setSpacing(5)
        self.lbl_sess_total = QLabel("0")
        self.lbl_sess_vis = QLabel("0")
        self.lbl_sess_base = QLabel("None")
        self.lbl_sess_base.setWordWrap(True)
        self.lbl_sess_dirty = QLabel("No unsaved changes")
        self.lbl_sess_dirty.setStyleSheet(f"color: {GEMINI_GREEN}; font-weight: 600;")

        self.lbl_export_proj_dir = QLabel("")
        self.lbl_export_proj_dir.setWordWrap(True)
        self.lbl_export_proj_dir.setStyleSheet(f"color: {GEMINI_TEXT_MUTED}; font-size: 11px;")

        self.btn_choose_export_base = QPushButton("📁 Change Base Folder…")
        self.btn_choose_export_base.clicked.connect(lambda _checked=False: self._choose_export_base_dir())

        self._sess_form_labels = [
            QLabel("Measurements:"),
            QLabel("Visible on charts:"),
            QLabel("Active baseline:"),
            QLabel("Changes status:"),
            QLabel("Export folder:"),
        ]
        sum_lay.addRow(self._sess_form_labels[0], self.lbl_sess_total)
        sum_lay.addRow(self._sess_form_labels[1], self.lbl_sess_vis)
        sum_lay.addRow(self._sess_form_labels[2], self.lbl_sess_base)
        sum_lay.addRow(self._sess_form_labels[3], self.lbl_sess_dirty)
        sum_lay.addRow(self._sess_form_labels[4])
        sum_lay.addRow(self.lbl_export_proj_dir)
        sum_lay.addRow(self.btn_choose_export_base)
        lay.addWidget(self.grp_sess_sum)

        # Projekt / Sesja
        self.grp_proj_io = QGroupBox("Project / Session")
        grp_proj = self.grp_proj_io
        p_lay = QVBoxLayout(grp_proj)
        p_lay.setSpacing(6)

        self.btn_import = QPushButton("📂 Importuj projekt / dane JSON (lub CSV)…")
        self.btn_import.setToolTip("Wczytaj projekt JSON (z metadanymi) lub zaimportuj pomiary z JSON / CSV")
        self.btn_import.clicked.connect(lambda _checked=False: self.import_measurements())

        self.btn_import_csv = QPushButton("📥 Importuj pomiary CSV…")
        self.btn_import_csv.setToolTip("Zaimportuj serię pomiarową z pliku CSV (widmo 1 nm) i dołącz do sesji")
        self.btn_import_csv.clicked.connect(
            lambda _checked=False: self.import_measurements(
                file_filter="Pliki CSV (*.csv);;Pliki pomiarowe (*.json *.csv);;Pliki JSON (*.json)"
            )
        )

        self.btn_export_json = QPushButton("💾 Zapisz projekt JSON (sesja + metadane)")
        self.btn_export_json.setObjectName("PrimaryBtn")
        self.btn_export_json.setToolTip("Zapisz pełny projekt (metadane projektu i lampy + wszystkie pomiary)")
        self.btn_export_json.clicked.connect(lambda _checked=False: self.export_json())

        self.btn_clear = QPushButton("🗑 Wyczyść dane sesji")
        self.btn_clear.setObjectName("StopSeriesBtn")
        self.btn_clear.clicked.connect(lambda _checked=False: self.clear_history())

        p_lay.addWidget(self.btn_import)
        p_lay.addWidget(self.btn_import_csv)
        p_lay.addWidget(self.btn_export_json)
        p_lay.addWidget(self.btn_clear)
        lay.addWidget(grp_proj)

        # Dane pomiarowe
        self.grp_data_io = QGroupBox("Measurement Data && Charts")
        d_lay = QVBoxLayout(self.grp_data_io)
        d_lay.setSpacing(6)

        self.btn_export_csv = QPushButton("📊 Export CSV (GL Optics + SL_)")
        self.btn_export_csv.clicked.connect(lambda _checked=False: self.export_csv())

        self.btn_export_mmg = QPushButton("📈 Export MMG (GL Optics)")
        self.btn_export_mmg.clicked.connect(lambda _checked=False: self.export_mmg())

        self.btn_export_spdx = QPushButton("🌈 Export .SPDX (IES TM-27-14)")
        self.btn_export_spdx.clicked.connect(lambda _checked=False: self.export_spdx())

        self.btn_export_gsheets = QPushButton("☁ Export to Google Sheets")
        self.btn_export_gsheets.clicked.connect(lambda _checked=False: self.export_to_google_sheets())

        self.btn_export_png_cat3 = QPushButton("🖼 Export Individual Charts PNG…")
        self.btn_export_png_cat3.clicked.connect(lambda: self.report_widget.export_charts_png())

        d_lay.addWidget(self.btn_export_csv)
        d_lay.addWidget(self.btn_export_mmg)
        d_lay.addWidget(self.btn_export_spdx)
        d_lay.addWidget(self.btn_export_gsheets)
        d_lay.addWidget(self.btn_export_png_cat3)
        lay.addWidget(self.grp_data_io)

        lay.addStretch()
        scroll.setWidget(page)
        return scroll

    def _build_category_setup(self) -> QWidget:
        """Kategoria 5: Setup — wybór języka, źródła pomiaru, wbudowany menedżer sterowników USB, Test USB i Update."""
        scroll = QScrollArea()
        scroll.setWidgetResizable(True)
        scroll.setFrameShape(QFrame.NoFrame)

        page = QWidget()
        lay = QVBoxLayout(page)
        lay.setContentsMargins(8, 8, 8, 8)
        lay.setSpacing(10)

        # 1. Wybór języka (Language / Język)
        self.grp_setup_lang = QGroupBox("Language / Język")
        lang_lay = QFormLayout(self.grp_setup_lang)
        lang_lay.setSpacing(6)
        self.lbl_setup_lang = QLabel("Application language:")
        self.cmb_language = QComboBox()
        self.cmb_language.addItem("English", "en")
        self.cmb_language.addItem("Polski", "pl")
        self.cmb_language.setCurrentIndex(0)
        self.cmb_language.currentIndexChanged.connect(self._on_language_combo_changed)
        lang_lay.addRow(self.lbl_setup_lang, self.cmb_language)
        lay.addWidget(self.grp_setup_lang)

        # 2. Wybór źródła pomiaru (Sekonic C-800 + GL SPECTIS + symulatory).
        #    Niżej widać tylko ustawienia wybranego źródła: _update_source_panels().
        self.grp_setup_source = QGroupBox("Measurement Source Selection")
        src_lay = QVBoxLayout(self.grp_setup_source)
        src_lay.setSpacing(6)
        self.cmb_source = QComboBox()
        self.cmb_source.setSizeAdjustPolicy(QComboBox.AdjustToMinimumContentsLengthWithIcon)   # długie nazwy nie poszerzają panelu
        self.cmb_source.setMinimumContentsLength(20)
        for key, label in self.adapter.mode_labels():
            self.cmb_source.addItem(label, key)
        self.cmb_source.currentIndexChanged.connect(self._on_source_changed)
        src_lay.addWidget(self.cmb_source)
        lay.addWidget(self.grp_setup_source)

        # 2a. Połączenie USB — GL Optics
        self.grp_setup_gl_usb = QGroupBox("GL Optics (USB)")
        glu_lay = QVBoxLayout(self.grp_setup_gl_usb)
        glu_lay.setSpacing(6)
        self.lbl_gl_usb_desc = QLabel("")
        self.lbl_gl_usb_desc.setWordWrap(True)
        self.lbl_gl_usb_desc.setStyleSheet(f"color: {GEMINI_TEXT_MUTED}; font-size: 11px;")
        glu_lay.addWidget(self.lbl_gl_usb_desc)

        glu_btn_row = QHBoxLayout()
        glu_btn_row.setSpacing(5)
        self.btn_gl_usb_test = QPushButton("Test USB")
        self.btn_gl_usb_test.clicked.connect(self._on_gl_usb_test)
        self.btn_gl_usb_connect = QPushButton("Connect USB")
        self.btn_gl_usb_connect.setObjectName("PrimaryBtn")
        self.btn_gl_usb_connect.clicked.connect(self._on_gl_usb_connect_clicked)
        glu_btn_row.addWidget(self.btn_gl_usb_test, 1)
        glu_btn_row.addWidget(self.btn_gl_usb_connect, 1)
        glu_lay.addLayout(glu_btn_row)

        self.lbl_gl_usb_status = QLabel("")
        self.lbl_gl_usb_status.setTextFormat(Qt.PlainText)
        self.lbl_gl_usb_status.setWordWrap(True)
        glu_lay.addWidget(self.lbl_gl_usb_status)
        lay.addWidget(self.grp_setup_gl_usb)

        # 2b. Połączenie Wi-Fi — GL SPECTIS 1.0 Touch + Flicker
        self.grp_setup_gl_wifi = QGroupBox("GL SPECTIS 1.0 Touch + Flicker (Wi-Fi)")
        gl_lay = QVBoxLayout(self.grp_setup_gl_wifi)
        gl_lay.setSpacing(6)

        self.lbl_gl_desc = QLabel("")
        self.lbl_gl_desc.setWordWrap(True)
        self.lbl_gl_desc.setStyleSheet(f"color: {GEMINI_TEXT_MUTED}; font-size: 11px;")
        gl_lay.addWidget(self.lbl_gl_desc)

        gl_form = QFormLayout()
        gl_form.setSpacing(5)
        self.lbl_gl_ip_k = QLabel("IP Address:")
        self.ed_gl_ip = QLineEdit()
        self.ed_gl_ip.setPlaceholderText("192.168.1.100  /  192.168.43.1")
        self.ed_gl_ip.textChanged.connect(self._on_gl_wifi_settings_changed)

        port_row = QHBoxLayout()
        port_row.setSpacing(5)
        self.spin_gl_port = QSpinBox()
        self.spin_gl_port.setRange(1, 65535)
        self.spin_gl_port.setValue(GL_SPECTIS_DEFAULT_PORT)
        self.spin_gl_port.setFixedWidth(78)
        self.spin_gl_port.valueChanged.connect(self._on_gl_wifi_settings_changed)

        self.lbl_gl_timeout_k = QLabel("Timeout:")
        self.spin_gl_timeout = QDoubleSpinBox()
        self.spin_gl_timeout.setRange(1.0, 30.0)
        self.spin_gl_timeout.setDecimals(1)
        self.spin_gl_timeout.setSuffix(" s")
        self.spin_gl_timeout.setValue(5.0)
        self.spin_gl_timeout.setFixedWidth(72)
        self.spin_gl_timeout.valueChanged.connect(self._on_gl_wifi_settings_changed)

        port_row.addWidget(self.spin_gl_port)
        port_row.addWidget(self.lbl_gl_timeout_k)
        port_row.addWidget(self.spin_gl_timeout)
        port_row.addStretch()

        self.lbl_gl_port_k = QLabel("TCP Port:")
        self.lbl_gl_found_k = QLabel("Found:")
        self.cmb_gl_found = QComboBox()
        self.cmb_gl_found.setSizeAdjustPolicy(QComboBox.AdjustToMinimumContentsLengthWithIcon)
        self.cmb_gl_found.setMinimumContentsLength(16)
        self.cmb_gl_found.addItem("—", None)
        self.cmb_gl_found.currentIndexChanged.connect(self._on_gl_found_selected)

        gl_form.addRow(self.lbl_gl_ip_k, self.ed_gl_ip)
        gl_form.addRow(self.lbl_gl_port_k, port_row)
        gl_form.addRow(self.lbl_gl_found_k, self.cmb_gl_found)
        gl_lay.addLayout(gl_form)

        gl_btn_row = QHBoxLayout()
        gl_btn_row.setSpacing(5)
        self.btn_gl_scan = QPushButton("🔍 Scan Wi-Fi")
        self.btn_gl_scan.setObjectName("PrimaryBtn")
        self.btn_gl_scan.clicked.connect(self._on_gl_wifi_scan_clicked)

        self.btn_gl_test = QPushButton("Test Wi-Fi")
        self.btn_gl_test.clicked.connect(self._on_gl_wifi_test)

        self.btn_gl_use = QPushButton("Use Wi-Fi")
        self.btn_gl_use.clicked.connect(self._on_gl_wifi_select_source)

        gl_btn_row.addWidget(self.btn_gl_scan, 1)
        gl_btn_row.addWidget(self.btn_gl_test, 1)
        gl_lay.addLayout(gl_btn_row)
        gl_lay.addWidget(self.btn_gl_use)

        self.pb_gl_scan = QProgressBar()
        self.pb_gl_scan.setRange(0, 100)
        self.pb_gl_scan.setValue(0)
        self.pb_gl_scan.setFixedHeight(16)
        self.pb_gl_scan.setVisible(False)
        gl_lay.addWidget(self.pb_gl_scan)

        self.lbl_gl_status = QLabel("")
        self.lbl_gl_status.setTextFormat(Qt.PlainText)
        self.lbl_gl_status.setWordWrap(True)
        self.lbl_gl_status.setStyleSheet(f"color: {GEMINI_TEXT_DIM}; font-size: 11px;")
        gl_lay.addWidget(self.lbl_gl_status)

        self.txt_gl_log = QTextEdit()
        self.txt_gl_log.setReadOnly(True)
        self.txt_gl_log.setMinimumHeight(56)
        self.txt_gl_log.setMaximumHeight(92)
        self.txt_gl_log.setStyleSheet(
            f"QTextEdit {{ background-color: {GEMINI_SURFACE}; border: 1px solid {GEMINI_BORDER}; border-radius: 6px; padding: 4px; font-size: 10.5px; }}"
        )
        gl_lay.addWidget(self.txt_gl_log)
        lay.addWidget(self.grp_setup_gl_wifi)

        # 3. Wewnętrzny menedżer sterowników USB + Test USB
        self.grp_setup_drv = QGroupBox("USB Driver Manager (Sekonic C-800)")
        drv_lay = QVBoxLayout(self.grp_setup_drv)
        drv_lay.setSpacing(6)

        self.lbl_setup_drv_desc = QLabel("")
        self.lbl_setup_drv_desc.setWordWrap(True)
        self.lbl_setup_drv_desc.setStyleSheet(f"color: {GEMINI_TEXT_MUTED}; font-size: 11px;")
        drv_lay.addWidget(self.lbl_setup_drv_desc)

        drv_form = QFormLayout()
        drv_form.setSpacing(4)
        self.lbl_setup_drv_dev_k = QLabel("USB Device:")
        self.lbl_setup_drv_cur_k = QLabel("Active Driver:")
        self.lbl_setup_drv_bak_k = QLabel("Original Backup:")
        self.lbl_setup_drv_dev = QLabel("—")
        self.lbl_setup_drv_dev.setWordWrap(True)
        self.lbl_setup_drv_cur = QLabel("—")
        self.lbl_setup_drv_cur.setWordWrap(True)
        self.lbl_setup_drv_bak = QLabel("—")
        self.lbl_setup_drv_bak.setWordWrap(True)
        drv_form.addRow(self.lbl_setup_drv_dev_k, self.lbl_setup_drv_dev)
        drv_form.addRow(self.lbl_setup_drv_cur_k, self.lbl_setup_drv_cur)
        drv_form.addRow(self.lbl_setup_drv_bak_k, self.lbl_setup_drv_bak)
        drv_lay.addLayout(drv_form)

        drv_btn_row1 = QHBoxLayout()
        drv_btn_row1.setSpacing(5)
        self.btn_drv_install = QPushButton("Replace")
        self.btn_drv_install.setObjectName("PrimaryBtn")
        self.btn_drv_install.clicked.connect(lambda: self._run_setup_driver_action("install-winusb"))

        self.btn_drv_restore = QPushButton("Restore")
        self.btn_drv_restore.clicked.connect(lambda: self._run_setup_driver_action("restore-original"))

        self.btn_drv_refresh = QPushButton("↻")
        self.btn_drv_refresh.setFixedWidth(30)
        self.btn_drv_refresh.clicked.connect(self._refresh_setup_driver_status)

        drv_btn_row1.addWidget(self.btn_drv_install, 1)
        drv_btn_row1.addWidget(self.btn_drv_restore, 1)
        drv_btn_row1.addWidget(self.btn_drv_refresh)
        drv_lay.addLayout(drv_btn_row1)

        self.btn_test_usb = QPushButton("Test USB")
        self.btn_test_usb.clicked.connect(self.on_test_usb)
        drv_lay.addWidget(self.btn_test_usb)

        self.txt_setup_drv_log = QTextEdit()
        self.txt_setup_drv_log.setReadOnly(True)
        self.txt_setup_drv_log.setMinimumHeight(64)
        self.txt_setup_drv_log.setMaximumHeight(95)
        self.txt_setup_drv_log.setStyleSheet(
            f"QTextEdit {{ background-color: {GEMINI_SURFACE}; border: 1px solid {GEMINI_BORDER}; border-radius: 6px; padding: 4px; font-size: 10.5px; }}"
        )
        drv_lay.addWidget(self.txt_setup_drv_log)
        lay.addWidget(self.grp_setup_drv)

        # 4. Aktualizacja online (Update)
        self.grp_setup_upd = QGroupBox("Software Update")
        upd_lay = QVBoxLayout(self.grp_setup_upd)
        upd_lay.setSpacing(6)
        self.lbl_setup_ver = QLabel(f"Installed version: <b>{APP_DISPLAY_NAME}</b>")
        self.lbl_setup_ver.setStyleSheet(f"color: {GEMINI_TEXT_MUTED}; font-size: 11.5px;")
        self.btn_online_update = QPushButton("Update")
        self.btn_online_update.setObjectName("PrimaryBtn")
        self.btn_online_update.clicked.connect(self.open_online_updater)
        upd_lay.addWidget(self.lbl_setup_ver)
        upd_lay.addWidget(self.btn_online_update)
        lay.addWidget(self.grp_setup_upd)

        # 5. Prawa autorskie na samym dole
        lay.addStretch()
        self.lbl_ogson_logo = QLabel()
        self.lbl_ogson_logo.setAlignment(Qt.AlignCenter)
        self.lbl_ogson_logo.setPixmap(_ogson_logo_pixmap(self.devicePixelRatioF()))
        self.lbl_copyright = QLabel("Copyright OGSON fixtures studio")
        self.lbl_copyright.setAlignment(Qt.AlignCenter)
        self.lbl_copyright.setStyleSheet(f"color: {GEMINI_TEXT_MUTED}; font-size: 11px;")
        lay.addWidget(self.lbl_ogson_logo)
        lay.addWidget(self.lbl_copyright)

        self._update_source_panels()
        scroll.setWidget(page)
        return scroll

    def _update_source_panels(self):
        """Setup pokazuje tylko ustawienia wybranego źródła pomiaru (symulatory nie mają żadnych)."""
        mode = self.cmb_source.currentData()
        self.grp_setup_drv.setVisible(mode == "usb")
        self.grp_setup_gl_usb.setVisible(mode == "gl_spectis_wifi")
        self.grp_setup_gl_wifi.setVisible(mode == "gl_spectis_wifi")

    # --- GL Optics przez USB --------------------------------------------------
    def _refresh_gl_usb_ui(self, message: str = "", color: str = ""):
        gl = self.adapter.gl_wifi
        self.btn_gl_usb_connect.setText(
            t_bi("Disconnect USB", "Rozłącz USB") if gl.usb_connected else t_bi("Connect USB", "Połącz USB")
        )
        if not message:
            message = (
                t_bi(f"Connected: {gl.usb_label}", f"Połączono: {gl.usb_label}") if gl.usb_connected
                else t_bi("Not connected over USB.", "Brak połączenia USB.")
            )
            color = GEMINI_GREEN if gl.usb_connected else GEMINI_TEXT_DIM
        self.lbl_gl_usb_status.setText(message)
        self.lbl_gl_usb_status.setStyleSheet(f"color: {color or GEMINI_TEXT_MUTED}; font-size: 11px;")

    def _run_gl_usb(self, fn, on_done, message: str):
        if self._meter_busy():
            self.status_bar.showMessage(t_bi("Measurement in progress — try again in a moment.", "Trwa pomiar — spróbuj za chwilę."))
            return
        self._refresh_gl_usb_ui(message)
        self._run_background(
            fn,
            on_done,
            self._on_gl_usb_failed,
            busy_widgets=(
                self.btn_gl_usb_test, self.btn_gl_usb_connect, self.btn_gl_use, self.btn_measure_single,
                self.btn_start_series, self.btn_dark_cal, self.cmb_source,
            ),
        )

    def _on_gl_usb_failed(self, err: str):
        self._gl_wifi_log(f"USB: {err}")
        self._refresh_gl_usb_ui(err, GEMINI_RED)
        self._show_plain(QMessageBox.Warning, "GL Optics USB", err)

    def _scan_gl_usb(self) -> Tuple[bool, List[dict]]:
        """(czy działa GL SPECTROSOFT, urządzenia Android na USB). Wywoływane poza wątkiem okna."""
        return self.adapter.gl_wifi.spectrosoft_running(), self.adapter.gl_usb_devices()

    def _on_gl_usb_test(self):
        if self.adapter.gl_wifi.usb_connected:
            self._refresh_gl_usb_ui()
            self._show_plain(QMessageBox.Information, "GL Optics USB", self.lbl_gl_usb_status.text())
            return
        self._run_gl_usb(self._scan_gl_usb, lambda res: self._on_gl_usb_test_done(*res), t_bi("Checking USB…", "Sprawdzanie USB…"))

    def _on_gl_usb_test_done(self, spectrosoft: bool, devices: List[dict]):
        lines = []
        for dev in devices:
            state = t_bi("ready to connect", "gotowe do połączenia") if dev["ready"] else t_bi(
                "no Android USB Driver (it is part of the GL SPECTROSOFT installer)",
                "brak sterownika Android USB Driver (jest w instalatorze GL SPECTROSOFT)",
            )
            if dev["ready"] and not dev["is_gl"]:
                state += t_bi(", but it does not identify itself as GL SPECTIS", ", ale nie przedstawia się jako GL SPECTIS")
            lines.append(f"{dev['label']}: {state}.")
        if spectrosoft:
            lines.append(t_bi(
                f"GL SPECTROSOFT is running on this computer (port {GL_SPECTROSOFT_PORT}).",
                f"GL SPECTROSOFT działa na tym komputerze (port {GL_SPECTROSOFT_PORT}).",
            ))
        usable = spectrosoft or any(d["ready"] for d in devices)
        if usable:
            lines.append(t_bi("Click Connect USB.", "Kliknij Połącz USB."))
        elif not devices:
            lines.append(t_bi(
                "No GL meter found on USB. Check the cable and turn the meter on.",
                "Nie wykryto miernika GL na USB. Sprawdź kabel i włącz miernik.",
            ))
        text = "\n".join(lines)
        self._gl_wifi_log("USB: " + " | ".join(lines))
        self._refresh_gl_usb_ui(text, GEMINI_GREEN if usable else GEMINI_AMBER)
        self._show_plain(QMessageBox.Information if usable else QMessageBox.Warning, "GL Optics USB", text)

    def _on_gl_usb_connect_clicked(self):
        if self.adapter.gl_wifi.usb_connected:
            if self._meter_busy():
                self.status_bar.showMessage(t_bi("Measurement in progress — try again in a moment.", "Trwa pomiar — spróbuj za chwilę."))
                return
            self.adapter.gl_wifi.disconnect_usb()
            self._refresh_gl_usb_ui()
            return
        self._run_gl_usb(self._scan_gl_usb, lambda res: self._on_gl_usb_scanned(*res), t_bi("Looking for the meter…", "Szukanie miernika…"))

    def _on_gl_usb_scanned(self, spectrosoft: bool, devices: List[dict]):
        """Wybiera, z czym się połączyć. Telefon z Androidem wygląda na USB tak samo, więc w razie wątpliwości pyta."""
        device = None
        if not spectrosoft:
            if not devices:
                self._on_gl_usb_test_done(False, [])
                return
            named = [d for d in devices if d["is_gl"]]
            if len(named) == 1:
                device = named[0]
            else:
                choices = named or devices
                labels = [f"{i}. {d['label']}" for i, d in enumerate(choices, 1)]
                picked, accepted = QInputDialog.getItem(
                    self, "GL Optics USB",
                    t_bi("Which device is the GL meter?", "Które urządzenie to miernik GL?"), labels, 0, False,
                )
                if not accepted:
                    self._refresh_gl_usb_ui()
                    return
                device = choices[labels.index(picked)]
        self._run_gl_usb(
            lambda: self.adapter.gl_wifi.connect_usb(device),
            self._on_gl_usb_connected,
            t_bi(
                "Connecting… If the meter asks about USB debugging, confirm it on its screen.",
                "Łączenie… Jeśli miernik zapyta o debugowanie USB, potwierdź na jego ekranie.",
            ),
        )

    def _on_gl_usb_connected(self, message: str):
        self._gl_wifi_log(f"USB: {message}")
        self._refresh_gl_usb_ui(message, GEMINI_GREEN)
        self.status_bar.showMessage(message)

    def _setup_drv_log(self, msg: str):
        if hasattr(self, "txt_setup_drv_log"):
            ts = datetime.now().strftime("%H:%M:%S")
            self.txt_setup_drv_log.append(f"[{ts}] {_log_html(msg)}")

    def _gl_wifi_log(self, msg: str):
        if hasattr(self, "txt_gl_log"):
            ts = datetime.now().strftime("%H:%M:%S")
            self.txt_gl_log.append(f"[{ts}] {_log_html(msg)}")

    def _on_gl_wifi_settings_changed(self, *_args):
        if not hasattr(self, "ed_gl_ip"):
            return
        ip_str = self.ed_gl_ip.text().strip()
        port_val = int(self.spin_gl_port.value())
        to_val = float(self.spin_gl_timeout.value())
        self.adapter.gl_wifi.configure(ip_str, port_val, to_val)

    def _on_gl_wifi_select_source(self):
        """Pomiary przez Wi-Fi: rozłącza USB, jeśli było połączone."""
        if self._meter_busy():
            self.status_bar.showMessage(t_bi("Measurement in progress — try again in a moment.", "Trwa pomiar — spróbuj za chwilę."))
            return
        self.adapter.gl_wifi.disconnect_usb()
        self._refresh_gl_usb_ui()
        self._on_gl_wifi_settings_changed()
        self._save_ui_layout_config()
        idx = self.cmb_source.findData("gl_spectis_wifi")
        if idx >= 0:
            self.cmb_source.setCurrentIndex(idx)
            ip_s, port_v, _ = self.adapter.gl_wifi.get_config()
            self.status_bar.showMessage(
                t_bi(
                    f"Active source: GL SPECTIS 1.0 Touch + Flicker (Wi-Fi {ip_s or 'no IP'}:{port_v})",
                    f"Aktywne źródło: GL SPECTIS 1.0 Touch + Flicker (Wi-Fi {ip_s or 'brak IP'}:{port_v})",
                )
            )

    def _on_gl_found_selected(self, idx: int):
        if idx < 0 or not hasattr(self, "cmb_gl_found"):
            return
        data = self.cmb_gl_found.itemData(idx)
        if isinstance(data, dict) and data.get("ip"):
            self.ed_gl_ip.setText(str(data["ip"]))
            if data.get("port"):
                self.spin_gl_port.setValue(int(data["port"]))
            self._on_gl_wifi_settings_changed()
            self._save_ui_layout_config()

    def _on_gl_wifi_scan_clicked(self):
        if self._gl_scan_worker is not None and self._gl_scan_worker.isRunning():
            self._gl_scan_worker.request_stop()
            self.btn_gl_scan.setEnabled(False)
            self.lbl_gl_status.setText(t_bi("Stopping Wi-Fi scan…", "Zatrzymywanie skanowania Wi-Fi…"))
            return

        self._on_gl_wifi_settings_changed()
        cur_ip = self.ed_gl_ip.text().strip()
        cur_port = int(self.spin_gl_port.value())
        extra_ips = [cur_ip] if cur_ip else []

        self.cmb_gl_found.blockSignals(True)
        self.cmb_gl_found.clear()
        self.cmb_gl_found.addItem(t_bi("Scanning…", "Skanowanie…"), None)
        self.cmb_gl_found.blockSignals(False)

        self.pb_gl_scan.setValue(0)
        self.pb_gl_scan.setVisible(True)
        self.btn_gl_scan.setText(t_bi("■ Stop Scan", "■ Stop"))
        self.btn_gl_test.setEnabled(False)
        self.lbl_gl_status.setStyleSheet(f"color: {GEMINI_TEXT_MUTED}; font-size: 11px;")
        self.lbl_gl_status.setText(t_bi("Scanning Wi-Fi network for GL SPECTIS…", "Skanowanie sieci Wi-Fi w poszukiwaniu GL SPECTIS…"))
        self._gl_wifi_log(t_bi(f"Starting Wi-Fi scan (primary port {cur_port})…", f"Rozpoczęto skanowanie Wi-Fi (port główny {cur_port})…"))

        self._gl_scan_worker = GLSpectisWiFiScannerWorker(primary_port=cur_port, extra_ips=extra_ips)
        self._gl_scan_worker.progress.connect(self._on_gl_scan_progress)
        self._gl_scan_worker.device_found.connect(self._on_gl_scan_device_found)
        self._gl_scan_worker.scan_finished.connect(self._on_gl_scan_finished)
        self._gl_scan_worker.scan_error.connect(self._on_gl_scan_error)
        self._gl_scan_worker.start()

    def _on_gl_scan_progress(self, pct: int, msg: str):
        self.pb_gl_scan.setValue(pct)
        self.lbl_gl_status.setText(msg)

    def _on_gl_scan_device_found(self, dev: dict):
        tag = "★ GL" if dev.get("is_gl") else "TCP"
        self._gl_wifi_log(f"[{tag}] {dev.get('ip')}:{dev.get('port')} — {dev.get('label')}")

    def _on_gl_scan_finished(self, devices: list):
        self.btn_gl_scan.setEnabled(True)
        self.btn_gl_scan.setText(t_bi("🔍 Scan Wi-Fi", "🔍 Skanuj Wi-Fi"))
        self.btn_gl_test.setEnabled(True)
        self.pb_gl_scan.setVisible(False)

        self.cmb_gl_found.blockSignals(True)
        self.cmb_gl_found.clear()
        if not devices:
            self.cmb_gl_found.addItem(t_bi("No devices found", "Nie znaleziono urządzeń"), None)
            self.lbl_gl_status.setText(
                t_bi(
                    "No GL SPECTIS found on local Wi-Fi. Check IP manually or connect to the meter's Wi-Fi.",
                    "Nie znaleziono GL SPECTIS w lokalnym Wi-Fi. Wpisz adres IP ręcznie lub połącz się z Wi-Fi miernika.",
                )
            )
            self.lbl_gl_status.setStyleSheet(f"color: {GEMINI_AMBER}; font-size: 11px;")
            self._gl_wifi_log(t_bi("Scan finished: 0 devices found.", "Skanowanie zakończone: nie znaleziono urządzeń."))
        else:
            gl_devices = [d for d in devices if d.get("is_gl")]
            if len(gl_devices) != 1:
                self.cmb_gl_found.addItem(t_bi("— select the meter —", "— wybierz miernik —"), None)
            for d in devices:
                prefix = "★ " if d.get("is_gl") else ""
                self.cmb_gl_found.addItem(f"{prefix}{d['ip']}:{d['port']} ({d['label']})", d)
            if len(gl_devices) == 1:
                # Adres zmieniamy sami tylko wtedy, gdy urządzenie przedstawiło się jako GL SPECTIS
                found = gl_devices[0]
                self.cmb_gl_found.setCurrentIndex(devices.index(found))
                self.ed_gl_ip.setText(str(found["ip"]))
                self.spin_gl_port.setValue(int(found["port"]))
                self._on_gl_wifi_settings_changed()
                self._save_ui_layout_config()
                self.lbl_gl_status.setText(
                    t_bi(
                        f"Found {len(devices)} device(s). Selected {found['ip']}:{found['port']}.",
                        f"Znaleziono {len(devices)} urządzeń. Wybrano {found['ip']}:{found['port']}.",
                    )
                )
                self.lbl_gl_status.setStyleSheet(f"color: {GEMINI_GREEN}; font-weight: 600; font-size: 11px;")
            else:
                self.cmb_gl_found.setCurrentIndex(0)
                self.lbl_gl_status.setText(
                    t_bi(
                        f"Found {len(devices)} device(s), none confirmed as the only GL SPECTIS. Select the meter from the list.",
                        f"Znaleziono {len(devices)} urządzeń, ale żadne nie jest jednoznacznie GL SPECTIS. Wybierz miernik z listy.",
                    )
                )
                self.lbl_gl_status.setStyleSheet(f"color: {GEMINI_AMBER}; font-size: 11px;")
        self.cmb_gl_found.blockSignals(False)

    def _on_gl_scan_error(self, err: str):
        self.btn_gl_scan.setEnabled(True)
        self.btn_gl_scan.setText(t_bi("🔍 Scan Wi-Fi", "🔍 Skanuj Wi-Fi"))
        self.btn_gl_test.setEnabled(True)
        self.pb_gl_scan.setVisible(False)
        self.lbl_gl_status.setText(t_bi(f"Scan error: {err}", f"Błąd skanowania: {err}"))
        self.lbl_gl_status.setStyleSheet(f"color: {GEMINI_RED}; font-size: 11px;")
        self._gl_wifi_log(f"ERROR: {err}")

    def _on_gl_wifi_test(self):
        self._on_gl_wifi_settings_changed()
        self._save_ui_layout_config()
        ip_s, port_v, _ = self.adapter.gl_wifi.get_config()
        self.lbl_gl_status.setText(t_bi(f"Testing {ip_s}:{port_v}…", f"Testowanie {ip_s}:{port_v}…"))
        self.lbl_gl_status.setStyleSheet(f"color: {GEMINI_TEXT_MUTED}; font-size: 11px;")
        self._run_background(
            self.adapter.gl_wifi.test_connection,
            lambda res: self._on_gl_wifi_test_done(ip_s, port_v, *res),
            lambda err: self._on_gl_wifi_test_done(ip_s, port_v, False, err),
            busy_widgets=(self.btn_gl_test, self.btn_gl_scan),
        )

    def _on_gl_wifi_test_done(self, ip_s: str, port_v: int, ok: bool, msg: str):
        self._gl_wifi_log(msg.replace("\n", " | "))
        if ok:
            self.lbl_gl_status.setText(t_bi(f"Connected: {ip_s}:{port_v}", f"Połączono: {ip_s}:{port_v}"))
            self.lbl_gl_status.setStyleSheet(f"color: {GEMINI_GREEN}; font-weight: 700; font-size: 11px;")
            self._show_plain(QMessageBox.Information, "GL SPECTIS Wi-Fi — Test OK", msg)
        else:
            self.lbl_gl_status.setText(t_bi(f"Connection failed ({ip_s}:{port_v})", f"Brak połączenia ({ip_s}:{port_v})"))
            self.lbl_gl_status.setStyleSheet(f"color: {GEMINI_RED}; font-weight: 600; font-size: 11px;")
            self._show_plain(QMessageBox.Warning, "GL SPECTIS Wi-Fi — Test", msg)

    def _refresh_setup_driver_status(self):
        if not hasattr(self, "lbl_setup_drv_dev"):
            return
        if sys.platform != "win32":
            self.lbl_setup_drv_dev.setText(t_bi("Non-Windows OS (macOS / Linux)", "System inny niż Windows (macOS / Linux)"))
            self.lbl_setup_drv_dev.setStyleSheet(f"color: {GEMINI_TEXT_MUTED};")
            self.lbl_setup_drv_cur.setText(t_bi("Native libusb (no driver swap needed)", "Natywny libusb (brak konieczności podmiany)"))
            self.lbl_setup_drv_cur.setStyleSheet(f"color: {GEMINI_GREEN};")
            self.lbl_setup_drv_bak.setText(t_bi("N/A", "Nie dotyczy"))
            self.btn_drv_install.setEnabled(False)
            self.btn_drv_restore.setEnabled(False)
            return

        if self._driver_status_task is not None:
            return  # odczyt już trwa (PowerShell potrafi odpowiadać kilka sekund)
        self.lbl_setup_drv_dev.setText(t_bi("Checking…", "Sprawdzanie…"))
        self.lbl_setup_drv_dev.setStyleSheet(f"color: {GEMINI_TEXT_MUTED};")
        self._driver_status_task = self._run_background(
            lambda: (SekonicWindowsDriverManager.detect_device(), SekonicWindowsDriverManager.get_backup_info()),
            lambda res: self._show_setup_driver_status(*res),
            lambda err: self._show_setup_driver_status({"error": err}, None),
        )

    def _show_setup_driver_status(self, dev: dict, backup: Optional[dict]):
        self._driver_status_task = None
        if dev.get("error"):
            self._setup_drv_log(str(dev["error"]))
        self.btn_drv_install.setEnabled(True)
        self.btn_drv_restore.setEnabled(True)

        if dev.get("present"):
            self.lbl_setup_drv_dev.setText(f"{dev.get('friendly_name') or 'Sekonic C-800'} ({dev.get('status')})")
            self.lbl_setup_drv_dev.setStyleSheet(f"color: {GEMINI_GREEN}; font-weight: 700;")
            if dev.get("is_winusb"):
                self.lbl_setup_drv_cur.setText(t_bi("WinUSB (ready for SekonicLAB)", "WinUSB (gotowy dla SekonicLAB)"))
                self.lbl_setup_drv_cur.setStyleSheet(f"color: {GEMINI_GREEN}; font-weight: 700;")
            else:
                svc = dev.get("service") or t_bi("original", "oryginalny")
                self.lbl_setup_drv_cur.setText(t_bi(f"Original / other ({svc})", f"Oryginalny / inny ({svc})"))
                self.lbl_setup_drv_cur.setStyleSheet(f"color: {GEMINI_AMBER}; font-weight: 700;")
        else:
            self.lbl_setup_drv_dev.setText(t_bi("Not detected (connect & power on Sekonic C-800)", "Nie wykryto (podłącz i włącz Sekonic C-800)"))
            self.lbl_setup_drv_dev.setStyleSheet(f"color: {GEMINI_RED}; font-weight: 700;")
            self.lbl_setup_drv_cur.setText("—")
            self.lbl_setup_drv_cur.setStyleSheet("")

        if backup:
            b_inf = backup.get("inf_name") or backup.get("service") or t_bi("default", "domyślny")
            b_dt = backup.get("saved_at") or ""
            self.lbl_setup_drv_bak.setText(t_bi(f"Saved ({b_inf}, {b_dt})", f"Zapisana ({b_inf}, {b_dt})"))
            self.lbl_setup_drv_bak.setStyleSheet(f"color: {GEMINI_GREEN};")
        else:
            self.lbl_setup_drv_bak.setText(t_bi("None (auto-created before first Replace)", "Brak (tworzy się automatycznie przed Podmień)"))
            self.lbl_setup_drv_bak.setStyleSheet(f"color: {GEMINI_TEXT_DIM};")

    def _run_setup_driver_action(self, action: str):
        if self._meter_busy():
            self.status_bar.showMessage(t_bi("Stop the measurement first.", "Najpierw zatrzymaj pomiar."))
            return
        try:
            self.adapter.close()
        except Exception:
            pass
        self._setup_drv_log(
            t_bi(
                "Replacing driver with WinUSB (UAC prompt may appear)…",
                "Podmiana sterownika na WinUSB (może pojawić się okno UAC)…",
            )
            if action == "install-winusb"
            else t_bi(
                "Restoring original Sekonic driver (UAC prompt may appear)…",
                "Przywracanie oryginalnego sterownika (może pojawić się okno UAC)…",
            )
        )
        QApplication.processEvents()
        self.btn_drv_install.setEnabled(False)
        self.btn_drv_restore.setEnabled(False)
        try:
            ok, msg, need_reboot = SekonicWindowsDriverManager.run_elevated_action(action)
        finally:
            self.btn_drv_install.setEnabled(True)
            self.btn_drv_restore.setEnabled(True)

        self._setup_drv_log(msg)
        self._refresh_setup_driver_status()
        if ok:
            extra = t_bi("\n\nWindows suggested restarting your computer.", "\n\nWindows zasugerował ponowne uruchomienie komputera.") if need_reboot else ""
            QMessageBox.information(self, t_bi("USB Drivers — Success", "Sterowniki USB — Sukces"), f"{msg}{extra}")
        else:
            QMessageBox.warning(self, t_bi("USB Drivers — Notice", "Sterowniki USB — Uwaga"), msg)

    def _on_language_combo_changed(self, idx: int):
        if idx < 0:
            return
        lang_code = str(self.cmb_language.itemData(idx) or "en")
        self.set_language(lang_code, save=True)

    def set_language(self, lang: str, *, save: bool = True):
        norm = "pl" if str(lang or "").lower().startswith("pl") else "en"
        self.current_lang = norm
        set_app_lang(norm)
        if hasattr(self, "cmb_language"):
            target_idx = self.cmb_language.findData(norm)
            if target_idx >= 0 and self.cmb_language.currentIndex() != target_idx:
                self.cmb_language.blockSignals(True)
                self.cmb_language.setCurrentIndex(target_idx)
                self.cmb_language.blockSignals(False)
        self.retranslate_ui()
        if save:
            self._save_ui_layout_config()

    def _localized_history_headers(self) -> List[str]:
        return [
            "✓",
            "★",
            t_bi("No.", "Nr"),
            t_bi("Measurement Name", "Nazwa pomiaru"),
            t_bi("Color HEX", "Kolor HEX"),
            t_bi("Time", "Czas"),
            "Δt [s]",
            "QA",
            "CCT [K]",
            "CIE (x, y)",
            "CCI",
            "Δuv",
            "Lux [lx]",
            "Ee [mW/m²]",
            t_bi("Y (vs Baseline)", "Y (vs Wzorzec)"),
            "PPFD",
            "Mel EDI",
            "CRI Ra",
            "R9",
            t_bi("TLCI est.", "TLCI szac."),
            "SSIt / SSId",
            "TM-30 Rf/Rg",
            "λp / λd [nm]",
        ]

    def retranslate_ui(self):
        """Aktualizuje wszystkie etykiety, przyciski, zakładki, nagłówki i wykresy dla bieżącego języka (EN/PL)."""
        # 1. Górny pasek narzędziowy
        self.ed_meas_name.setPlaceholderText(t_bi("Measurement name…", "Nazwa pomiaru…"))
        self.ed_meas_name.setToolTip(t_bi(
            "Base measurement name (e.g. 'Lee 204 CTO'). Subsequent measurements are\n"
            "numbered automatically ('Lee 204 CTO #1', '#2', …).",
            "Nazwa bazowa pomiaru (np. 'Lee 204 CTO'). Kolejne pomiary otrzymują\n"
            "automatyczną numerację ('Lee 204 CTO #1', '#2', …).",
        ))
        self.btn_measure_single.setText(t_bi("▶ Measure [Space]", "▶ Pomiar [Spacja]"))
        self.btn_dark_cal.setText("Dark / Zero" if self.dark_spd is None else "Dark ✓")
        self.btn_dark_cal.setToolTip(t_bi("Save current signal as dark background", "Zapisz bieżący sygnał jako tło ciemne"))
        self._update_baseline_button_ui()

        self.lbl_dt.setText(t_bi("Interval Δt:", "Interwał Δt:"))
        self.lbl_n.setText(t_bi("Measurements N:", "Liczba pomiarów N:"))
        self.spin_count.setToolTip(t_bi("Number of samples in series (0 = infinite)", "Liczba próbek w serii (0 = nieskończona)"))
        self.chk_continuous_mode.setText(t_bi("Continuous", "Ciągły"))
        self.chk_continuous_mode.setToolTip(t_bi("Continuous measurement mode (N=∞ until you click Stop)", "Tryb pomiaru ciągłego (N=∞, dopóki nie klikniesz Stop)"))
        self.chk_series_save.setText(t_bi("Save", "Zapis"))
        self.chk_series_save.setToolTip(t_bi("Append series samples to table (unchecked = live preview without saving)", "Dopisuj próbki serii do tabeli (odznaczone = podgląd ciągły bez zapisu)"))
        self.btn_start_series.setText("● Start")
        self.btn_stop_series.setText("■ Stop")
        if not self.series_running:
            self.progress_series.setFormat(t_bi("Ready", "Gotowy"))

        # 2. Zakładki wykresów (1–6)
        tab_titles = [
            t_bi("1. SPD Spectrum", "1. Spektrogram SPD"),
            "2. CIE 1931 && SDCM",
            "3. TM-30",
            "4. CRI (R1–R15)",
            t_bi("5. QA && Stability", "5. QA && Stabilność"),
            t_bi("6. .IES Creator", "6. Kreator .IES"),
        ]
        for i, ttl in enumerate(tab_titles):
            if i < self.tabs.count():
                self.tabs.setTabText(i, ttl)

        self.chk_spd_overlay.setText(t_bi("All visible", "Wszystkie widoczne"))
        self.chk_spd_overlay.setToolTip(t_bi("Overlay all measurements checked in the ✓ column", "Nakłada na wykresie SPD wszystkie pomiary zaznaczone w kolumnie ✓ tabeli"))
        cur_scale_idx = self.cmb_spd_scale.currentIndex()
        self.cmb_spd_scale.blockSignals(True)
        self.cmb_spd_scale.clear()
        self.cmb_spd_scale.addItems([
            t_bi("Scale: Relative (to max measurement)", "Skala: Względna (do max pomiaru)"),
            t_bi("Scale: Absolute (mW/m²/nm)", "Skala: Bezwzględna (mW/m²/nm)"),
        ])
        self.cmb_spd_scale.setCurrentIndex(max(0, cur_scale_idx))
        self.cmb_spd_scale.blockSignals(False)
        self.chk_show_ref_spd.setText("Blackbody / Daylight")
        self.chk_show_baseline_spd.setText(t_bi("Baseline && ΔSPD", "Wzorzec i ΔSPD"))
        self.chk_cie_overlay.setText(t_bi("All visible measurements on CIE diagram", "Wszystkie widoczne pomiary na diagramie CIE"))
        self.chk_cie_labels.setText(t_bi("Name labels on zoom", "Etykiety nazw na zbliżeniu"))
        self.chk_tm30_overlay.setText(t_bi("Compare all visible measurements on TM-30 chart", "Porównaj wszystkie widoczne pomiary na wykresie TM-30"))
        self.chk_cri_overlay.setText(t_bi("Compare all visible measurements on CRI chart", "Porównaj wszystkie widoczne pomiary na wykresie CRI"))

        # 3. Zakładka 5: QA & Stabilność
        if hasattr(self, "grp_qa_left"):
            self.grp_qa_left.setTitle(t_bi("LED Tolerance Criteria (QA Pass/Fail)", "Kryteria tolerancji LED (GL SpectroSoft QA Pass/Fail)"))
            self.chk_qa_enabled.setText(t_bi("Enable PASS / FAIL evaluation for measurements", "Aktywuj ocenę PASS / FAIL dla pomiarów"))
            qa_lbls = [
                t_bi("Target CCT [K]:", "Docelowa CCT [K]:"),
                t_bi("Tolerance ±ΔCCT [K]:", "Tolerancja ±ΔCCT [K]:"),
                t_bi("Max |Δuv|:", "Maks. |Δuv|:"),
                t_bi("Min CRI Ra:", "Min. CRI Ra:"),
                t_bi("Min R9 (red):", "Min. R9 (czerwony):"),
                t_bi("Min TLCI (estimate):", "Min. TLCI (szacunek):"),
                t_bi("Min Illuminance [lx]:", "Min. natężenie [lx]:"),
            ]
            for lbl_w, txt in zip(self._qa_form_labels, qa_lbls):
                lbl_w.setText(txt)
            self.grp_qa_right.setTitle(t_bi("Temporal Stability Analysis (Burn-in: Min / Max / Mean / σ / Drift)", "Analiza stabilności czasowej (Burn-in: Min / Max / Średnia / σ / Dryf)"))
            if len(self.measurements) < 2:
                self.lbl_series_stats.setText(t_bi(
                    "Series statistics: take at least 2 measurements to calculate CCT, Δuv and flux drift.",
                    "Statystyki serii: wykonaj min. 2 pomiary, aby obliczyć dryf CCT, Δuv i spadki strumienia.",
                ))
            if self.current_result is None:
                self.lbl_qa_banner.setText(t_bi("WAITING FOR MEASUREMENT", "OCZEKIWANIE NA POMIAR"))
            else:
                self._update_qa_banner(self.current_result)

        # 4. Zakładka 6: Kreator .IES
        if hasattr(self, "grp_ies_meta"):
            self.grp_ies_meta.setTitle(t_bi("1. Luminaire Metadata (IESNA LM-63-2002)", "1. Metadane oprawy (IESNA LM-63-2002)"))
            ies_m_lbls = [
                t_bi("Manufacturer [MANUFAC]:", "Producent [MANUFAC]:"),
                t_bi("Catalog No. [LUMCAT]:", "Kod katalogowy [LUMCAT]:"),
                t_bi("Luminaire [LUMINAIRE]:", "Nazwa oprawy [LUMINAIRE]:"),
                t_bi("Lamp [LAMP]:", "Źródło [LAMP]:"),
                t_bi("Input Power [W]:", "Moc pobierana [W]:"),
                t_bi("Luminous Width [m]:", "Szerokość świetlna [m]:"),
                t_bi("Luminous Length [m]:", "Długość świetlna [m]:"),
                t_bi("Luminous Height [m]:", "Wysokość świetlna [m]:"),
            ]
            for lbl_w, txt in zip(self._ies_meta_labels, ies_m_lbls):
                lbl_w.setText(txt)
            self.grp_ies_geom.setTitle(t_bi("2. Measurement Geometry && Beam Model", "2. Geometria pomiaru i model wiązki"))
            ies_g_lbls = [
                t_bi("Measurement Distance d [m]:", "Odległość pomiaru d [m]:"),
                t_bi("C-Plane Symmetry:", "Symetria płaszczyzn C:"),
                t_bi("Vertical Angles Grid γ:", "Siatka kątów pionowych γ:"),
                t_bi("On-Axis E0 [lx] (for model):", "Osiowe E0 [lx] (dla modelu):"),
                "Beam Angle 50% [°]:",
                "Field Angle 10% [°]:",
                t_bi("Scale Luminous Flux [lm] (0=auto):", "Skaluj strumień [lm] (0=auto):"),
            ]
            for lbl_w, txt in zip(self._ies_geom_labels, ies_g_lbls):
                lbl_w.setText(txt)
            cur_sym = self.cmb_ies_sym.currentIndex()
            self.cmb_ies_sym.blockSignals(True)
            self.cmb_ies_sym.clear()
            self.cmb_ies_sym.addItems([
                t_bi("Rotational symmetry (C = 0°)", "Symetria obrotowa (C = 0°)"),
                t_bi("4 planes (C = 0°, 90°, 180°, 270°)", "4 płaszczyzny (C = 0°, 90°, 180°, 270°)"),
                t_bi("Full grid (C = 0°..360° step 30°)", "Pełna siatka (C = 0°..360° co 30°)"),
            ])
            self.cmb_ies_sym.setCurrentIndex(max(0, cur_sym))
            self.cmb_ies_sym.blockSignals(False)

            cur_vs = self.cmb_ies_vstep.currentIndex()
            self.cmb_ies_vstep.blockSignals(True)
            self.cmb_ies_vstep.clear()
            self.cmb_ies_vstep.setToolTip(t_bi(
                "Auto fits the beam model. For measuring angle by angle with the C-800 choose the 5° or 10° step.",
                "Auto dopasowuje siatkę do modelu wiązki. Do pomiaru kąt po kącie z C-800 wybierz krok 5° albo 10°.",
            ))
            self.cmb_ies_vstep.addItems([
                t_bi("Auto: dense near the axis, then γ = 5°", "Auto: gęsto przy osi, dalej γ = 5°"),
                t_bi("Vertical step γ = 5° (0°..90°)", "Krok pionowy γ = 5° (0°..90°)"),
                t_bi("Vertical step γ = 10° (0°..90°)", "Krok pionowy γ = 10° (0°..90°)"),
                t_bi("Full sphere γ = 10° (0°..180°)", "Pełna kula γ = 10° (0°..180°)"),
            ])
            self.cmb_ies_vstep.setCurrentIndex(max(0, cur_vs))
            self.cmb_ies_vstep.blockSignals(False)

            self.btn_pull_c800.setText(t_bi("↓ Pull E0, CCT && CRI from last measurement", "↓ Pobierz E0, CCT i CRI z ostatniego pomiaru"))
            self.btn_synth_ies.setText(t_bi("⚙ Synthesize beam profile from E0 + Beam/Field", "⚙ Generuj profil wiązki z E0 + Beam/Field"))
            self.btn_gonio_step.setText(t_bi("📡 Measure selected angle with C-800 (I = E·d²)", "📡 Zmierz zaznaczony kąt z C-800 (I = E·d²)"))
            self.btn_save_ies.setText(t_bi("💾 Save .IES File (IESNA LM-63-2002)", "💾 Zapisz plik .IES (IESNA LM-63-2002)"))
            self.grp_ies_mid.setTitle(t_bi("3. Candela Matrix I(C, γ) [cd]", "3. Macierz światłości I(C, γ) [cd]"))
            self.lbl_ies_mid_hint.setText(t_bi(
                "Click a cell to measure that angle with the C-800.", "Kliknij komórkę, aby zmierzyć ten kąt z C-800.",
            ))
            self.grp_ies_right.setTitle(t_bi("4. Polar Candela Diagram", "4. Krzywa światłości (Polar Candela Diagram)"))

        # 5. Złączona tabela pomiarów
        self.btn_mgr_all.setText(t_bi("All", "Wszystkie"))
        self.btn_mgr_none.setText(t_bi("None", "Żaden"))
        self.btn_mgr_solo.setText(t_bi("Solo", "Tylko ten"))
        self.btn_mgr_rename.setText(t_bi("Rename [F2]", "Nazwa [F2]"))
        self.btn_mgr_base.setText(t_bi("Baseline", "Wzorzec"))
        self.btn_mgr_delete.setText(t_bi("Delete [Del]", "Usuń [Del]"))
        self.btn_float_table.setText(
            t_bi("⬇ Dock Table", "⬇ Zadokuj tabelę")
            if self._is_table_floating
            else t_bi("🗗 Undock (Floating)", "🗗 Odepnij (Floating)")
        )
        self.btn_tbl_cols.setText(t_bi("Visible Values ▾", "Widoczne wartości ▾"))
        self.btn_preset_all.setText(t_bi("All", "Wszystkie"))
        self.btn_add_preset.setText(t_bi("+ Add Preset", "+ Dodaj preset"))
        self.lbl_width_col.setText(t_bi("Width:", "Szerokość:"))
        self.btn_reset_order.setText(t_bi("Reset Order", "Reset kolejności"))
        self.btn_auto_widths.setText(t_bi("Auto-Fit Widths", "Dopasuj szerokości"))

        new_hdrs = self._localized_history_headers()
        self._history_headers = new_hdrs
        self.table.setHorizontalHeaderLabels(new_hdrs)
        for col, chk in self.tbl_col_checkboxes.items():
            chk.setText(new_hdrs[col])
        cur_wc = self.cmb_width_col.currentIndex()
        self.cmb_width_col.blockSignals(True)
        self.cmb_width_col.clear()
        col_word = t_bi("col.", "kol.")
        for col, title in enumerate(new_hdrs):
            self.cmb_width_col.addItem(f"{title} ({col_word} {col + 1})", col)
        self.cmb_width_col.setCurrentIndex(max(0, cur_wc))
        self.cmb_width_col.blockSignals(False)
        self._update_manager_header()
        self._update_history_columns_label()
        if self._floating_table_win is not None:
            self._floating_table_win.setWindowTitle(t_bi("Measurement Results Table — SekonicLAB", "Tabela wyników pomiarów — SekonicLAB"))

        # 6. Prawy panel inspektora (kategorie)
        cats = self.inspector_categories_localized()
        for idx, (_icon_k, short_lbl, full_lbl) in enumerate(cats):
            it = self.inspector_nav.item(idx)
            if it is not None:
                it.setText(short_lbl)
                it.setToolTip(full_lbl)
        cur_cat = self.inspector_nav.currentRow()
        if 0 <= cur_cat < len(cats):
            self.lbl_inspector_title.setText(cats[cur_cat][2])

        # Kategoria 1: Projekt i Metadane
        self.lbl_meta_sub.setText(t_bi("Project and luminaire properties", "Właściwości projektu i badanej oprawy"))
        self.meta_table.setHorizontalHeaderLabels([t_bi("Property", "Właściwość"), t_bi("Value", "Wartość")])
        meta_labels = [
            t_bi("Project Name", "Nazwa projektu"),
            t_bi("Luminaire Name", "Nazwa lampy"),
            t_bi("Manufacturer", "Producent"),
            t_bi("Light Source", "Źródło światła"),
            t_bi("Source Power [W]", "Moc źródła [W]"),
            t_bi("Total Power [W]", "Moc całkowita lampy [W]"),
            t_bi("Operator / Author", "Operator / Autor"),
            t_bi("Date", "Data"),
            t_bi("Notes / Optics", "Uwagi / Optyka"),
            t_bi("Project Logo", "Logo projektu"),
        ]
        for r_i, mlbl in enumerate(meta_labels):
            it = self.meta_table.item(r_i, 0)
            if it is not None:
                it.setText(mlbl)
        self.btn_choose_logo.setText(t_bi("Choose…", "Wybierz…"))
        self.btn_clear_logo.setText(t_bi("Remove", "Usuń"))
        self._refresh_logo_thumbnail()
        self.lbl_meta_info.setText(t_bi(
            "Metadata is automatically saved with the JSON project and pre-filled in Reports (PDF/HTML) and tab 6. .IES Creator.",
            "Metadane są automatycznie zapisywane z projektem JSON oraz podpowiadane w Raportach (PDF/HTML) i w zakładce 6. Kreator .IES.",
        ))

        # Kategoria 2: Karty KPI
        kpi_titles = {
            "CCT": t_bi("CCT (Color Temp.)", "CCT (Temp. barwowa)"),
            "CCI / Δuv": "CCI / Δuv (M ← 0 → G)",
            "Illuminance Ev": "Illuminance Ev",
            "Irradiance Ee": "Irradiance Ee",
            "PAR PPFD": "PAR PPFD (400–700)",
            "Melanopic EDI": "Melanopic EDI (S 026)",
            "CRI Ra / R9": "CRI Ra / R9",
            "TLCI": t_bi("TLCI (estimate)", "TLCI (szacunek)"),
            "SSIt / SSId": "SSIt / SSId",
            "TM-30 Rf/Rg": "TM-30 Rf / Rg",
            "Pik / Dom. λ": t_bi("Peak λp / Dom. λd", "Pik λp / Dom. λd"),
            "vs Wzorzec": t_bi("Comparison vs Baseline", "Porównanie vs Wzorzec"),
        }
        cur_kpi_sel = self.cmb_kpi_tile.currentData()
        self.cmb_kpi_tile.blockSignals(True)
        self.cmb_kpi_tile.clear()
        for key_id, card_w, _ in self._kpi_tiles_meta:
            ttl = kpi_titles.get(key_id, card_w.lbl_title.text())
            card_w.lbl_title.setText(ttl)
            self.cmb_kpi_tile.addItem(ttl, key_id)
        k_idx = self.cmb_kpi_tile.findData(cur_kpi_sel)
        if k_idx >= 0:
            self.cmb_kpi_tile.setCurrentIndex(k_idx)
        self.cmb_kpi_tile.blockSignals(False)
        self.chk_kpi_sync_table.setText(t_bi("Show tiles only for visible table columns", "Pokaż tylko kafelki dla widocznych kolumn tabeli"))
        self.btn_kpi_reset.setText("Reset")

        # Kategoria 3: Eksport i Import
        self.grp_sess_sum.setTitle(t_bi("Current Session Summary", "Podsumowanie bieżącej sesji"))
        sess_lbls = [
            t_bi("Measurements in session:", "Pomiary w sesji:"),
            t_bi("Visible on charts:", "Widoczne na wykresach:"),
            t_bi("Active baseline:", "Aktywny wzorzec:"),
            t_bi("Changes status:", "Status zmian:"),
            t_bi("Export folder:", "Folder eksportu:"),
        ]
        for lbl_w, txt in zip(self._sess_form_labels, sess_lbls):
            lbl_w.setText(txt)
        self.btn_choose_export_base.setText(t_bi("📁 Change Base Folder…", "📁 Zmień folder bazowy…"))
        self.grp_proj_io.setTitle(t_bi("Project / Session", "Projekt / Sesja"))
        self.btn_import.setText(t_bi("📂 Import Project / JSON (or CSV)…", "📂 Importuj projekt / dane JSON (lub CSV)…"))
        self.btn_import_csv.setText(t_bi("📥 Import CSV Measurements…", "📥 Importuj pomiary CSV…"))
        self.btn_export_json.setText(t_bi("💾 Save Project JSON (session + metadata)", "💾 Zapisz projekt JSON (sesja + metadane)"))
        self.btn_clear.setText(t_bi("🗑 Clear Session Data", "🗑 Wyczyść dane sesji"))
        self.grp_data_io.setTitle(t_bi("Measurement Data && Charts", "Dane pomiarowe i wykresy"))
        self.btn_export_csv.setText(t_bi("📊 Export CSV (GL Optics + SL_)", "📊 Eksport CSV (GL Optics + SL_)"))
        self.btn_export_csv.setToolTip(t_bi(
            "Two kinds of files: the GL Optics layout (spectrum, one measurement per file) and SL_… with all measurements and metrics",
            "Dwa rodzaje plików: układ GL Optics (widmo, jeden pomiar na plik) i SL_… ze wszystkimi pomiarami i wskaźnikami",
        ))
        self.btn_export_mmg.setText(t_bi("📈 Export MMG (GL Optics)", "📈 Eksport MMG (GL Optics)"))
        self.btn_export_mmg.setToolTip(t_bi("GL SpectroSoft measurement file", "Plik pomiarowy programu GL SpectroSoft"))
        self.btn_export_spdx.setText(t_bi("🌈 Export .SPDX (IES TM-27-14)", "🌈 Eksport .SPDX (IES TM-27-14)"))
        self.btn_export_gsheets.setText(t_bi("☁ Export to Google Sheets", "☁ Eksport do Google Sheets"))
        self.btn_export_png_cat3.setText(t_bi("🖼 Export Individual Charts PNG…", "🖼 Eksport pojedynczych wykresów PNG…"))
        self._update_session_summary_ui()

        # Kategoria 4: Raporty
        if hasattr(self, "report_widget"):
            self.report_widget.retranslate_ui()

        # Kategoria 5: Setup
        self.grp_setup_lang.setTitle("Language / Język")
        self.lbl_setup_lang.setText(t_bi("Application language:", "Język programu:"))
        self.grp_setup_source.setTitle(t_bi("Measurement Source Selection", "Wybór źródła pomiaru"))

        cur_src_key = self.cmb_source.currentData() or "usb"
        self.cmb_source.blockSignals(True)
        self.cmb_source.clear()
        for key, label in self.adapter.mode_labels():
            self.cmb_source.addItem(label, key)
        s_idx = self.cmb_source.findData(cur_src_key)
        self.cmb_source.setCurrentIndex(s_idx if s_idx >= 0 else 0)
        self.cmb_source.blockSignals(False)

        if hasattr(self, "grp_setup_gl_wifi"):
            self.grp_setup_gl_wifi.setTitle("GL SPECTIS 1.0 Touch + Flicker (Wi-Fi)")
            self.lbl_gl_desc.setText(
                t_bi(
                    "Connect GL SPECTIS 1.0 Touch + Flicker over local Wi-Fi (enter IP & TCP port, or click Scan Wi-Fi for private LAN discovery). Note: device protocol uses unencrypted local TCP/HTTP — use on a trusted LAN or meter hotspot.",
                    "Połączenie Wi-Fi z GL SPECTIS 1.0 Touch + Flicker (wpisz IP i port TCP lub kliknij Skanuj Wi-Fi w prywatnej sieci LAN). Uwaga: protokół urządzenia używa nieszyfrowanego lokalnego TCP/HTTP — korzystaj w zaufanej sieci lub hotspocie miernika.",
                )
            )
            self.lbl_gl_ip_k.setText(t_bi("IP Address:", "Adres IP:"))
            self.lbl_gl_port_k.setText(t_bi("TCP Port:", "Port TCP:"))
            self.lbl_gl_timeout_k.setText(t_bi("Limit:", "Limit:"))
            self.lbl_gl_found_k.setText(t_bi("Found:", "Wykryte:"))
            if self._gl_scan_worker is None or not self._gl_scan_worker.isRunning():
                self.btn_gl_scan.setText(t_bi("🔍 Scan Wi-Fi", "🔍 Skanuj Wi-Fi"))
            self.btn_gl_test.setText("Test Wi-Fi")
            self.btn_gl_use.setText(t_bi("Use Wi-Fi", "Użyj Wi-Fi"))
            self.grp_setup_gl_usb.setTitle(t_bi("GL Optics — USB Connection", "GL Optics — połączenie USB"))
            self.lbl_gl_usb_desc.setText(t_bi(
                "Connect the meter with a USB cable. Windows needs the Android USB Driver from the GL SPECTROSOFT installer. "
                "If GL SPECTROSOFT PRO is running, SekonicLAB measures through it.",
                "Podłącz miernik kablem USB. Windows potrzebuje sterownika Android USB Driver z instalatora GL SPECTROSOFT. "
                "Gdy działa GL SPECTROSOFT PRO, SekonicLAB mierzy przez niego.",
            ))
            self.btn_gl_usb_test.setText("Test USB")
            self._refresh_gl_usb_ui()

        self.grp_setup_drv.setTitle(t_bi("USB Driver Manager (Sekonic C-800)", "Manager sterowników USB (Sekonic C-800)"))
        self.lbl_setup_drv_desc.setText(
            t_bi(
                "Internal USB driver manager for Sekonic C-800. To use SekonicLAB, replace the driver using the Replace button. "
                "If you need to use the original Sekonic software, click Restore. To test the connection, click the Test USB button.",
                "Wewnętrzny manager sterowników USB dla Sekonic C-800. Aby korzystać z SekonicLAB należy podmienić sterownik za pomocą przycisku Podmień. "
                "W przypadku potrzeby korzystania z orginalnego oprogramowania Sekonic naciśnij przywróć. Aby przeprowadzić test poprawności połączenia naciśnij przycisk Test USB",
            )
        )
        self.lbl_setup_drv_dev_k.setText(t_bi("USB Device:", "Urządzenie USB:"))
        self.lbl_setup_drv_cur_k.setText(t_bi("Active Driver:", "Aktywny sterownik:"))
        self.lbl_setup_drv_bak_k.setText(t_bi("Original Backup:", "Kopia oryginału:"))
        self.btn_drv_install.setText(t_bi("Replace", "Podmień"))
        self.btn_drv_restore.setText(t_bi("Restore", "Przywróć"))
        self.btn_test_usb.setText("Test USB")
        self.grp_setup_upd.setTitle(t_bi("Software Update", "Aktualizacja programu"))
        self.lbl_setup_ver.setText(t_bi(f"Installed version: <b>{APP_DISPLAY_NAME}</b>", f"Zainstalowana wersja: <b>{APP_DISPLAY_NAME}</b>"))
        if not self.btn_online_update.text().startswith("Update v"):
            self.btn_online_update.setText("Update")
        self._refresh_setup_driver_status()

        self._fit_inspector_width()

        # Odświeżenie bieżących wykresów / paska stanu
        if self.current_result is not None:
            self._display_measurement(self.current_result, immediate=True)
        else:
            self._draw_empty_charts()
            self.lbl_band_summary.setText(t_bi("Bands: B:—% G:—% R:—% FR:—%", "Pasma: B:—% G:—% R:—% FR:—%"))
            self.status_bar.showMessage(t_bi(
                "Ready. Open Setup -> Test USB to verify Sekonic C-800, or press Space to take a measurement.",
                "Gotowy. Otwórz Setup -> Test USB, aby zweryfikować Sekonic C-800, lub naciśnij Spację aby wykonać pomiar.",
            ))

    def _update_session_summary_ui(self):
        if not hasattr(self, "lbl_sess_total"):
            return
        total = len(self.measurements)
        vis = sum(1 for m in self.measurements if m.visible)
        self.lbl_sess_total.setText(str(total))
        self.lbl_sess_vis.setText(f"{vis} / {total}")
        if self.baseline_result is not None:
            self.lbl_sess_base.setText(f"{self.baseline_result.name} ({self.baseline_result.cct:.0f} K)")
        else:
            self.lbl_sess_base.setText(t_bi("None", "Brak"))
        if self._dirty_data:
            self.lbl_sess_dirty.setText(t_bi("● Unsaved changes", "● Niezapisane zmiany"))
            self.lbl_sess_dirty.setStyleSheet(f"color: {GEMINI_AMBER}; font-weight: 700;")
        else:
            self.lbl_sess_dirty.setText(t_bi("✔ Saved / no changes", "✔ Zapisane / brak zmian"))
            self.lbl_sess_dirty.setStyleSheet(f"color: {GEMINI_GREEN}; font-weight: 600;")
        if hasattr(self, "lbl_export_proj_dir"):
            proj_dir = self._get_project_export_dir(create=False)
            self.lbl_export_proj_dir.setText(_breakable_path(proj_dir))
            self.lbl_export_proj_dir.setToolTip(str(proj_dir))

    def _build_qa_and_burnin_tab(self) -> QWidget:
        widget = QWidget()
        layout = QHBoxLayout(widget)

        self.grp_qa_left = QGroupBox("LED Tolerance Criteria (QA Pass/Fail)")
        left_box = self.grp_qa_left
        left_lay = QVBoxLayout(left_box)

        self.chk_qa_enabled = QCheckBox("Aktywuj ocenę PASS / FAIL dla pomiarów")
        self.chk_qa_enabled.setChecked(True)
        self.chk_qa_enabled.toggled.connect(self._recalculate_all_qa)
        left_lay.addWidget(self.chk_qa_enabled)

        form = QFormLayout()
        self.spin_qa_cct = QDoubleSpinBox()
        self.spin_qa_cct.setRange(1800, 20000)
        self.spin_qa_cct.setValue(5600.0)
        self.spin_qa_cct.valueChanged.connect(self._recalculate_all_qa)

        self.spin_qa_cct_tol = QDoubleSpinBox()
        self.spin_qa_cct_tol.setRange(10, 5000)
        self.spin_qa_cct_tol.setValue(200.0)
        self.spin_qa_cct_tol.valueChanged.connect(self._recalculate_all_qa)

        self.spin_qa_duv_max = QDoubleSpinBox()
        self.spin_qa_duv_max.setRange(0.0001, 0.0500)
        self.spin_qa_duv_max.setDecimals(4)
        self.spin_qa_duv_max.setSingleStep(0.0005)
        self.spin_qa_duv_max.setValue(0.0030)
        self.spin_qa_duv_max.valueChanged.connect(self._recalculate_all_qa)

        self.spin_qa_ra_min = QDoubleSpinBox()
        self.spin_qa_ra_min.setRange(0, 100)
        self.spin_qa_ra_min.setValue(90.0)
        self.spin_qa_ra_min.valueChanged.connect(self._recalculate_all_qa)

        self.spin_qa_r9_min = QDoubleSpinBox()
        self.spin_qa_r9_min.setRange(-100, 100)
        self.spin_qa_r9_min.setValue(80.0)
        self.spin_qa_r9_min.valueChanged.connect(self._recalculate_all_qa)

        self.spin_qa_tlci_min = QDoubleSpinBox()
        self.spin_qa_tlci_min.setRange(0, 100)
        self.spin_qa_tlci_min.setSpecialValueText("off")
        self.spin_qa_tlci_min.setValue(0.0)
        self.spin_qa_tlci_min.setToolTip(t_bi(
            "TLCI here is an estimate from Ra, R9 and Duv. 0 = not used for PASS / FAIL.",
            "TLCI jest tu szacunkiem z Ra, R9 i Δuv. 0 = nie wpływa na PASS / FAIL.",
        ))
        self.spin_qa_tlci_min.valueChanged.connect(self._recalculate_all_qa)

        self.spin_qa_lux_min = QDoubleSpinBox()
        self.spin_qa_lux_min.setRange(0, 1000000)
        self.spin_qa_lux_min.setValue(100.0)
        self.spin_qa_lux_min.valueChanged.connect(self._recalculate_all_qa)

        self._qa_form_labels = [
            QLabel("Target CCT [K]:"),
            QLabel("Tolerance ±ΔCCT [K]:"),
            QLabel("Max |Δuv|:"),
            QLabel("Min CRI Ra:"),
            QLabel("Min R9 (red):"),
            QLabel("Min TLCI:"),
            QLabel("Min Illuminance [lx]:"),
        ]
        for lbl_w, fld_w in zip(
            self._qa_form_labels,
            (self.spin_qa_cct, self.spin_qa_cct_tol, self.spin_qa_duv_max, self.spin_qa_ra_min, self.spin_qa_r9_min, self.spin_qa_tlci_min, self.spin_qa_lux_min),
        ):
            form.addRow(lbl_w, fld_w)
        left_lay.addLayout(form)

        self.lbl_qa_banner = QLabel("OCZEKIWANIE NA POMIAR")
        self.lbl_qa_banner.setAlignment(Qt.AlignCenter)
        self.lbl_qa_banner.setWordWrap(True)
        self.lbl_qa_banner.setStyleSheet(
            "background-color: #282A2C; color: #8E918F; font-size: 16px; "
            "font-weight: 700; padding: 12px; border-radius: 8px; border: 1px solid #3C4043;"
        )
        left_lay.addWidget(self.lbl_qa_banner)

        self.lbl_qa_details = QLabel("")
        self.lbl_qa_details.setWordWrap(True)
        self.lbl_qa_details.setStyleSheet("color: #C4C7C5; font-size: 11px;")
        left_lay.addWidget(self.lbl_qa_details)
        left_lay.addStretch()

        self.grp_qa_right = QGroupBox("Temporal Stability Analysis (Burn-in: Min / Max / Mean / σ / Drift)")
        right_box = self.grp_qa_right
        right_lay = QVBoxLayout(right_box)

        self.lbl_series_stats = QLabel(
            "Statystyki serii: wykonaj min. 2 pomiary, aby obliczyć dryf CCT, Δuv i spadki strumienia."
        )
        self.lbl_series_stats.setStyleSheet("color: #C4C7C5; font-weight: 600;")
        self.lbl_series_stats.setWordWrap(True)
        right_lay.addWidget(self.lbl_series_stats)

        self.fig_trend = Figure(figsize=(8, 4), dpi=100, facecolor="#131314")
        self.fig_trend.margins_px = (76, 14, 12, 48, 0, 12)
        self.canvas_trend = FigureCanvas(self.fig_trend)
        right_lay.addWidget(self.canvas_trend)

        left_qa_scroll = QScrollArea()
        left_qa_scroll.setWidgetResizable(True)
        left_qa_scroll.setFrameShape(QFrame.NoFrame)
        left_qa_scroll.setMinimumWidth(210)
        left_qa_scroll.setWidget(left_box)
        right_box.setMinimumWidth(260)

        self.qa_h_splitter = QSplitter(Qt.Horizontal)
        self.qa_h_splitter.setChildrenCollapsible(False)
        self.qa_h_splitter.setHandleWidth(6)
        self.qa_h_splitter.addWidget(left_qa_scroll)
        self.qa_h_splitter.addWidget(right_box)
        self.qa_h_splitter.setStretchFactor(0, 1)
        self.qa_h_splitter.setStretchFactor(1, 3)
        self.qa_h_splitter.setSizes([300, 680])
        layout.addWidget(self.qa_h_splitter)
        return widget

    def _build_ies_creator_tab(self) -> QWidget:
        widget = QWidget()
        layout = QHBoxLayout(widget)
        layout.setSpacing(8)

        left_scroll = QScrollArea()
        left_scroll.setWidgetResizable(True)
        left_scroll.setFrameShape(QFrame.NoFrame)
        left_container = QWidget()
        left_lay = QVBoxLayout(left_container)
        left_lay.setContentsMargins(2, 2, 6, 2)

        self.grp_ies_meta = QGroupBox("1. Luminaire Metadata (IESNA LM-63-2002)")
        grp_meta = self.grp_ies_meta
        f_meta = QFormLayout(grp_meta)
        f_meta.setRowWrapPolicy(QFormLayout.WrapLongRows)
        self.ed_ies_manufac = QLineEdit("Custom Lighting")
        self.ed_ies_lumcat = QLineEdit("SPOT-LED-300W")
        self.ed_ies_luminaire = QLineEdit("LED Stage & Studio Luminaire")
        self.ed_ies_lamp = QLineEdit("High-CRI COB LED 5600K")
        self.spin_ies_watts = QDoubleSpinBox()
        self.spin_ies_watts.setRange(1.0, 50000.0)
        self.spin_ies_watts.setValue(250.0)

        self.spin_ies_w = QDoubleSpinBox()
        self.spin_ies_w.setRange(0.01, 20.0)
        self.spin_ies_w.setDecimals(3)
        self.spin_ies_w.setValue(0.250)

        self.spin_ies_l = QDoubleSpinBox()
        self.spin_ies_l.setRange(0.01, 20.0)
        self.spin_ies_l.setDecimals(3)
        self.spin_ies_l.setValue(0.250)

        self.spin_ies_h = QDoubleSpinBox()
        self.spin_ies_h.setRange(0.0, 20.0)
        self.spin_ies_h.setDecimals(3)
        self.spin_ies_h.setValue(0.050)

        self._ies_meta_labels = [
            QLabel("Manufacturer [MANUFAC]:"),
            QLabel("Catalog No. [LUMCAT]:"),
            QLabel("Luminaire [LUMINAIRE]:"),
            QLabel("Lamp [LAMP]:"),
            QLabel("Input Power [W]:"),
            QLabel("Luminous Width [m]:"),
            QLabel("Luminous Length [m]:"),
            QLabel("Luminous Height [m]:"),
        ]
        for lbl_w, fld_w in zip(
            self._ies_meta_labels,
            (self.ed_ies_manufac, self.ed_ies_lumcat, self.ed_ies_luminaire, self.ed_ies_lamp, self.spin_ies_watts, self.spin_ies_w, self.spin_ies_l, self.spin_ies_h),
        ):
            f_meta.addRow(lbl_w, fld_w)
        left_lay.addWidget(grp_meta)

        self.grp_ies_geom = QGroupBox("2. Measurement Geometry && Beam Model")
        grp_geom = self.grp_ies_geom
        f_geom = QFormLayout(grp_geom)
        f_geom.setRowWrapPolicy(QFormLayout.WrapLongRows)

        self.spin_ies_dist = QDoubleSpinBox()
        self.spin_ies_dist.setRange(0.1, 100.0)
        self.spin_ies_dist.setDecimals(2)
        self.spin_ies_dist.setValue(2.00)
        self.spin_ies_dist.setToolTip("Odległość sensora Sekonic C-800 od oprawy: I [cd] = E [lx] * d^2")

        self.cmb_ies_sym = QComboBox()
        self.cmb_ies_sym.addItems(
            [
                "Symetria obrotowa (C = 0°)",
                "4 płaszczyzny (C = 0°, 90°, 180°, 270°)",
                "Pełna siatka (C = 0°..360° co 30°)",
            ]
        )
        self.cmb_ies_sym.currentIndexChanged.connect(
            lambda: self._rebuild_ies_grid_and_recalculate(synthesize=True)
        )

        self.cmb_ies_vstep = QComboBox()
        self.cmb_ies_vstep.addItems([
            "Auto: gęsto przy osi, dalej γ = 5°",
            "Krok pionowy γ = 5° (0°..90°)",
            "Krok pionowy γ = 10° (0°..90°)",
            "Pełna kula γ = 10° (0°..180°)",
        ])
        self.cmb_ies_vstep.currentIndexChanged.connect(
            lambda: self._rebuild_ies_grid_and_recalculate(synthesize=True)
        )

        self.spin_ies_e0 = QDoubleSpinBox()
        self.spin_ies_e0.setRange(1.0, 2000000.0)
        self.spin_ies_e0.setValue(12500.0)

        self.spin_ies_beam = QDoubleSpinBox()
        self.spin_ies_beam.setRange(2.0, 170.0)
        self.spin_ies_beam.setValue(24.0)

        self.spin_ies_field = QDoubleSpinBox()
        self.spin_ies_field.setRange(4.0, 178.0)
        self.spin_ies_field.setValue(42.0)

        self.spin_ies_target_lm = QDoubleSpinBox()
        self.spin_ies_target_lm.setRange(0.0, 2000000.0)
        self.spin_ies_target_lm.setValue(0.0)
        self.spin_ies_target_lm.setToolTip("0 = użyj strumienia wycałkowanego ze światłości; >0 = przeskaluj plik .IES do zadanych lumenów")

        self._ies_geom_labels = [
            QLabel("Measurement Distance d [m]:"),
            QLabel("C-Plane Symmetry:"),
            QLabel("Vertical Angles Grid γ:"),
            QLabel("On-Axis E0 [lx] (for model):"),
            QLabel("Beam Angle 50% [°]:"),
            QLabel("Field Angle 10% [°]:"),
            QLabel("Scale Luminous Flux [lm] (0=auto):"),
        ]
        for lbl_w, fld_w in zip(
            self._ies_geom_labels,
            (self.spin_ies_dist, self.cmb_ies_sym, self.cmb_ies_vstep, self.spin_ies_e0, self.spin_ies_beam, self.spin_ies_field, self.spin_ies_target_lm),
        ):
            f_geom.addRow(lbl_w, fld_w)
        left_lay.addWidget(grp_geom)

        self.btn_pull_c800 = QPushButton("↓ Pull E0, CCT && CRI from last measurement")
        self.btn_pull_c800.clicked.connect(self._ies_import_from_last_measurement)

        self.btn_synth_ies = QPushButton("⚙ Synthesize beam profile from E0 + Beam/Field")
        self.btn_synth_ies.clicked.connect(lambda: self._rebuild_ies_grid_and_recalculate(synthesize=True))

        self.btn_gonio_step = QPushButton("📡 Measure selected angle with C-800 (I = E·d²)")
        self.btn_gonio_step.setObjectName("PrimaryBtn")
        self.btn_gonio_step.clicked.connect(self._ies_measure_selected_angle_with_c800)

        self.btn_save_ies = QPushButton("💾 Save .IES File (IESNA LM-63-2002)")
        self.btn_save_ies.setObjectName("StartSeriesBtn")
        self.btn_save_ies.clicked.connect(self.export_ies_file)

        left_lay.addWidget(self.btn_pull_c800)
        left_lay.addWidget(self.btn_synth_ies)
        left_lay.addWidget(self.btn_gonio_step)
        left_lay.addWidget(self.btn_save_ies)
        left_lay.addStretch()
        left_scroll.setWidget(left_container)

        self.grp_ies_mid = QGroupBox("3. Candela Matrix I(C, γ) [cd]")
        mid_box = self.grp_ies_mid
        mid_lay = QVBoxLayout(mid_box)
        self.lbl_ies_mid_hint = QLabel("Click a cell to measure that angle with the C-800.")
        self.lbl_ies_mid_hint.setWordWrap(True)
        self.lbl_ies_mid_hint.setStyleSheet("color: #8E918F;")
        mid_lay.addWidget(self.lbl_ies_mid_hint)
        self.table_ies = QTableWidget(0, 0)
        self.table_ies.setAlternatingRowColors(True)
        self.table_ies.itemChanged.connect(self._on_ies_table_edited)
        ies_hdr = self.table_ies.horizontalHeader()
        ies_hdr.setSectionResizeMode(QHeaderView.Interactive)
        ies_hdr.setMinimumSectionSize(44)
        ies_hdr.setDefaultSectionSize(76)
        ies_hdr.setStretchLastSection(False)
        ies_hdr.setContextMenuPolicy(Qt.CustomContextMenu)
        ies_hdr.customContextMenuRequested.connect(self._show_ies_table_header_menu)
        mid_lay.addWidget(self.table_ies)

        self.grp_ies_right = QGroupBox("4. Polar Candela Diagram")
        right_box = self.grp_ies_right
        right_lay = QVBoxLayout(right_box)
        self.lbl_ies_summary = QLabel("Peak: — cd | Strumień: — lm | Beam: —° | Field: —°")
        self.lbl_ies_summary.setStyleSheet("color: #C4C7C5; font-weight: 700;")
        self.lbl_ies_summary.setWordWrap(True)
        right_lay.addWidget(self.lbl_ies_summary)

        self.fig_ies = Figure(figsize=(5, 4.5), dpi=100, facecolor="#131314")
        self.fig_ies.margins_px = (34, 34, 44, 30, 0, 0)
        self.canvas_ies = FigureCanvas(self.fig_ies)
        right_lay.addWidget(self.canvas_ies)

        left_scroll.setMinimumWidth(210)
        mid_box.setMinimumWidth(170)
        right_box.setMinimumWidth(220)

        self.ies_h_splitter = QSplitter(Qt.Horizontal)
        self.ies_h_splitter.setChildrenCollapsible(False)
        self.ies_h_splitter.setHandleWidth(6)
        self.ies_h_splitter.addWidget(left_scroll)
        self.ies_h_splitter.addWidget(mid_box)
        self.ies_h_splitter.addWidget(right_box)
        self.ies_h_splitter.setStretchFactor(0, 3)
        self.ies_h_splitter.setStretchFactor(1, 3)
        self.ies_h_splitter.setStretchFactor(2, 4)
        self.ies_h_splitter.setSizes([310, 290, 380])
        layout.addWidget(self.ies_h_splitter)
        return widget

    def _show_ies_table_header_menu(self, pos):
        menu = QMenu(self)
        act_fit = QAction(t_bi("Auto-fit column widths", "Dopasuj szerokości kolumn"), self)
        act_fit.triggered.connect(lambda: self.table_ies.resizeColumnsToContents())
        act_reset = QAction(t_bi("Reset column widths (76 px)", "Resetuj szerokości kolumn (76 px)"), self)
        act_reset.triggered.connect(
            lambda: [self.table_ies.setColumnWidth(c, 76) for c in range(self.table_ies.columnCount())]
        )
        menu.addAction(act_fit)
        menu.addAction(act_reset)
        menu.exec(self.table_ies.horizontalHeader().mapToGlobal(pos))

    def capture_dark_calibration(self):
        if self._meter_busy():
            self.status_bar.showMessage(t_bi("Measurement in progress — try again in a moment.", "Trwa pomiar — spróbuj za chwilę."))
            return
        if self.dark_spd is not None:
            box = QMessageBox(self)
            box.setIcon(QMessageBox.Question)
            box.setWindowTitle(t_bi("Dark calibration", "Kalibracja Dark"))
            box.setText(t_bi(
                "Dark background is active and is subtracted from every measurement.",
                "Tło Dark jest aktywne i jest odejmowane od każdego pomiaru.",
            ))
            btn_again = box.addButton(t_bi("Measure again", "Zmierz ponownie"), QMessageBox.AcceptRole)
            btn_off = box.addButton(t_bi("Turn off", "Wyłącz"), QMessageBox.DestructiveRole)
            btn_cancel = box.addButton(t_bi("Cancel", "Anuluj"), QMessageBox.RejectRole)
            box.setDefaultButton(btn_cancel)
            box.exec()
            clicked = box.clickedButton()
            if clicked == btn_off:
                self._clear_dark(t_bi("Dark background turned off.", "Wyłączono odejmowanie tła Dark."))
                return
            if clicked != btn_again:
                return

        mode = self.cmb_source.currentData() or self.cmb_source.currentText()
        self.status_bar.showMessage(t_bi("Measuring dark background…", "Pomiar tła Dark…"))
        self._run_background(
            lambda: self._measure_dark(mode),
            lambda res: self._on_dark_ready(mode, *res),
            self._on_dark_failed,
            busy_widgets=(self.btn_dark_cal, self.btn_measure_single, self.btn_start_series, self.btn_test_usb, self.cmb_source),
        )

    def _measure_dark(self, mode: str) -> Tuple[np.ndarray, str]:
        """Pomiar tła (wywoływany poza wątkiem okna)."""
        wls, spd, dark_lux, note = self.adapter.measure(mode, allow_under=True)
        dark_1nm = np.maximum(np.interp(WAVELENGTHS, wls, spd, left=0.0, right=0.0), 0.0)
        if dark_lux is not None and math.isfinite(dark_lux) and dark_lux > 0 and float(np.max(dark_1nm)) > 0:
            sd_d = colour.SpectralDistribution(dict(zip(WAVELENGTHS, dark_1nm)), name="dark_tmp")
            lux_d = float(colour.sd_to_XYZ(sd_d, cmfs=self.engine.cmfs, k=683.002)[1])
            if math.isfinite(lux_d) and lux_d > 0:
                dark_1nm = dark_1nm * (dark_lux / lux_d)
        return dark_1nm, note

    def _on_dark_ready(self, mode: str, dark_1nm: np.ndarray, note: str):
        extra = f" ({note})" if note else ""
        if not np.any(dark_1nm > 0):
            self._clear_dark(t_bi(
                f"Background is zero{extra} — there is nothing to subtract.",
                f"Tło jest zerowe{extra} — nie ma czego odejmować.",
            ))
            return
        self.dark_spd = dark_1nm
        self._dark_source = mode
        self.btn_dark_cal.setText("Dark ✓")
        self.btn_dark_cal.setStyleSheet("background-color: #3C4043; border-color: #8E918F; color: #FFFFFF;")
        self.status_bar.showMessage(t_bi(
            f"Dark background saved{extra}. It will be subtracted from the next measurements.",
            f"Zapisano kalibrację Dark/Zero{extra}. Sygnał tła będzie odejmowany od kolejnych pomiarów.",
        ))

    def _on_dark_failed(self, err: str):
        self.status_bar.showMessage(t_bi("Dark background was not measured.", "Nie zmierzono tła Dark."))
        QMessageBox.warning(
            self,
            t_bi("Dark calibration", "Kalibracja Dark"),
            t_bi(f"Could not measure the background: {err}", f"Nie udało się pobrać tła: {err}"),
        )

    def _clear_dark(self, message: str = ""):
        self.dark_spd = None
        self._dark_source = ""
        self.btn_dark_cal.setText("Dark / Zero")
        self.btn_dark_cal.setStyleSheet("")
        if message:
            self.status_bar.showMessage(message)

    def _on_source_changed(self, *_args):
        self._update_source_panels()
        mode = self.cmb_source.currentData() or self.cmb_source.currentText()
        if self.dark_spd is not None and mode != self._dark_source:
            self._clear_dark(t_bi(
                "Source changed — dark background turned off. Measure it again for this source.",
                "Zmieniono źródło — wyłączono tło Dark. Zmierz je ponownie dla tego źródła.",
            ))

    def _update_baseline_button_ui(self):
        if self.baseline_result is None:
            self.btn_set_baseline.setText(t_bi("Set Baseline", "Ustaw Wzorzec"))
            self.btn_set_baseline.setToolTip(t_bi(
                "Save current measurement as reference spectrum for ΔCCT / Δu'v' / ΔE00 / SSI analysis",
                "Zapisz bieżący pomiar jako widmo odniesienia do analizy ΔCCT / Δu'v' / ΔE00 / SSI",
            ))
            self.btn_set_baseline.setStyleSheet("")
        else:
            short = self.baseline_result.name
            if len(short) > 16:
                short = short[:15] + "…"
            self.btn_set_baseline.setText(t_bi(f"Baseline: {short}", f"Wzorzec: {short}"))
            self.btn_set_baseline.setToolTip(
                f"Aktywny wzorzec Baseline: {self.baseline_result.name} ({self.baseline_result.cct:.0f} K)"
            )
            self.btn_set_baseline.setStyleSheet(
                "background-color: #524A33; border-color: #B8A35A; color: #FFFFFF;"
            )

    def set_current_as_baseline(self):
        if self.current_result is None:
            QMessageBox.information(self, "Wzorzec (Baseline)", "Najpierw wykonaj dowolny pomiar.")
            return
        self.baseline_result = self.current_result
        self._update_baseline_button_ui()
        self._refresh_baseline_columns()
        self._update_session_summary_ui()
        self._display_measurement(self.current_result, immediate=True)
        self.status_bar.showMessage(
            f"Ustawiono '{self.baseline_result.name}' ({self.baseline_result.cct:.0f} K) jako wzorzec odniesienia."
        )

    @staticmethod
    def _qa_color(res: MeasurementResult) -> QColor:
        return QColor({True: "#81C995", False: "#F28B82"}.get(res.qa_pass, "#8E918F"))

    def _evaluate_qa(self, res: MeasurementResult) -> Tuple[Optional[bool], str]:
        """Zwraca (True/False, powody) albo (None, opis), gdy kontrola QA jest wyłączona."""
        if not self.chk_qa_enabled.isChecked():
            return None, t_bi("QA disabled", "QA wyłączone")
        reasons: List[str] = []
        target_cct = float(self.spin_qa_cct.value())
        tol_cct = float(self.spin_qa_cct_tol.value())
        max_duv = float(self.spin_qa_duv_max.value())
        min_ra = float(self.spin_qa_ra_min.value())
        min_r9 = float(self.spin_qa_r9_min.value())
        min_tlci = float(self.spin_qa_tlci_min.value())
        min_lux = float(self.spin_qa_lux_min.value())

        if abs(res.cct - target_cct) > tol_cct:
            reasons.append(f"CCT {res.cct:.0f}K poza {target_cct:.0f}±{tol_cct:.0f}K")
        if abs(res.duv) > max_duv:
            reasons.append(f"|Δuv| {abs(res.duv):.4f} > {max_duv:.4f}")
        skipped: List[str] = []
        if res.ra is None:
            skipped.append("Ra (N/D)")
        elif res.ra < min_ra:
            reasons.append(f"Ra {res.ra:.1f} < {min_ra:.1f}")
        if 9 not in res.cri_samples:
            skipped.append("R9 (N/D)")
        else:
            r9 = res.cri_samples[9]
            if r9 < min_r9:
                reasons.append(f"R9 {r9:.1f} < {min_r9:.1f}")
        # TLCI jest szacunkiem, więc kryterium działa dopiero po ustawieniu progu powyżej 0
        if min_tlci > 0:
            if res.tlci is None:
                skipped.append("TLCI (N/D)")
            elif res.tlci < min_tlci:
                reasons.append(f"TLCI (szac.) {res.tlci:.1f} < {min_tlci:.1f}")
        if res.lux < min_lux:
            reasons.append(f"Lux {_fmt_lux(res.lux)} < {min_lux:.1f}")

        passed = len(reasons) == 0
        skip_suffix = f" [pominięto: {', '.join(skipped)}]" if skipped else ""
        if passed:
            return True, f"Wszystkie dostępne kryteria spełnione{skip_suffix}"
        return False, f"{'; '.join(reasons)}{skip_suffix}"


    def _recalculate_all_qa(self):
        for row_idx, m in enumerate(self.measurements):
            passed, reasons = self._evaluate_qa(m)
            m.qa_pass = passed
            m.qa_reasons = reasons
            item = self.table.item(row_idx, self.COL_QA)
            if item is not None:
                item.setText(qa_label(m, "—"))
                item.setForeground(self._qa_color(m))
        if self.current_result is not None:
            self._update_qa_banner(self.current_result)
            self._refresh_current_plots(tabs={1}, force=True)

    def _update_qa_banner(self, res: MeasurementResult):
        passed, reasons = self._evaluate_qa(res)
        res.qa_pass = passed
        res.qa_reasons = reasons
        if not self.chk_qa_enabled.isChecked():
            self.lbl_qa_banner.setText(t_bi("QA CHECK DISABLED", "KONTROLA QA WYŁĄCZONA"))
            self.lbl_qa_banner.setStyleSheet(
                "background-color: #282A2C; color: #8E918F; font-size: 15px; "
                "font-weight: 700; padding: 12px; border-radius: 8px;"
            )
            self.lbl_qa_details.setText("")
            return

        if passed:
            self.lbl_qa_banner.setText(t_bi(f"✔ PASS — {res.name} IN SPEC", f"✔ PASS — {res.name} ZGODNY"))
            self.lbl_qa_banner.setStyleSheet(
                "background-color: #1D3024; color: #81C995; font-size: 16px; "
                "font-weight: 700; padding: 12px; border-radius: 8px; border: 2px solid #81C995;"
            )
        else:
            self.lbl_qa_banner.setText(t_bi(f"✖ FAIL — {res.name} OUT OF SPEC", f"✖ FAIL — {res.name} POZA TOLERANCJĄ"))
            self.lbl_qa_banner.setStyleSheet(
                "background-color: #362022; color: #F28B82; font-size: 16px; "
                "font-weight: 700; padding: 12px; border-radius: 8px; border: 2px solid #F28B82;"
            )
        self.lbl_qa_details.setText(reasons)

    def _show_plain(self, icon: QMessageBox.Icon, title: str, text: str):
        """Komunikat z treścią z urządzenia lub sieci: zawsze zwykły tekst, nigdy HTML."""
        box = QMessageBox(icon, title, text, QMessageBox.Ok, self)
        box.setTextFormat(Qt.PlainText)
        box.exec()

    def _run_background(self, fn, on_done, on_failed, busy_widgets: Tuple[QWidget, ...] = ()) -> BackgroundTask:
        """Uruchamia `fn` poza wątkiem okna. Przyciski z `busy_widgets` są w tym czasie nieaktywne."""
        was_enabled = [(w, w.isEnabled()) for w in busy_widgets]
        for w in busy_widgets:
            w.setEnabled(False)
        task = BackgroundTask(fn, self)
        self._background_tasks.append(task)

        def _release():
            for w, state in was_enabled:
                w.setEnabled(state)
            was_enabled.clear()

        def _done(result):
            _release()
            on_done(result)

        def _failed(err):
            _release()
            on_failed(err)

        def _finished():
            if task in self._background_tasks:
                self._background_tasks.remove(task)
            task.deleteLater()

        task.done.connect(_done, Qt.QueuedConnection)
        task.failed.connect(_failed, Qt.QueuedConnection)
        task.finished.connect(_finished, Qt.QueuedConnection)
        task.start()
        return task

    def _meter_busy(self) -> bool:
        return self.series_running or (self.worker is not None and self.worker.isRunning())

    def on_test_usb(self):
        if self._meter_busy():
            self.status_bar.showMessage(t_bi("Measurement in progress — try again in a moment.", "Trwa pomiar — spróbuj za chwilę."))
            return
        self.status_bar.showMessage(t_bi("Testing USB connection…", "Sprawdzanie połączenia USB…"))
        self._run_background(
            self.adapter.test_usb_device,
            lambda res: self._on_test_usb_done(*res),
            lambda err: self._on_test_usb_done(False, err),
            busy_widgets=(self.btn_test_usb, self.btn_measure_single, self.btn_start_series, self.btn_dark_cal),
        )

    def _on_test_usb_done(self, ok: bool, msg: str):
        self._setup_drv_log(msg.splitlines()[0] if msg else ("OK" if ok else "Error"))
        if ok:
            self._show_plain(QMessageBox.Information, t_bi("Sekonic C-800 — USB Connection", "Sekonic C-800 — Połączenie USB"), msg)
            self.status_bar.showMessage(t_bi("USB connection with Sekonic C-800 active.", "Połączenie USB z Sekonic C-800 aktywne."))
        else:
            self._show_plain(QMessageBox.Warning, t_bi("Sekonic C-800 — USB Diagnostics", "Sekonic C-800 — Diagnostyka USB"), msg)
            self.status_bar.showMessage(t_bi("No USB connection with meter.", "Brak połączenia USB z miernikiem."))

    def open_driver_manager(self):
        dlg = DriverManagerDialog(self, self)
        dlg.exec()

    def open_online_updater(self):
        dlg = OnlineUpdateDialog(self, self)
        dlg.exec()

    def _check_updates_silently(self):
        cfg = OnlineUpdater.load_config()
        url = str(cfg.get("manifest_url") or "").strip()
        if not (cfg.get("auto_check_on_startup") and url):
            return
        self._startup_update_worker = UpdateCheckWorker(url)
        self._startup_update_worker.checked.connect(self._on_silent_update_checked)
        self._startup_update_worker.start()

    def _on_silent_update_checked(self, manifest: dict):
        remote_ver = str(manifest.get("version") or "").strip()
        if remote_ver and OnlineUpdater.is_newer(remote_ver, APP_VERSION):
            self.btn_online_update.setText(f"Update v{remote_ver}!")
            self.btn_online_update.setStyleSheet(
                f"background-color: {GEMINI_GREEN_BTN}; border-color: {GEMINI_GREEN}; color: #FFFFFF;"
            )
            self.status_bar.showMessage(
                f"Dostępna nowa wersja SekonicLAB v{remote_ver} — kliknij 'Update', aby pobrać."
            )

    def _alloc_measurement_id(self) -> int:
        idx = self._next_measurement_id
        self._next_measurement_id += 1
        return idx

    def _compose_measurement_name(self, index: int, is_series: bool = False) -> str:
        base = self.series_base_name if (is_series and self.series_base_name) else self.ed_meas_name.text().strip()
        if base:
            if is_series and not self.series_save_to_history:
                return f"{base} #{self.series_done_count + 1}"
            n = self._name_counters.get(base, 0) + 1
            self._name_counters[base] = n
            return f"{base} #{n}"
        return t_bi(f"Measurement #{index}", f"Pomiar #{index}")

    def _elapsed_for_single(self) -> float:
        """Δt pojedynczego pomiaru: rzeczywisty czas od poprzedniego zapisanego pomiaru."""
        if not self.measurements:
            return 0.0
        prev = self.measurements[-1]
        if self._last_saved_mono is not None:
            return prev.elapsed_s + max(0.0, time.monotonic() - self._last_saved_mono)
        try:  # po imporcie znamy tylko znacznik czasu z pliku
            gap = (datetime.now() - datetime.fromisoformat(prev.timestamp)).total_seconds()
        except ValueError:
            gap = 0.0
        return prev.elapsed_s + max(0.0, gap)

    def trigger_single_measurement(self):
        if self._meter_busy() or not self.btn_measure_single.isEnabled():
            return
        idx = self._alloc_measurement_id()
        elapsed = self._elapsed_for_single()
        name = self._compose_measurement_name(idx)
        self._launch_worker(idx, elapsed, name=name)


    def _launch_worker(self, index: int, elapsed_s: float, name: str = ""):
        mode_key = self.cmb_source.currentData() or self.cmb_source.currentText()
        mode_lbl = self.cmb_source.currentText()
        self.btn_measure_single.setEnabled(False)
        disp_name = name or t_bi(f"Measurement #{index}", f"Pomiar #{index}")
        color = SERIES_COLORS[(index - 1) % len(SERIES_COLORS)]
        self.status_bar.showMessage(t_bi(f"Measuring: {disp_name} ({mode_lbl})...", f"Wykonywanie: {disp_name} ({mode_lbl})..."))

        base_sd = None
        if self.baseline_result is not None:
            base_sd = colour.SpectralDistribution(
                dict(zip(self.baseline_result.wavelengths, self.baseline_result.spd)),
                name="Baseline",
            )

        worker = MeasurementWorker(
            self.adapter,
            self.engine,
            mode_key,
            index,
            elapsed_s,
            dark_spd=self.dark_spd,
            baseline_sd=base_sd,
            name=disp_name,
            color=color,
            save_sample=self.series_save_to_history if self.series_running else True,
            series_token=self._series_token if self.series_running else 0,
        )
        self.worker = worker
        self._active_workers.append(worker)
        worker.measurement_ready.connect(self._on_measurement_ready)
        worker.error_occurred.connect(self._on_measurement_error)
        worker.finished.connect(lambda w=worker: self._cleanup_worker(w))
        worker.start()

    def _cleanup_worker(self, worker: MeasurementWorker):
        if worker in self._active_workers:
            self._active_workers.remove(worker)
        if self.worker is worker:
            self.worker = None
        worker.deleteLater()

    def _on_measurement_ready(self, res: MeasurementResult):
        self.btn_measure_single.setEnabled(not self.series_running)
        in_series = self.series_running and res._series_token == self._series_token
        passed, reasons = self._evaluate_qa(res)
        res.qa_pass = passed
        res.qa_reasons = reasons

        if self.gonio_measuring_active:
            self.gonio_measuring_active = False
            self._apply_gonio_measurement_to_ies_cell(res)

        if res._save_sample:
            self.measurements.append(res)
            self._last_saved_mono = res._started_mono
            self._dirty_data = True
            self._append_measurement_rows(res)
            self._update_manager_header()
            self._update_session_summary_ui()
            self._dirty_tabs.add(4)
        self._display_measurement(res, immediate=(not self.series_running))

        if in_series:
            self._series_errors_in_row = 0
            self.series_done_count += 1
            mode_tag = "zapis" if self.series_save_to_history else "bez zapisu"
            if self.series_target_count > 0:
                self.progress_series.setValue(self.series_done_count)
                self.progress_series.setFormat(
                    f"{self.series_done_count} / {self.series_target_count}"
                )
                if self.series_done_count >= self.series_target_count:
                    self.stop_series()
                    self.status_bar.showMessage(
                        t_bi(
                            f"Series finished ({self.series_done_count} samples{self._series_lost_suffix()}).",
                            f"Zakończono serię pomiarową ({self.series_done_count} próbek, {mode_tag}{self._series_lost_suffix()}).",
                        )
                    )
                    return
            else:
                self.progress_series.setFormat(f"Ciągły #{self.series_done_count} ({mode_tag})")

            now_m = time.monotonic()
            iv_s = float(self.spin_interval.value())
            if iv_s <= 0.02 or now_m >= self.next_shot_time:
                self.next_shot_time = now_m + iv_s
                self._launch_series_shot()
                return

        notes_parts = [p for p in (res.status_note, res.metric_notes) if p]
        note_suffix = f" | {' | '.join(notes_parts)}" if notes_parts else ""
        self.status_bar.showMessage(
            f"{res.name} [{res.color}] | CCT: {res.cct:.0f} K | CCI: {res.cci_text} | "
            f"Lux: {_fmt_lux(res.lux)} lx | Ra: {_fmt_opt(res.ra, '.1f')} | TLCI~{_fmt_opt(res.tlci, '.1f')}{note_suffix}"
        )

    SERIES_MAX_ERRORS_IN_ROW = 6     # 3 kolejne próbki, każda z jednym powtórzeniem

    def _series_lost_suffix(self) -> str:
        if not self._series_lost_count:
            return ""
        return t_bi(f", {self._series_lost_count} lost", f", utracone: {self._series_lost_count}")

    def _launch_series_shot(self, repeat: bool = False):
        if not repeat or self._series_shot is None:
            idx = self._alloc_measurement_id() if self.series_save_to_history else 0
            self._series_shot = (idx, self._compose_measurement_name(idx or self._next_measurement_id, is_series=True))
        idx, name = self._series_shot   # powtórzenie po błędzie zachowuje numer i nazwę próbki
        self._launch_worker(idx, time.monotonic() - self.series_start_time, name=name)

    def _on_measurement_error(self, err_msg: str, series_token: int = 0):
        """
        Pojedynczy błąd nie przerywa serii: próbka jest powtarzana raz, potem pomijana.
        Seria kończy się dopiero po trzech kolejnych próbkach bez odczytu.
        """
        self.btn_measure_single.setEnabled(not self.series_running)
        self.gonio_measuring_active = False
        self._refresh_gl_usb_ui()   # błąd mógł oznaczać odłączony kabel
        if series_token:
            if not self.series_running or series_token != self._series_token:
                return  # błąd ostatniego pomiaru serii, którą użytkownik już zatrzymał
            self._series_errors_in_row += 1
            if self._series_errors_in_row < self.SERIES_MAX_ERRORS_IN_ROW:
                if self._series_errors_in_row % 2 == 1:
                    self._series_retry_pending = True
                    QTimer.singleShot(300, lambda tok=series_token: self._retry_series_shot(tok))
                    self.status_bar.showMessage(t_bi(f"Read error, retrying: {err_msg}", f"Błąd odczytu, ponawiam: {err_msg}"))
                else:
                    self._series_lost_count += 1
                    self.status_bar.showMessage(t_bi(
                        f"Sample skipped after a read error: {err_msg}", f"Pominięto próbkę po błędzie odczytu: {err_msg}",
                    ))
                return
            self._series_lost_count += 1
            done, lost = self.series_done_count, self._series_lost_count
            self.stop_series()
            err_msg = t_bi(
                f"Series stopped: 3 samples in a row could not be read.\nSaved samples: {done}, lost: {lost}.\n\n{err_msg}",
                f"Zatrzymano serię: 3 kolejne próbki bez odczytu.\nPróbki zmierzone: {done}, utracone: {lost}.\n\n{err_msg}",
            )
        self._show_plain(QMessageBox.Critical, t_bi("Measurement error", "Błąd pomiaru"), err_msg)
        self.status_bar.showMessage(t_bi("Could not read data from the meter.", "Błąd odczytu danych z miernika."))

    def _retry_series_shot(self, series_token: int):
        if not self.series_running or series_token != self._series_token:
            return
        if self.worker is not None and self.worker.isRunning():
            QTimer.singleShot(100, lambda: self._retry_series_shot(series_token))
            return
        self._series_retry_pending = False
        self._launch_series_shot(repeat=True)

    def _on_continuous_mode_toggled(self, checked: bool):
        if checked:
            self.spin_count.setValue(0)
            self.spin_count.setEnabled(False)
        elif not self.series_running:
            self.spin_count.setEnabled(True)
            if self.spin_count.value() == 0:
                self.spin_count.setValue(1)

    def start_series(self):
        if self.series_running or not self.btn_start_series.isEnabled():
            return
        interval_s = float(self.spin_interval.value())
        target = 0 if self.chk_continuous_mode.isChecked() else int(self.spin_count.value())
        save_flag = self.chk_series_save.isChecked()

        self.series_running = True
        self.series_target_count = target
        self.series_done_count = 0
        self.series_save_to_history = save_flag
        self._series_token += 1
        self._series_errors_in_row = 0
        self._series_lost_count = 0
        self._series_retry_pending = False
        self._series_shot = None
        self.series_start_time = time.monotonic()
        self._last_series_plot_time = 0.0
        self.next_shot_time = self.series_start_time + interval_s

        self.btn_start_series.setEnabled(False)
        self.btn_stop_series.setEnabled(True)
        self.btn_measure_single.setEnabled(False)
        self.cmb_source.setEnabled(False)
        self.spin_interval.setEnabled(False)
        self.spin_count.setEnabled(False)
        self.chk_continuous_mode.setEnabled(False)
        self.chk_series_save.setEnabled(False)

        mode_tag = "zapis" if save_flag else "bez zapisu"
        if target > 0:
            self.progress_series.setRange(0, target)
            self.progress_series.setValue(0)
            self.progress_series.setFormat(f"0 / {target}")
        else:
            self.progress_series.setRange(0, 0)
            self.progress_series.setFormat(f"Ciągły ({mode_tag})")

        self.series_base_name = self.ed_meas_name.text().strip()
        if self.worker is not None and self.worker.isRunning():
            # ostatni pomiar poprzedniej serii jeszcze trwa — pierwsza próbka ruszy zaraz po nim
            self._series_retry_pending = True
            self._retry_series_shot(self._series_token)
        else:
            self._launch_series_shot()
        self.series_timer.start()

    def stop_series(self):
        self.series_running = False
        self.series_base_name = ""
        self.series_timer.stop()
        self.btn_start_series.setEnabled(True)
        self.btn_stop_series.setEnabled(False)
        self.btn_measure_single.setEnabled(True)
        self.cmb_source.setEnabled(True)
        self.spin_interval.setEnabled(True)
        self.chk_continuous_mode.setEnabled(True)
        self.chk_series_save.setEnabled(True)
        self.spin_count.setEnabled(not self.chk_continuous_mode.isChecked())
        if self.series_target_count == 0:
            self.progress_series.setRange(0, 1)
            self.progress_series.setValue(1)
        self.progress_series.setFormat(t_bi("Stopped", "Zatrzymano"))
        if hasattr(self, "_plot_debounce") and self._plot_debounce.isActive():
            self._plot_debounce.stop()
        if self.current_result is not None:
            self._refresh_current_plots(tabs={0, 1, 2, 3, 4}, force=True)

    def _on_series_tick(self):
        if not self.series_running:
            return
        now = time.monotonic()
        remaining = self.next_shot_time - now
        if remaining <= 0:
            interval_s = float(self.spin_interval.value())
            self.next_shot_time += interval_s
            if not self._series_retry_pending and (self.worker is None or not self.worker.isRunning()):
                self._launch_series_shot()
        else:
            mode_tag = "zapis" if self.series_save_to_history else "bez zapisu"
            self.status_bar.showMessage(
                f"Pomiar {'ciągły' if self.series_target_count == 0 else 'seryjny'} ({mode_tag}, próbka {self.series_done_count}"
                + (f"/{self.series_target_count}" if self.series_target_count > 0 else "")
                + f") — następny za {remaining:.1f} s..."
            )

    def _measurement_color(self, res: MeasurementResult) -> str:
        if res.color:
            return res.color
        return self.engine.xy_to_hex(res.cie_x, res.cie_y)

    def _visible_measurements(self) -> List[MeasurementResult]:
        return [m for m in self.measurements if m.visible]


    def _update_manager_header(self):
        total = len(self.measurements)
        vis = sum(1 for m in self.measurements if m.visible)
        if hasattr(self, "lbl_mgr_count"):
            self.lbl_mgr_count.setText(t_bi(f"({vis}/{total} visible)", f"({vis}/{total} widocznych)"))
        self._update_session_summary_ui()

    def _build_measurement_tooltip(self, res: MeasurementResult) -> str:
        col_hex = self._measurement_color(res)
        base_tag = "★ Wzorzec (Baseline)\n" if (self.baseline_result is not None and res.index == self.baseline_result.index) else ""
        return (
            f"{base_tag}{res.name} (ID #{res.index}) | Kolor: {col_hex}\n"
            f"Czas: {res.timestamp}\n"
            f"CCT: {res.cct:.0f} K | Δuv: {res.duv:+.4f} | CCI: {res.cci_text}\n"
            f"Lux: {_fmt_lux(res.lux)} lx | PPFD: {_fmt_lux(res.ppfd)} µmol/m²/s\n"
            f"CRI Ra: {_fmt_opt(res.ra, '.1f')} | R9: {_fmt_opt(res.cri_samples.get(9), '.1f')} | "
            f"TLCI (szac.): {_fmt_opt(res.tlci, '.1f')}\n"
            f"Dwuklik: zmiana nazwy | Del: usuń"
        )

    def _compute_y_ratio_vs_baseline(self, res: MeasurementResult) -> Optional[float]:
        if self.baseline_result is None:
            return None
        base_lux = float(self.baseline_result.lux)
        if not math.isfinite(base_lux) or base_lux <= 0.0:
            return None
        if not math.isfinite(float(res.lux)):
            return None
        return float(res.lux) / base_lux

    def _refresh_baseline_columns(self):
        """Zmiana wzorca dotyczy tylko ★ i Y, więc nie trzeba budować całej tabeli od nowa."""
        self._syncing_tables = True
        self.table.setUpdatesEnabled(False)
        try:
            for row, m in enumerate(self.measurements):
                is_base = self.baseline_result is not None and m.index == self.baseline_result.index
                tip = self._build_measurement_tooltip(m)
                flag_item = self.table.item(row, self.COL_FLAG)
                y_item = self.table.item(row, self.COL_Y)
                name_item = self.table.item(row, self.COL_NAME)
                if flag_item is None or y_item is None or name_item is None:
                    continue
                flag_item.setText("★" if is_base else "")
                flag_item.setForeground(QColor("#FDD663" if is_base else self._measurement_color(m)))
                flag_item.setToolTip(tip)
                name_item.setToolTip(tip)
                y_item.setText(self._y_ratio_text(m))
                y_item.setToolTip(self._y_ratio_tooltip())
        finally:
            self.table.setUpdatesEnabled(True)
            self._syncing_tables = False

    def _y_ratio_text(self, res: MeasurementResult) -> str:
        y_ratio = self._compute_y_ratio_vs_baseline(res)
        if y_ratio is not None:
            return _fmt_opt(y_ratio, ".4f")
        return "1.0000" if (self.baseline_result is not None and res.index == self.baseline_result.index) else "—"

    def _y_ratio_tooltip(self) -> str:
        if self.baseline_result is None:
            return "Ustaw pomiar jako Wzorzec, aby liczyć stosunek Y = Lux / Lux_wzorca"
        return f"Stosunek jasności Y względem wzorca '{self.baseline_result.name}' ({self.baseline_result.lux:.1f} lx)"

    def _populate_history_row(self, row: int, res: MeasurementResult):
        col_hex = self._measurement_color(res)
        qa_str = qa_label(res, "—")
        is_base = self.baseline_result is not None and res.index == self.baseline_result.index
        y_str = self._y_ratio_text(res)
        tip = self._build_measurement_tooltip(res)

        # Kolumna 0: Checkbox widoczności (✓)
        chk_item = QTableWidgetItem()
        chk_item.setFlags(Qt.ItemIsUserCheckable | Qt.ItemIsEnabled | Qt.ItemIsSelectable)
        chk_item.setCheckState(Qt.Checked if res.visible else Qt.Unchecked)
        chk_item.setToolTip("Pokaż / ukryj ten pomiar na wykresach")
        self.table.setItem(row, self.COL_VIS, chk_item)

        # Kolumna 1: Wskaźnik koloru + ★ dla aktywnego wzorca
        flag_item = QTableWidgetItem("★" if is_base else "")
        flag_item.setFlags(Qt.ItemIsEnabled | Qt.ItemIsSelectable)
        flag_item.setIcon(_make_color_swatch_icon(col_hex))
        flag_item.setTextAlignment(Qt.AlignCenter)
        flag_item.setForeground(QColor("#FDD663" if is_base else col_hex))
        flag_item.setToolTip(tip)
        self.table.setItem(row, self.COL_FLAG, flag_item)

        # Kolumny 2..22: Nr, Nazwa pomiaru + 19 metryk
        values = [
            str(res.index),
            res.name,
            col_hex,
            res.timestamp.split(" ")[1] if " " in res.timestamp else res.timestamp,
            f"{res.elapsed_s:.1f}",
            qa_str,
            f"{res.cct:.0f}",
            f"{res.cie_x:.4f}, {res.cie_y:.4f}",
            res.cci_text,
            f"{res.duv:+.4f}",
            _fmt_lux(res.lux),
            _fmt_lux(res.irradiance_mw_m2),
            y_str,
            _fmt_lux(res.ppfd),
            _fmt_lux(res.melanopic_edi_lx),
            _fmt_opt(res.ra, ".1f"),
            _fmt_opt(res.cri_samples.get(9), ".1f"),
            _fmt_opt(res.tlci, ".1f"),
            f"{_fmt_opt(res.ssit, '.0f')} / {_fmt_opt(res.ssid, '.0f')}",
            f"{_fmt_opt(res.tm30_rf, '.1f')} / {_fmt_opt(res.tm30_rg, '.0f')}",
            f"{res.peak_wl:.0f} / {res.dominant_wl:.0f}",
        ]
        for offset, text in enumerate(values):
            col = self.COL_NR + offset
            item = QTableWidgetItem(text)
            if col == self.COL_NAME:
                item.setFlags(Qt.ItemIsEnabled | Qt.ItemIsSelectable | Qt.ItemIsEditable)
                item.setTextAlignment(Qt.AlignLeft | Qt.AlignVCenter)
                item.setToolTip(tip)
            else:
                item.setFlags(Qt.ItemIsEnabled | Qt.ItemIsSelectable)
                item.setTextAlignment(Qt.AlignCenter)

            if col in (self.COL_NR, self.COL_NAME):
                item.setForeground(QColor(col_hex))
            elif col == self.COL_HEX:
                item.setIcon(_make_color_swatch_icon(col_hex))
                item.setForeground(QColor(col_hex))
                item.setToolTip(f"Kolor CIE 1931 (x={res.cie_x:.4f}, y={res.cie_y:.4f}): {col_hex}")
            elif col == self.COL_QA:
                item.setForeground(self._qa_color(res))
            elif col == self.COL_EE:
                item.setToolTip(f"Irradiancja Ee: {res.irradiance_mw_m2:.1f} mW/m² ({res.irradiance_mw_m2 / 1000.0:.4f} W/m²)")
            elif col == self.COL_Y:
                item.setToolTip(self._y_ratio_tooltip())
            self.table.setItem(row, col, item)

    def _append_measurement_rows(self, res: MeasurementResult):
        self._syncing_tables = True
        try:
            row = self.table.rowCount()
            self.table.insertRow(row)
            self._populate_history_row(row, res)
            self.table.selectRow(row)
            self.table.scrollToBottom()
        finally:
            self._syncing_tables = False

    def _rebuild_measurement_views(self, select_index: Optional[int] = None):
        self._syncing_tables = True
        self.table.setUpdatesEnabled(False)
        try:
            self.table.setRowCount(0)
            target_row = -1
            for r, m in enumerate(self.measurements):
                self.table.insertRow(r)
                self._populate_history_row(r, m)
                if select_index is not None and m.index == select_index:
                    target_row = r
            if 0 <= target_row < len(self.measurements):
                self.table.selectRow(target_row)
            self._update_manager_header()
        finally:
            self.table.setUpdatesEnabled(True)
            self._syncing_tables = False

    def _get_selected_row_index(self) -> int:
        rows = self.table.selectionModel().selectedRows()
        if rows:
            return rows[0].row()
        if self.current_result is not None:
            for i, m in enumerate(self.measurements):
                if m is self.current_result:
                    return i
        return -1

    def _on_table_row_selected(self):
        if self._syncing_tables:
            return
        rows = self.table.selectionModel().selectedRows()
        if not rows:
            return
        row_idx = rows[0].row()
        if 0 <= row_idx < len(self.measurements):
            self._display_measurement(self.measurements[row_idx])

    def _on_history_item_changed(self, item: QTableWidgetItem):
        if self._syncing_tables:
            return
        row = item.row()
        col = item.column()
        if not (0 <= row < len(self.measurements)):
            return
        m = self.measurements[row]
        if col == self.COL_VIS:
            m.visible = item.checkState() == Qt.Checked
            self._update_manager_header()
            self._dirty_tabs.add(4)
            self._refresh_current_plots(force=True)
        elif col == self.COL_NAME:
            new_name = item.text().strip() or f"Pomiar #{m.index}"
            self._apply_measurement_rename(row, new_name)

    def _apply_measurement_rename(self, row: int, new_name: str):
        m = self.measurements[row]
        m.name = new_name
        self._syncing_tables = True
        try:
            it_tbl = self.table.item(row, self.COL_NAME)
            if it_tbl is not None:
                it_tbl.setText(new_name)
                it_tbl.setToolTip(self._build_measurement_tooltip(m))
            it_flag = self.table.item(row, self.COL_FLAG)
            if it_flag is not None:
                it_flag.setToolTip(self._build_measurement_tooltip(m))
        finally:
            self._syncing_tables = False
        if self.baseline_result is not None and m.index == self.baseline_result.index:
            self._update_baseline_button_ui()
        if self.current_result is not None and m.index == self.current_result.index:
            self._update_qa_banner(m)
        self._refresh_current_plots()
        self._dirty_data = True
        self._update_session_summary_ui()
        self.status_bar.showMessage(f"Zmieniono nazwę pomiaru #{m.index} na '{new_name}'.")

    def rename_selected_measurement(self):
        row = self._get_selected_row_index()
        if not (0 <= row < len(self.measurements)):
            return
        m = self.measurements[row]
        new_name, ok = QInputDialog.getText(
            self,
            "Zmień nazwę pomiaru",
            f"Nowa nazwa dla pomiaru #{m.index}:",
            text=m.name,
        )
        if ok:
            self._apply_measurement_rename(row, new_name.strip() or f"Pomiar #{m.index}")

    def set_all_measurements_visible(self, visible: bool):
        if not self.measurements:
            return
        self._syncing_tables = True
        try:
            for r, m in enumerate(self.measurements):
                m.visible = visible
                it = self.table.item(r, self.COL_VIS)
                if it is not None:
                    it.setCheckState(Qt.Checked if visible else Qt.Unchecked)
            self._update_manager_header()
        finally:
            self._syncing_tables = False
        self._dirty_tabs.add(4)
        self._refresh_current_plots(force=True)

    def solo_selected_measurement(self):
        row = self._get_selected_row_index()
        if not (0 <= row < len(self.measurements)):
            return
        self._syncing_tables = True
        try:
            for r, m in enumerate(self.measurements):
                m.visible = (r == row)
                it = self.table.item(r, self.COL_VIS)
                if it is not None:
                    it.setCheckState(Qt.Checked if m.visible else Qt.Unchecked)
            self._update_manager_header()
        finally:
            self._syncing_tables = False
        self._dirty_tabs.add(4)
        self._refresh_current_plots(force=True)

    def delete_selected_measurement(self):
        row = self._get_selected_row_index()
        if not (0 <= row < len(self.measurements)):
            return
        removed = self.measurements.pop(row)
        self._dirty_data = bool(self.measurements)

        if self.baseline_result is not None and removed.index == self.baseline_result.index:
            self.baseline_result = None
            self._update_baseline_button_ui()

        if not self.measurements:
            self.current_result = None
            self._rebuild_measurement_views()
            self._reset_kpi_and_charts()
            self._update_session_summary_ui()
            self.status_bar.showMessage(f"Usunięto '{removed.name}'. Brak pomiarów w sesji.")
            return

        new_row = min(row, len(self.measurements) - 1)
        new_sel = self.measurements[new_row]
        self.current_result = new_sel
        self._rebuild_measurement_views(select_index=new_sel.index)
        self._dirty_tabs.add(4)
        self._display_measurement(new_sel, immediate=True)
        self._update_session_summary_ui()
        self.status_bar.showMessage(f"Usunięto pomiar: '{removed.name}'.")

    def _show_history_context_menu(self, pos):
        row = self.table.rowAt(pos.y())
        if not (0 <= row < len(self.measurements)):
            return
        self._syncing_tables = True
        try:
            self.table.selectRow(row)
        finally:
            self._syncing_tables = False
        m = self.measurements[row]
        self._display_measurement(m)

        menu = QMenu(self)
        act_toggle = QAction(t_bi("Hide on charts", "Ukryj na wykresach") if m.visible else t_bi("Show on charts", "Pokaż na wykresach"), self)
        act_toggle.triggered.connect(lambda: self._toggle_single_measurement_visibility(row))
        act_solo = QAction(t_bi("Show only this measurement (Solo)", "Pokaż tylko ten pomiar (Solo)"), self)
        act_solo.triggered.connect(self.solo_selected_measurement)
        act_rename = QAction(t_bi("Rename… (F2)", "Zmień nazwę… (F2)"), self)
        act_rename.triggered.connect(self.rename_selected_measurement)
        act_base = QAction(t_bi("Set as Reference (Baseline A)", "Ustaw jako wzorzec (Baseline A)"), self)
        act_base.triggered.connect(self.set_current_as_baseline)
        act_del = QAction(t_bi("Delete this measurement (Del)", "Usuń ten pomiar (Del)"), self)
        act_del.triggered.connect(self.delete_selected_measurement)

        menu.addAction(act_toggle)
        menu.addAction(act_solo)
        menu.addSeparator()
        menu.addAction(act_rename)
        menu.addAction(act_base)
        menu.addSeparator()
        menu.addAction(act_del)
        menu.exec(self.table.viewport().mapToGlobal(pos))

    def _toggle_single_measurement_visibility(self, row: int):
        if not (0 <= row < len(self.measurements)):
            return
        m = self.measurements[row]
        m.visible = not m.visible
        self._syncing_tables = True
        try:
            it = self.table.item(row, self.COL_VIS)
            if it is not None:
                it.setCheckState(Qt.Checked if m.visible else Qt.Unchecked)
            self._update_manager_header()
        finally:
            self._syncing_tables = False
        self._dirty_tabs.add(4)
        self._refresh_current_plots(force=True)

    def _col_presets_config_path(self) -> Path:
        return _app_base_dir() / "table_columns_config.json"

    def _default_removable_presets(self) -> Dict[str, dict]:
        return {
            "Film / TV": {
                "schema_version": 2,
                "visible_cols": [
                    self.COL_HEX, self.COL_QA, self.COL_CCT, self.COL_CIE_XY,
                    self.COL_CCI, self.COL_DUV, self.COL_LUX, self.COL_Y,
                    self.COL_RA, self.COL_R9, self.COL_TLCI, self.COL_SSI, self.COL_TM30,
                ],
            },
            "Podstawowe": {
                "schema_version": 2,
                "visible_cols": [
                    self.COL_HEX, self.COL_CCT, self.COL_CIE_XY,
                    self.COL_CCI, self.COL_LUX, self.COL_RA, self.COL_R9,
                ],
            },
        }

    def _load_column_presets_config(self):
        cfg_file = self._col_presets_config_path()
        if not cfg_file.exists():
            self._custom_col_presets = self._default_removable_presets()
            return
        try:
            data = _safe_read_json_file(cfg_file, max_bytes=MAX_CONFIG_FILE_BYTES)
            if isinstance(data, dict) and isinstance(data.get("presets"), dict):
                migrated: Dict[str, dict] = {}
                for k, v in data["presets"].items():
                    name = str(k).strip()
                    if not name or name.lower() == "wszystkie" or not isinstance(v, dict):
                        continue
                    entry = dict(v)
                    if entry.get("schema_version", 1) < 2:
                        old_vis = entry.get("visible_cols", [])
                        entry["visible_cols"] = [int(c) + 2 for c in old_vis if isinstance(c, int)]
                        entry.pop("visual_order", None)
                        entry.pop("widths", None)
                        entry["schema_version"] = 2
                    migrated[name] = entry
                self._custom_col_presets = migrated
            else:
                self._custom_col_presets = self._default_removable_presets()
        except Exception:
            self._custom_col_presets = self._default_removable_presets()

    def _save_column_presets_config(self):
        try:
            self._col_presets_config_path().write_text(
                json.dumps({"presets": self._custom_col_presets}, ensure_ascii=False, indent=2),
                encoding="utf-8",
            )
        except Exception:
            pass

    def _rebuild_preset_buttons(self):
        while self.preset_buttons_lay.count():
            item = self.preset_buttons_lay.takeAt(0)
            w = item.widget()
            if w is not None:
                w.deleteLater()

        for name in self._custom_col_presets.keys():
            wrap = QWidget()
            wl = QHBoxLayout(wrap)
            wl.setContentsMargins(0, 0, 0, 0)
            wl.setSpacing(1)

            btn = QPushButton(name)
            btn.setToolTip(f"Wczytaj preset '{name}' (PPM: usuń)")
            btn.clicked.connect(lambda _chk=False, n=name: self._apply_named_preset(n))
            btn.setContextMenuPolicy(Qt.CustomContextMenu)
            btn.customContextMenuRequested.connect(
                lambda pos, n=name, b=btn: self._show_preset_button_menu(n, b, pos)
            )

            btn_x = QPushButton("×")
            btn_x.setFixedWidth(20)
            btn_x.setToolTip(f"Usuń preset '{name}'")
            btn_x.setStyleSheet("padding: 3px 2px; color: #F28B82;")
            btn_x.clicked.connect(lambda _chk=False, n=name: self._delete_named_preset(n))

            wl.addWidget(btn)
            wl.addWidget(btn_x)
            self.preset_buttons_lay.addWidget(wrap)

    def _show_preset_button_menu(self, name: str, btn: QPushButton, pos):
        menu = QMenu(self)
        act_apply = QAction(f"Wczytaj '{name}'", self)
        act_apply.triggered.connect(lambda: self._apply_named_preset(name))
        act_del = QAction(f"Usuń preset '{name}'", self)
        act_del.triggered.connect(lambda: self._delete_named_preset(name))
        menu.addAction(act_apply)
        menu.addSeparator()
        menu.addAction(act_del)
        menu.exec(btn.mapToGlobal(pos))

    def _get_current_visual_order(self) -> List[int]:
        hdr = self.table.horizontalHeader()
        n = self.table.columnCount()
        return [hdr.logicalIndex(v) for v in range(n)]

    def _apply_visual_order(self, order: List[int]):
        hdr = self.table.horizontalHeader()
        n = self.table.columnCount()
        valid = [c for c in order if isinstance(c, int) and 0 <= c < n]
        for c in range(n):
            if c not in valid:
                valid.append(c)
        for target_visual, logical_col in enumerate(valid):
            cur_visual = hdr.visualIndex(logical_col)
            if cur_visual != target_visual and cur_visual >= 0:
                hdr.moveSection(cur_visual, target_visual)

    def _reset_history_column_order(self):
        self._apply_visual_order(list(range(self.table.columnCount())))
        self.status_bar.showMessage("Przywrócono domyślną kolejność kolumn tabeli wyników.")

    def _auto_fit_history_column_widths(self):
        self.table.resizeColumnsToContents()
        for col in range(self.table.columnCount()):
            if col in (self.COL_VIS, self.COL_FLAG):
                self.table.setColumnWidth(col, self._default_col_widths[col])
            elif not self.table.isColumnHidden(col):
                w = max(42, self.table.columnWidth(col) + 12)
                self.table.setColumnWidth(col, min(w, 420))
        self._sync_width_spin_from_column()
        self.status_bar.showMessage("Dopasowano szerokości kolumn do zawartości.")

    def _sync_width_spin_from_column(self):
        col = self.cmb_width_col.currentData()
        if col is None:
            return
        self.spin_col_width.blockSignals(True)
        self.spin_col_width.setValue(max(28, self.table.columnWidth(int(col))))
        self.spin_col_width.blockSignals(False)

    def _on_spin_col_width_changed(self, val: int):
        col = self.cmb_width_col.currentData()
        if col is not None:
            self.table.setColumnWidth(int(col), int(val))

    def _on_history_section_resized(self, logical_idx: int, _old_size: int, new_size: int):
        cur_col = self.cmb_width_col.currentData()
        if cur_col == logical_idx and hasattr(self, "spin_col_width"):
            self.spin_col_width.blockSignals(True)
            self.spin_col_width.setValue(max(28, int(new_size)))
            self.spin_col_width.blockSignals(False)

    def _save_current_as_custom_preset(self):
        preset_name, ok = QInputDialog.getText(
            self,
            "Dodaj przycisk presetu",
            "Nazwa nowego presetu (np. 'Produkcja', 'LED RGBW', 'Raport'):",
            text="",
        )
        if not ok or not preset_name.strip():
            return
        name = preset_name.strip()
        if name.lower() == "wszystkie":
            QMessageBox.information(
                self,
                "Preset 'Wszystkie'",
                "Preset 'Wszystkie' jest stały i nie można go nadpisać ani usunąć. Wybierz inną nazwę.",
            )
            return
        vis_cols = [c for c, chk in self.tbl_col_checkboxes.items() if chk.isChecked()]
        widths = {str(c): self.table.columnWidth(c) for c in range(self.table.columnCount())}
        self._custom_col_presets[name] = {
            "schema_version": 2,
            "visible_cols": vis_cols,
            "visual_order": self._get_current_visual_order(),
            "widths": widths,
            "kpi_order": list(self._kpi_order),
        }
        self._save_column_presets_config()
        self._rebuild_preset_buttons()
        self.status_bar.showMessage(f"Dodano przycisk presetu: '{name}'.")

    def _apply_named_preset(self, name: str):
        if not name or name not in self._custom_col_presets:
            return
        cfg = self._custom_col_presets[name]
        if isinstance(cfg.get("kpi_order"), list):
            valid_keys = {k for k, _, _ in self._kpi_tiles_meta}
            restored = [k for k in cfg["kpi_order"] if k in valid_keys]
            for k, _, _ in self._kpi_tiles_meta:
                if k not in restored:
                    restored.append(k)
            self._kpi_order = restored
        vis_set = set(cfg.get("visible_cols", []))
        self._apply_history_columns_preset(vis_set)
        if isinstance(cfg.get("visual_order"), list):
            self._apply_visual_order(cfg["visual_order"])
        widths = cfg.get("widths", {})
        if isinstance(widths, dict):
            for k, w in widths.items():
                try:
                    c = int(k)
                    wv = int(w)
                    if 0 <= c < self.table.columnCount() and wv >= 28:
                        self.table.setColumnWidth(c, wv)
                except Exception:
                    continue
        self._sync_width_spin_from_column()
        self.status_bar.showMessage(f"Wczytano preset kolumn: '{name}'.")

    def _delete_named_preset(self, name: str):
        if name.strip().lower() == "wszystkie":
            return
        if name not in self._custom_col_presets:
            return
        del self._custom_col_presets[name]
        self._save_column_presets_config()
        self._rebuild_preset_buttons()
        self.status_bar.showMessage(f"Usunięto przycisk presetu: '{name}'.")

    def _update_history_columns_label(self):
        total = len(self.tbl_col_checkboxes)
        vis = sum(1 for c in self.tbl_col_checkboxes if not self.table.isColumnHidden(c))
        self.lbl_tbl_cols_count.setText(t_bi(f"Columns: {vis}/{total}", f"Kolumny: {vis}/{total}"))

    def _set_history_column_visible(self, col: int, visible: bool):
        self.table.setColumnHidden(col, not visible)
        chk = self.tbl_col_checkboxes.get(col)
        if chk is not None and chk.isChecked() != visible:
            chk.blockSignals(True)
            chk.setChecked(visible)
            chk.blockSignals(False)
        self._update_history_columns_label()
        self._refresh_kpi_grid_layout()

    def _apply_history_columns_preset(self, visible_cols: Set[int]):
        for col, chk in self.tbl_col_checkboxes.items():
            vis = col in visible_cols
            self.table.setColumnHidden(col, not vis)
            chk.blockSignals(True)
            chk.setChecked(vis)
            chk.blockSignals(False)
        self._update_history_columns_label()
        self._refresh_kpi_grid_layout()

    def _show_history_header_menu(self, pos):
        menu = QMenu(self)
        for col in sorted(self.tbl_col_checkboxes.keys()):
            act = QAction(self._history_headers[col], self)
            act.setCheckable(True)
            act.setChecked(not self.table.isColumnHidden(col))
            act.toggled.connect(lambda checked, c=col: self._set_history_column_visible(c, checked))
            menu.addAction(act)
        menu.addSeparator()
        act_all = QAction(t_bi("Preset: All", "Preset: Wszystkie"), self)
        act_all.triggered.connect(lambda: self._apply_history_columns_preset(set(self.tbl_col_checkboxes.keys())))
        menu.addAction(act_all)

        if self._custom_col_presets:
            menu.addSeparator()
            for pname in self._custom_col_presets.keys():
                act_p = QAction(f"Preset: {pname}", self)
                act_p.triggered.connect(lambda _chk=False, n=pname: self._apply_named_preset(n))
                menu.addAction(act_p)

        menu.addSeparator()
        act_save_p = QAction(t_bi("Save current layout as preset…", "Zapisz bieżący układ jako preset…"), self)
        act_save_p.triggered.connect(self._save_current_as_custom_preset)
        act_fit_w = QAction(t_bi("Auto-fit column widths", "Dopasuj szerokości kolumn"), self)
        act_fit_w.triggered.connect(self._auto_fit_history_column_widths)
        act_reset_o = QAction(t_bi("Reset column order", "Resetuj kolejność kolumn"), self)
        act_reset_o.triggered.connect(self._reset_history_column_order)
        menu.addAction(act_save_p)
        menu.addAction(act_fit_w)
        menu.addAction(act_reset_o)
        menu.exec(self.table.horizontalHeader().mapToGlobal(pos))

    def _display_measurement(self, res: MeasurementResult, *, immediate: bool = False):
        self.current_result = res
        col_hex = self._measurement_color(res)
        self._update_gl_data_ui(res)

        self.card_cct.set_data(f"{res.cct:.0f}", f"CIE xy: ({res.cie_x:.4f}, {res.cie_y:.4f})", color=col_hex)
        cci_color = cci_shift_qcolor(res.cci_numeric).name()
        self.card_cci.set_data(res.cci_text, f"Δuv = {res.duv:+.4f}", color=cci_color, cci_val=res.cci_numeric)
        self.card_lux.set_data(_fmt_lux(res.lux), f"{res.foot_candles:.3f} fc | HEX {col_hex}" if res.lux < 10.0 else f"{res.foot_candles:.2f} fc | HEX {col_hex}")
        self.card_irr.set_data(_fmt_lux(res.irradiance_mw_m2), f"{res.irradiance_mw_m2 / 1000.0:.5f} W/m²" if res.irradiance_mw_m2 < 10.0 else f"{res.irradiance_mw_m2 / 1000.0:.4f} W/m²")
        self.card_ppfd.set_data(_fmt_lux(res.ppfd), f"ePPFD (400-750): {_fmt_lux(res.eppfd)}")
        self.card_mel.set_data(
            _fmt_lux(res.melanopic_edi_lx),
            f"M/P = {res.mp_ratio:.2f} | S/P = {res.sp_ratio:.2f}",
        )

        if res.ra is None:
            self.card_ra.set_data("N/D", "Brak danych CRI", color="#8E918F")
        else:
            ra_color = "#81C995" if res.ra >= 90 else ("#FDD663" if res.ra >= 80 else "#F28B82")
            self.card_ra.set_data(
                f"{res.ra:.1f}",
                f"R9 = {_fmt_opt(res.cri_samples.get(9), '.1f')} | R13 = {_fmt_opt(res.cri_samples.get(13), '.1f')}",
                color=ra_color,
            )

        if res.tlci is None:
            self.card_tlci.set_data("N/D", "Brak w colour-science", color="#8E918F")
        else:
            tlci_color = "#81C995" if res.tlci >= 85 else ("#FDD663" if res.tlci >= 70 else "#F28B82")
            self.card_tlci.set_data(
                f"{res.tlci:.1f}",
                t_bi("Estimate from Ra, R9, Δuv", "Szacunek z Ra, R9 i Δuv"),
                color=tlci_color,
            )

        self.card_ssi.set_data(
            f"{_fmt_opt(res.ssit, '.0f')} / {_fmt_opt(res.ssid, '.0f')}",
            "SSIt (3200K) / SSId (D55)",
            color="#E3E3E3" if (res.ssit is not None or res.ssid is not None) else "#8E918F",
        )
        self.card_tm30.set_data(
            f"{_fmt_opt(res.tm30_rf, '.1f')} / {_fmt_opt(res.tm30_rg, '.0f')}",
            t_bi("Rf (fidelity) / Rg (gamut)", "Rf (wierność) / Rg (gamut)"),
            color="#E3E3E3" if (res.tm30_rf is not None or res.tm30_rg is not None) else "#8E918F",
        )
        self.card_wl.set_data(
            f"{res.peak_wl:.0f} / {res.dominant_wl:.0f}",
            f"FWHM {res.fwhm_nm:.0f} nm | {t_bi('Purity', 'Czystość')} {res.excitation_purity_pct:.0f}%",
        )

        if self.baseline_result is not None:
            b = self.baseline_result
            d_cct = res.cct - b.cct
            d_uv = math.hypot(res.cie_u_prime - b.cie_u_prime, res.cie_v_prime - b.cie_v_prime)
            d_e00 = self.engine.delta_e_2000(res.XYZ, b.XYZ)
            ssi_r_str = f"SSI={res.ssi_ref:.0f}" if res.ssi_ref is not None else ""
            self.card_delta.set_data(
                f"Δu'v' {d_uv:.4f}",
                f"ΔCCT {d_cct:+.0f}K | ΔE00 {d_e00:.2f} {ssi_r_str}",
                color="#E3E3E3" if d_uv <= 0.003 else "#FDD663",
            )
        else:
            self.card_delta.set_data(t_bi("No baseline", "Brak wzorca"), t_bi("Click 'Set Baseline'", "Kliknij 'Ustaw Wzorzec'"))

        self.lbl_band_summary.setText(
            t_bi("Bands: ", "Pasma: ") +
            f"B:{res.band_blue_pct:.1f}% G:{res.band_green_pct:.1f}% "
            f"R:{res.band_red_pct:.1f}% FR:{res.band_far_red_pct:.1f}%"
        )

        self._update_qa_banner(res)
        if self.series_running:
            if self._plot_debounce.isActive():
                self._plot_debounce.stop()
            self._dirty_tabs.update({0, 1, 2, 3, 4})
            started = time.monotonic()
            if (started - self._last_series_plot_time) >= self._series_plot_min_interval:
                self._refresh_current_plots(tabs={0, 1, 2, 3, 4}, force=True, sync=True)
                self._last_series_plot_time = time.monotonic()
                # Rysowanie ma zajmować najwyżej ok. 1/4 czasu okna, żeby Stop reagował także na wolnym komputerze
                self._series_plot_min_interval = min(5.0, max(0.15, 3.0 * (self._last_series_plot_time - started)))
        elif immediate:
            if self._plot_debounce.isActive():
                self._plot_debounce.stop()
            self._refresh_current_plots(tabs={0, 1, 2, 3}, force=True)
        else:
            self._dirty_tabs.update({0, 1, 2, 3})
            self._plot_debounce.start(50)

    def _finish_canvas_draw(self, canvas, sync: bool = False):
        _fit_figure_margins(canvas.figure)
        if sync or self._sync_draw:
            canvas.draw()
        else:
            canvas.draw_idle()

    def _draw_chart_error(self, fig, canvas, title: str, exc: Exception):
        fig.clear()
        ax = fig.add_subplot(111)
        ax.set_facecolor("#1E1F20")
        ax.text(
            0.5, 0.5,
            f"Błąd rysowania {title}:\n{type(exc).__name__}: {exc}",
            color="#F28B82", ha="center", va="center", fontsize=10, transform=ax.transAxes,
        )
        ax.set_xticks([])
        ax.set_yticks([])
        for spine in ax.spines.values():
            spine.set_color("#3C4043")
        self._finish_canvas_draw(canvas)

    def _render_tab_chart(self, tab_idx: int, sync: bool = False):
        prev_sync = self._sync_draw
        if sync:
            self._sync_draw = True
        try:
            if tab_idx == 4:
                try:
                    self._plot_series_trends()
                except Exception as exc:
                    self._draw_chart_error(self.fig_trend, self.canvas_trend, "Trend serii", exc)
                self._dirty_tabs.discard(4)
                return
            if self.current_result is None:
                return
            chart_map = {
                0: ("SPD", self._plot_spd, self.fig_spd, self.canvas_spd),
                1: ("CIE 1931", self._plot_cie_diagram, self.fig_cie, self.canvas_cie),
                2: ("TM-30", self._plot_tm30, self.fig_tm30, self.canvas_tm30),
                3: ("CRI", self._plot_cri, self.fig_cri, self.canvas_cri),
            }
            spec = chart_map.get(tab_idx)
            if spec is None:
                return
            title, fn, fig, canvas = spec
            try:
                fn(self.current_result)
            except Exception as exc:
                self._draw_chart_error(fig, canvas, title, exc)
            self._dirty_tabs.discard(tab_idx)
        finally:
            self._sync_draw = prev_sync

    def _on_plot_debounce_timeout(self):
        if self.current_result is None:
            return
        cur_tab = self.tabs.currentIndex() if hasattr(self, "tabs") else 0
        if cur_tab in self._dirty_tabs:
            self._render_tab_chart(cur_tab)

    def _on_tab_changed(self, tab_idx: int):
        if hasattr(self, "_plot_debounce") and self._plot_debounce.isActive():
            self._plot_debounce.stop()
        if tab_idx in self._dirty_tabs:
            self._render_tab_chart(tab_idx)

    def _refresh_current_plots(
        self,
        tabs: Optional[Iterable[int]] = None,
        *,
        force: bool = False,
        sync: bool = False,
    ):
        target_tabs = {0, 1, 2, 3, 4} if tabs is None else set(tabs)
        if self.current_result is None and not (4 in target_tabs and self.measurements):
            return
        self._dirty_tabs.update(target_tabs)
        if self.series_running and not force:
            if (time.monotonic() - self._last_series_plot_time) < self._series_plot_min_interval:
                return
        cur_tab = self.tabs.currentIndex() if hasattr(self, "tabs") else 0
        if cur_tab in self._dirty_tabs:
            self._render_tab_chart(cur_tab, sync=sync)
            if self.series_running:
                self._last_series_plot_time = time.monotonic()

    def flush_dirty_charts(self, sync: bool = True):
        """Wymusza synchroniczne wyrenderowanie wszystkich nieaktualnych zakładek (np. przed raportem HTML/PDF)."""
        if hasattr(self, "_plot_debounce") and self._plot_debounce.isActive():
            self._plot_debounce.stop()
        if not self._dirty_tabs:
            return
        for tab_idx in sorted(list(self._dirty_tabs)):
            if tab_idx in (0, 1, 2, 3, 4):
                self._render_tab_chart(tab_idx, sync=sync)

    def _draw_empty_charts(self):
        for fig, canvas, title in [
            (self.fig_spd, self.canvas_spd, t_bi("No data — press Space to take a measurement", "Brak danych — naciśnij Spację aby wykonać pomiar")),
            (self.fig_cie, self.canvas_cie, t_bi("No data — CIE 1931 Diagram", "Brak danych — Diagram CIE 1931")),
            (self.fig_tm30, self.canvas_tm30, t_bi("No data — TM-30", "Brak danych — TM-30")),
            (self.fig_cri, self.canvas_cri, t_bi("No data — CRI", "Brak danych — CRI")),
            (self.fig_trend, self.canvas_trend, t_bi("No measurement series", "Brak serii pomiarowej")),
        ]:
            fig.clear()
            ax = fig.add_subplot(111)
            ax.set_facecolor("#1E1F20")
            ax.text(
                0.5, 0.5, title, color="#8E918F", ha="center", va="center",
                fontsize=12, transform=ax.transAxes,
            )
            ax.set_xticks([])
            ax.set_yticks([])
            for spine in ax.spines.values():
                spine.set_color("#3C4043")
            self._finish_canvas_draw(canvas)

    def _plot_spd(self, res: MeasurementResult):
        self.fig_spd.clear()
        live_nosave = bool(self.series_running and not self.series_save_to_history)
        overlay = self.chk_spd_overlay.isChecked() and not live_nosave
        abs_scale = self.cmb_spd_scale.currentIndex() == 1
        vis_list = ([res] if live_nosave else (self._visible_measurements() if overlay else [res]))

        if overlay and not vis_list:
            ax = self.fig_spd.add_subplot(111)
            ax.set_facecolor("#1E1F20")
            ax.text(
                0.5, 0.5,
                "Brak widocznych pomiarów — zaznacz je w panelu Measurement Manager.",
                color="#8E918F", ha="center", va="center", fontsize=12, transform=ax.transAxes,
            )
            ax.set_xticks([])
            ax.set_yticks([])
            for spine in ax.spines.values():
                spine.set_color("#3C4043")
            self._finish_canvas_draw(self.canvas_spd)
            return

        has_baseline = (
            self.chk_show_baseline_spd.isChecked() and self.baseline_result is not None
        )
        if has_baseline:
            ax = self.fig_spd.add_subplot(211)
            ax_diff = self.fig_spd.add_subplot(212, sharex=ax)
        else:
            ax = self.fig_spd.add_subplot(111)
            ax_diff = None

        ax.set_facecolor("#1E1F20")
        wl = res.wavelengths
        spd = res.spd
        max_spd = float(np.max(spd))
        norm_spd = spd / max_spd if max_spd > 0 else spd

        # Najwyższy poziom pomiaru spośród wyświetlanych pomiarów — wszystkie inne skalują się względem niego
        meas_peaks = [float(np.max(m.spd)) for m in vis_list if len(m.spd) and float(np.max(m.spd)) > 0]
        if has_baseline and self.baseline_result is not None and len(self.baseline_result.spd):
            b_peak = float(np.max(self.baseline_result.spd))
            if b_peak > 0:
                meas_peaks.append(b_peak)
        if not meas_peaks and max_spd > 0:
            meas_peaks.append(max_spd)
        rel_scale_max = max(meas_peaks) if meas_peaks else 1.0

        y_max_val = 0.0
        if len(vis_list) == 1:
            single = vis_list[0]
            s_wl = single.wavelengths
            s_spd = single.spd
            if len(s_wl) == 0 or len(s_spd) == 0:
                self._finish_canvas_draw(self.canvas_spd)
                return
            s_max = float(np.max(s_spd))
            y_vals = (s_spd * 1000.0) if abs_scale else (s_spd / rel_scale_max if rel_scale_max > 0 else s_spd)
            y_max_val = float(np.max(y_vals)) if len(y_vals) else 1.0
            s_col = self._measurement_color(single)

            y_fill_top = max(y_max_val * 1.12, 1.08 if not abs_scale else 1e-3)
            im_rb = ax.imshow(
                self.engine.spd_rainbow_rgb,
                extent=(WL_START, WL_END, 0.0, y_fill_top),
                origin="lower",
                aspect="auto",
                alpha=0.68,
                zorder=1,
            )
            poly_pts = np.vstack([
                np.column_stack([s_wl, y_vals]),
                [[float(s_wl[-1]), 0.0], [float(s_wl[0]), 0.0]],
            ])
            clip_poly = Polygon(poly_pts, closed=True, transform=ax.transData, facecolor="none", edgecolor="none")
            ax.add_patch(clip_poly)
            im_rb.set_clip_path(clip_poly)

            ax.plot(
                s_wl, y_vals, color=s_col, linewidth=1.9,
                label=f"{single.name} ({s_col}) — {single.cct:.0f} K, {_fmt_lux(single.lux)} lx",
            )
            peak_idx = int(np.argmax(y_vals))
            ax.axvline(s_wl[peak_idx], color=s_col, linestyle=":", linewidth=1.2)
            ann_y = y_vals[peak_idx]
            ax.annotate(
                f"Pik λp = {single.peak_wl:.0f} nm\n({s_max * 1000:.2f} mW/m²/nm)",
                xy=(s_wl[peak_idx], ann_y),
                xytext=(min(s_wl[peak_idx] + 15, 695), min(ann_y * 0.90, y_max_val * 0.90)),
                color="#E3E3E3",
                fontsize=8.5,
                bbox=dict(boxstyle="round,pad=0.3", fc="#1E1F20", ec=s_col, alpha=0.92),
            )
        else:
            max_leg_items = 10
            leg_used = 0
            many = len(vis_list) > 20
            for m in vis_list:
                y_vals = (m.spd * 1000.0) if abs_scale else (m.spd / rel_scale_max if rel_scale_max > 0 else m.spd)
                if len(y_vals):
                    y_max_val = max(y_max_val, float(np.max(y_vals)))
                is_active = (m.index == res.index)
                lw = 2.4 if is_active else (1.0 if many else 1.5)
                alpha = 1.0 if is_active else (0.65 if many else 0.88)
                z = 5 if is_active else 3
                col = self._measurement_color(m)
                lbl = None
                if is_active or leg_used < max_leg_items:
                    lbl_prefix = "▶ " if is_active else ""
                    lbl = f"{lbl_prefix}{m.name} [{col}] ({m.cct:.0f} K, {_fmt_lux(m.lux)} lx)"
                    if not is_active:
                        leg_used += 1
                ax.plot(
                    m.wavelengths, y_vals, color=col, linewidth=lw, alpha=alpha, zorder=z,
                    label=lbl,
                )
                if is_active:
                    ax.fill_between(m.wavelengths, 0, y_vals, color=col, alpha=0.10, linewidth=0, zorder=2)

        if self.chk_show_ref_spd.isChecked():
            ref_spd = self.engine.get_reference_spd(res.cct, spd)
            ref_y = (ref_spd * 1000.0) if abs_scale else (ref_spd / rel_scale_max if rel_scale_max > 0 else ref_spd)
            if len(ref_y):
                y_max_val = max(y_max_val, float(np.max(ref_y)))
            ref_label = (
                f"Blackbody ({res.cct:.0f} K)"
                if res.cct < 5000
                else f"CIE D ({res.cct:.0f} K)"
            )
            ax.plot(wl, ref_y, color="#FDD663", linestyle="--", linewidth=1.3, alpha=0.88, zorder=4, label=ref_label)

        if has_baseline and self.baseline_result is not None:
            b = self.baseline_result
            b_max = float(np.max(b.spd))
            b_norm = b.spd / b_max if b_max > 0 else b.spd
            b_y = (b.spd * 1000.0) if abs_scale else (b.spd / rel_scale_max if rel_scale_max > 0 else b_norm)
            if len(b_y):
                y_max_val = max(y_max_val, float(np.max(b_y)))
            if len(vis_list) == 1 or not any(m.index == b.index for m in vis_list):
                ax.plot(
                    wl, b_y, color=self._measurement_color(b), linestyle="-.", linewidth=1.4, zorder=4,
                    label=f"★ Baseline: {b.name} ({b.cct:.0f} K)",
                )
            if ax_diff is not None:
                ax_diff.set_facecolor("#1E1F20")
                diff_pct = (norm_spd - b_norm) * 100.0
                ax_diff.fill_between(wl, 0, diff_pct, where=(diff_pct >= 0), color="#81C995", alpha=0.45)
                ax_diff.fill_between(wl, 0, diff_pct, where=(diff_pct < 0), color="#F28B82", alpha=0.45)
                ax_diff.plot(wl, diff_pct, color=self._measurement_color(res), linewidth=1.1)
                ax_diff.axhline(0, color="#8E918F", linestyle=":", linewidth=1.0)
                ax_diff.set_ylabel("ΔSPD vs Baseline [%]", color="#C4C7C5", fontweight="bold")
                ax_diff.set_xlabel("Długość fali λ [nm]", color="#C4C7C5", fontweight="bold")
                ax_diff.grid(True, color="#3C4043", linestyle="--", linewidth=0.6, alpha=0.7)
                ax_diff.tick_params(colors="#C4C7C5")
                for spine in ax_diff.spines.values():
                    spine.set_color("#3C4043")

        ax.set_xlim(380, 780)
        if abs_scale:
            ax.set_ylim(0, max(y_max_val * 1.12, 1e-3))
            ax.set_ylabel("Irradiancja [mW/(m²·nm)]", color="#C4C7C5", fontweight="bold")
        else:
            ax.set_ylim(0, max(y_max_val * 1.08, 1.08))
            ax.set_ylabel("Względna moc widmowa (wzgl. max)", color="#C4C7C5", fontweight="bold")

        if not has_baseline:
            ax.set_xlabel("Długość fali λ [nm]", color="#C4C7C5", fontweight="bold")

        if len(vis_list) > 1:
            title_txt = (
                f"Porównanie SPD ({len(vis_list)} widocznych pomiarów) | "
                f"Aktywny: {res.name} [{self._measurement_color(res)}] ({res.cct:.0f} K)"
            )
        else:
            s_cur = vis_list[0]
            title_txt = (
                f"{s_cur.name} [{self._measurement_color(s_cur)}] — SPD 380–780 nm | "
                f"CCT: {s_cur.cct:.0f} K | Lux: {_fmt_lux(s_cur.lux)} lx"
            )
        ax.set_title(title_txt, color="#E3E3E3", fontsize=10.5, fontweight="bold")
        ax.grid(True, color="#3C4043", linestyle="--", linewidth=0.6, alpha=0.7)
        ax.tick_params(colors="#C4C7C5")
        for spine in ax.spines.values():
            spine.set_color("#3C4043")

        n_leg = len(vis_list) + int(self.chk_show_ref_spd.isChecked())
        leg = ax.legend(
            loc="upper right",
            facecolor="#1E1F20",
            edgecolor="#444746",
            labelcolor="#E3E3E3",
            fontsize=7.4 if n_leg > 6 else 8.2,
            ncol=2 if n_leg > 6 else 1,
        )
        leg.get_frame().set_alpha(0.88)

        self._finish_canvas_draw(self.canvas_spd)

    def _plot_cie_diagram(self, res: MeasurementResult):
        self.fig_cie.clear()
        ax_full = self.fig_cie.add_subplot(121)
        ax_zoom = self.fig_cie.add_subplot(122)

        locus = self.engine.locus_xy
        closed_locus = self.engine.closed_locus_xy
        planck_pts = self.engine.planck_pts
        qa_x, qa_y = self.engine.cct_to_xy(float(self.spin_qa_cct.value()))

        show_overlay = self.chk_cie_overlay.isChecked()
        show_labels = self.chk_cie_labels.isChecked()
        vis_list = self._visible_measurements() if show_overlay else ([res] if res.visible else [])

        pts_x = [m.cie_x for m in vis_list]
        pts_y = [m.cie_y for m in vis_list]
        if self.baseline_result is not None:
            pts_x.append(self.baseline_result.cie_x)
            pts_y.append(self.baseline_result.cie_y)
        if not pts_x:
            pts_x = [res.cie_x]
            pts_y = [res.cie_y]

        cx = 0.5 * (min(pts_x) + max(pts_x))
        cy = 0.5 * (min(pts_y) + max(pts_y))
        span_x = (max(pts_x) - min(pts_x)) * 0.65 + 0.015
        span_y = (max(pts_y) - min(pts_y)) * 0.65 + 0.015
        span = max(0.045, span_x, span_y)

        full_ext = self.engine._cie_full_extent
        zoom_ext = (
            max(0.0, cx - span),
            min(0.78, cx + span),
            max(0.0, cy - span),
            min(0.88, cy + span),
        )
        w_z = zoom_ext[1] - zoom_ext[0]
        h_z = zoom_ext[3] - zoom_ext[2]
        side = max(w_z, h_z, 0.09)
        zx_mid = 0.5 * (zoom_ext[0] + zoom_ext[1])
        zy_mid = 0.5 * (zoom_ext[2] + zoom_ext[3])
        zoom_ext = (zx_mid - side * 0.5, zx_mid + side * 0.5, zy_mid - side * 0.5, zy_mid + side * 0.5)
        zoom_rgb = self.engine.get_cie_zoom_rgb(*zoom_ext)

        locus_ticks = [460, 480, 490, 500, 520, 540, 560, 580, 600, 620, 680]
        cx_ref, cy_ref = 0.33, 0.33

        for ax, is_zoom in [(ax_full, False), (ax_zoom, True)]:
            ax.set_facecolor(GEMINI_SURFACE)
            ext = zoom_ext if is_zoom else full_ext
            rgb_img = zoom_rgb if is_zoom else self.engine._cie_full_rgb

            im = ax.imshow(
                rgb_img, extent=ext, origin="lower", interpolation="bilinear", aspect="equal", zorder=1,
            )
            clip_poly = Polygon(closed_locus, closed=True, transform=ax.transData, facecolor="none", edgecolor="none")
            ax.add_patch(clip_poly)
            im.set_clip_path(clip_poly)

            ax.add_patch(
                Polygon(closed_locus, closed=True, facecolor="none", edgecolor=GEMINI_TEXT_MUTED, linewidth=1.4, zorder=2)
            )

            if not is_zoom:
                srgb_tri = np.array([
                    [0.6400, 0.3300],
                    [0.3000, 0.6000],
                    [0.1500, 0.0600],
                    [0.6400, 0.3300],
                ])
                ax.plot(srgb_tri[:, 0], srgb_tri[:, 1], color="#1F1F1F", linestyle=":", linewidth=1.0, alpha=0.65, zorder=3, label="Gamut sRGB")
                for wl_lbl in locus_ticks:
                    idx_wl = int(np.clip(wl_lbl - WL_START, 0, len(locus) - 1))
                    px, py = float(locus[idx_wl, 0]), float(locus[idx_wl, 1])
                    vx, vy = px - cx_ref, py - cy_ref
                    norm = math.hypot(vx, vy) or 1.0
                    ax.text(px + (vx / norm) * 0.036, py + (vy / norm) * 0.036, f"{wl_lbl}", color=GEMINI_TEXT_DIM, fontsize=6.8, ha="center", va="center", zorder=4)

            ax.plot(planck_pts[:, 0], planck_pts[:, 1], color="#FFFFFF", linewidth=2.6, alpha=0.55, zorder=3)
            ax.plot(planck_pts[:, 0], planck_pts[:, 1], color="#1A1A1A", linewidth=1.4, zorder=4, label="Planckian Locus")

            cct_labels = (2700, 3200, 4000, 5600, 6500) if is_zoom else (2700, 4000, 6500)
            for ref_c in cct_labels:
                rx, ry = self.engine.cct_label_coords.get(ref_c) or self.engine.cct_to_xy(ref_c)
                if is_zoom and not (zoom_ext[0] <= rx <= zoom_ext[1] and zoom_ext[2] <= ry <= zoom_ext[3]):
                    continue
                ax.scatter([rx], [ry], color="#1A1A1A", edgecolor="#FFFFFF", linewidth=0.7, s=22, zorder=5)
                dx = side * 0.028 if is_zoom else 0.012
                dy = -side * 0.045 if is_zoom else (-0.028 if ref_c == 2700 else 0.016)
                ax.text(
                    rx + dx, ry + dy, f"{ref_c}K",
                    color="#111111", fontsize=7.0, fontweight="bold", zorder=6, clip_on=True,
                    bbox=dict(boxstyle="round,pad=0.14", fc=(1.0, 1.0, 1.0, 0.72), ec="none"),
                )

            sdcm_a, sdcm_b, sdcm_angle = sdcm_ellipse_for_cct(float(self.spin_qa_cct.value()))
            for step_sdcm, col, ls in [(3, "#137333", "-"), (5, "#B06000", "--")]:
                ax.add_patch(
                    Ellipse(
                        (qa_x, qa_y),
                        width=2 * sdcm_a * step_sdcm,
                        height=2 * sdcm_b * step_sdcm,
                        angle=sdcm_angle,
                        fill=False, edgecolor=col, linestyle=ls, linewidth=1.4, zorder=5,
                        label=f"{step_sdcm}-SDCM (cel QA)" if is_zoom else None,
                    )
                )

            if self.baseline_result is not None:
                ax.scatter(
                    [self.baseline_result.cie_x], [self.baseline_result.cie_y],
                    marker="D", s=74, color=self._measurement_color(self.baseline_result),
                    edgecolor="#111111", linewidth=1.3, zorder=6,
                    label=f"★ Baseline: {self.baseline_result.name}",
                )

            if vis_list:
                other_x, other_y, other_c = [], [], []
                act_m = None
                for m in vis_list:
                    if m.index == res.index:
                        act_m = m
                    else:
                        other_x.append(m.cie_x)
                        other_y.append(m.cie_y)
                        other_c.append(self._measurement_color(m))
                if other_x:
                    ax.scatter(
                        other_x, other_y,
                        marker="o", s=64 if len(other_x) < 40 else 36,
                        c=other_c, edgecolor="#FFFFFF", linewidth=1.0, zorder=7,
                    )
                if act_m is not None:
                    act_col = self._measurement_color(act_m)
                    ax.scatter(
                        [act_m.cie_x], [act_m.cie_y],
                        marker="o", s=120, color=act_col,
                        edgecolor="#111111", linewidth=2.1, zorder=8,
                    )
                if is_zoom and show_labels and len(vis_list) <= 15:
                    for m in vis_list:
                        is_active = (m.index == res.index)
                        m_col = self._measurement_color(m)
                        ax.text(
                            m.cie_x + side * 0.022,
                            m.cie_y + side * 0.022,
                            f"{m.name} ({m_col})",
                            color="#111111",
                            fontsize=7.2 if is_active else 6.6,
                            fontweight="bold" if is_active else "normal",
                            zorder=9,
                            clip_on=True,
                            bbox=dict(boxstyle="round,pad=0.14", fc=(1.0, 1.0, 1.0, 0.80), ec=m_col, lw=1.0),
                        )

            ax.set_xlabel("CIE 1931 x", color=GEMINI_TEXT_MUTED, fontweight="bold")
            ax.set_ylabel("CIE 1931 y", color=GEMINI_TEXT_MUTED, fontweight="bold")
            ax.grid(True, color=GEMINI_BORDER, linestyle="--", linewidth=0.55, alpha=0.5)
            ax.tick_params(colors=GEMINI_TEXT_MUTED)
            for spine in ax.spines.values():
                spine.set_color(GEMINI_BORDER)

            ax.set_xlim(ext[0], ext[1])
            ax.set_ylim(ext[2], ext[3])
            ax.set_aspect("equal", adjustable="box")
            if not is_zoom:
                ax.set_title(
                    f"Diagram CIE 1931 (x, y) — {len(vis_list)} widocznych",
                    color=GEMINI_TEXT, fontweight="bold",
                )
            else:
                ax.set_title("Zbliżenie (pomiary + elipsy MacAdama 3 / 5 SDCM)", color=GEMINI_TEXT, fontweight="bold")



        self._finish_canvas_draw(self.canvas_cie)

    def _plot_tm30(self, res: MeasurementResult):
        self.fig_tm30.clear()
        overlay = self.chk_tm30_overlay.isChecked()
        vis_list = [
            m for m in (self._visible_measurements() if overlay else [res])
            if not (m.tm30_rf is None and m.tm30_rg is None and not np.any(np.abs(m.tm30_rcs) > 1e-6))
        ]
        if not vis_list:
            ax = self.fig_tm30.add_subplot(111)
            ax.set_facecolor("#1E1F20")
            msg = (
                "Brak widocznych pomiarów z danymi TM-30."
                if (overlay and not self._visible_measurements())
                else "Brak danych TM-30 — zainstalowana wersja colour-science nie zwróciła metryki ANSI/IES TM-30-18."
            )
            ax.text(0.5, 0.5, msg, color="#8E918F", ha="center", va="center", fontsize=11, transform=ax.transAxes)
            ax.set_xticks([])
            ax.set_yticks([])
            for spine in ax.spines.values():
                spine.set_color("#3C4043")
            self._finish_canvas_draw(self.canvas_tm30)
            return

        ax_cvg = self.fig_tm30.add_subplot(121)
        ax_bar = self.fig_tm30.add_subplot(122)

        ax_cvg.set_facecolor("#1E1F20")
        ax_cvg.set_aspect("equal")

        bin_angles = np.linspace(0, 2 * np.pi, 17)
        bin_centers = (bin_angles[:-1] + bin_angles[1:]) / 2.0

        for j in range(16):
            hue = (j / 16.0) % 1.0
            sector_rgb = mcolors.hsv_to_rgb((hue, 0.55, 0.28))
            ax_cvg.add_patch(
                Wedge(
                    (0, 0), 1.35, np.degrees(bin_angles[j]), np.degrees(bin_angles[j + 1]),
                    facecolor=sector_rgb, edgecolor="#3C4043", linewidth=0.5, alpha=0.55,
                )
            )

        for rad, ls, col in [(0.8, "--", "#5F6368"), (1.2, "--", "#5F6368"), (1.0, "-", "#E3E3E3")]:
            ax_cvg.add_patch(Circle((0, 0), rad, fill=False, linestyle=ls, edgecolor=col, linewidth=1.6 if rad == 1.0 else 0.9))

        ref_x = np.cos(bin_centers)
        ref_y = np.sin(bin_centers)

        if len(vis_list) == 1:
            m = vis_list[0]
            m_col = self._measurement_color(m)
            rcs = m.tm30_rcs if len(m.tm30_rcs) == 16 else np.zeros(16)
            rhs = m.tm30_rhs if len(m.tm30_rhs) == 16 else np.zeros(16)
            test_r = np.clip(1.0 + rcs, 0.2, 1.6)
            test_theta = bin_centers + rhs
            test_x = test_r * np.cos(test_theta)
            test_y = test_r * np.sin(test_theta)
            ax_cvg.add_patch(
                Polygon(np.column_stack([test_x, test_y]), closed=True, fill=True, facecolor=m_col, edgecolor=m_col, linewidth=2.0, alpha=0.22)
            )
            ax_cvg.plot(np.append(test_x, test_x[0]), np.append(test_y, test_y[0]), color=m_col, linewidth=2.0)
            for j in range(16):
                dx, dy = test_x[j] - ref_x[j], test_y[j] - ref_y[j]
                if math.hypot(dx, dy) > 0.008:
                    ax_cvg.arrow(ref_x[j], ref_y[j], dx, dy, head_width=0.045, head_length=0.045, fc=m_col, ec=m_col, length_includes_head=True, zorder=5)
            cvg_title = f"{m.name} [{m_col}] — TM-30 CVG\nRf = {_fmt_opt(m.tm30_rf, '.1f')}  |  Rg = {_fmt_opt(m.tm30_rg, '.1f')}"
        else:
            leg_cnt = 0
            many_tm = len(vis_list) > 20
            for m in vis_list:
                rcs = m.tm30_rcs if len(m.tm30_rcs) == 16 else np.zeros(16)
                rhs = m.tm30_rhs if len(m.tm30_rhs) == 16 else np.zeros(16)
                test_r = np.clip(1.0 + rcs, 0.2, 1.6)
                test_theta = bin_centers + rhs
                test_x = test_r * np.cos(test_theta)
                test_y = test_r * np.sin(test_theta)
                is_active = (m.index == res.index)
                col = self._measurement_color(m)
                if is_active:
                    ax_cvg.add_patch(
                        Polygon(np.column_stack([test_x, test_y]), closed=True, fill=True, facecolor=col, edgecolor=col, linewidth=2.2, alpha=0.14, zorder=4)
                    )
                lbl = None
                if is_active or leg_cnt < 8:
                    lbl = f"{'▶ ' if is_active else ''}{m.name} [{col}] (Rf {_fmt_opt(m.tm30_rf, '.0f')}/Rg {_fmt_opt(m.tm30_rg, '.0f')})"
                    if not is_active:
                        leg_cnt += 1
                ax_cvg.plot(
                    np.append(test_x, test_x[0]), np.append(test_y, test_y[0]),
                    color=col, linewidth=2.2 if is_active else (0.9 if many_tm else 1.4),
                    alpha=1.0 if is_active else (0.55 if many_tm else 0.85),
                    zorder=5 if is_active else 3,
                    label=lbl,
                )
            cvg_title = f"TM-30 Color Vector Graphic ({len(vis_list)} pomiarów)"
            leg_cvg = ax_cvg.legend(loc="lower center", bbox_to_anchor=(0.5, -0.14), ncol=2 if len(vis_list) > 3 else 1, facecolor="#1E1F20", edgecolor="#444746", labelcolor="#E3E3E3", fontsize=7.0)
            leg_cvg.get_frame().set_alpha(0.90)

        for j in range(16):
            ax_cvg.text(1.27 * math.cos(bin_centers[j]), 1.27 * math.sin(bin_centers[j]), str(j + 1), color="#C4C7C5", fontsize=8, ha="center", va="center")

        ax_cvg.set_xlim(-1.42, 1.42)
        ax_cvg.set_ylim(-1.42, 1.42)
        ax_cvg.set_xticks([])
        ax_cvg.set_yticks([])
        ax_cvg.set_title(cvg_title, color="#E3E3E3", fontsize=10.5, fontweight="bold")
        for spine in ax_cvg.spines.values():
            spine.set_color("#3C4043")

        ax_bar.set_facecolor("#1E1F20")
        bins = np.arange(1, 17)
        if len(vis_list) == 1:
            m0 = vis_list[0]
            m0_col = self._measurement_color(m0)
            rcs_pct = (m0.tm30_rcs if len(m0.tm30_rcs) == 16 else np.zeros(16)) * 100.0
            bars = ax_bar.bar(bins, rcs_pct, color=m0_col, edgecolor="#131314", linewidth=0.8, alpha=0.9)
            for bar, val in zip(bars, rcs_pct):
                if not math.isfinite(val):
                    continue
                y_pos = val + (1.2 if val >= 0 else -2.5)
                ax_bar.text(bar.get_x() + bar.get_width() / 2.0, y_pos, f"{val:+.0f}%", ha="center", va="bottom" if val >= 0 else "top", color="#E3E3E3", fontsize=7.5)
        elif len(vis_list) <= 5:
            n = len(vis_list)
            total_w = 0.80
            bw = total_w / n
            for k, m in enumerate(vis_list):
                rcs_pct = (m.tm30_rcs if len(m.tm30_rcs) == 16 else np.zeros(16)) * 100.0
                offs = (k - (n - 1) / 2.0) * bw
                col = self._measurement_color(m)
                ax_bar.bar(bins + offs, rcs_pct, width=bw, color=col, edgecolor="#131314", linewidth=0.5, label=f"{m.name} [{col}]")
            leg_b = ax_bar.legend(loc="upper right", facecolor="#1E1F20", edgecolor="#444746", labelcolor="#E3E3E3", fontsize=7.5)
            leg_b.get_frame().set_alpha(0.88)
        else:
            leg_b_cnt = 0
            many_b = len(vis_list) > 20
            for m in vis_list:
                rcs_pct = (m.tm30_rcs if len(m.tm30_rcs) == 16 else np.zeros(16)) * 100.0
                is_active = (m.index == res.index)
                col = self._measurement_color(m)
                lbl = None
                if is_active or leg_b_cnt < 8:
                    lbl = f"{m.name} [{col}]"
                    if not is_active:
                        leg_b_cnt += 1
                ax_bar.plot(
                    bins, rcs_pct, marker="o" if not many_b else None, markersize=3.0, color=col,
                    linewidth=2.0 if is_active else (0.9 if many_b else 1.2),
                    alpha=1.0 if is_active else (0.55 if many_b else 0.8), label=lbl,
                )
            leg_b = ax_bar.legend(loc="upper right", ncol=2, facecolor="#1E1F20", edgecolor="#444746", labelcolor="#E3E3E3", fontsize=7.0)
            leg_b.get_frame().set_alpha(0.88)

        ax_bar.axhline(0, color="#E3E3E3", linewidth=1.0)
        ax_bar.axhline(20, color="#5F6368", linestyle="--", linewidth=0.8)
        ax_bar.axhline(-20, color="#5F6368", linestyle="--", linewidth=0.8)
        ax_bar.set_xticks(bins)
        ax_bar.set_ylim(-35, 35)
        ax_bar.set_xlabel("Sektor barwy (Hue Bin 1–16)", color="#C4C7C5", fontweight="bold")
        ax_bar.set_ylabel("Przesunięcie nasycenia Rcs [%]", color="#C4C7C5", fontweight="bold")
        ax_bar.set_title("Lokalne przesunięcie chromy (TM-30 Local Chroma Shift)", color="#E3E3E3", fontsize=10.5, fontweight="bold")
        ax_bar.grid(True, axis="y", color="#3C4043", linestyle="--", linewidth=0.6, alpha=0.7)
        ax_bar.tick_params(colors="#C4C7C5")
        for spine in ax_bar.spines.values():
            spine.set_color("#3C4043")

        self._finish_canvas_draw(self.canvas_tm30)

    def _plot_cri(self, res: MeasurementResult):
        self.fig_cri.clear()
        ax = self.fig_cri.add_subplot(111)
        ax.set_facecolor("#1E1F20")

        overlay = self.chk_cri_overlay.isChecked()
        vis_list = [m for m in (self._visible_measurements() if overlay else [res]) if m.cri_samples]

        if not vis_list:
            msg = (
                "Brak widocznych pomiarów z danymi CRI."
                if (overlay and not self._visible_measurements())
                else "Brak danych próbek CRI (R1–R15) dla tego pomiaru."
            )
            ax.text(0.5, 0.5, msg, color="#8E918F", ha="center", va="center", fontsize=11, transform=ax.transAxes)
            ax.set_xticks([])
            ax.set_yticks([])
            for spine in ax.spines.values():
                spine.set_color("#3C4043")
            self._finish_canvas_draw(self.canvas_cri)
            return

        if len(vis_list) == 1:
            m = vis_list[0]
            m_col = self._measurement_color(m)
            indices = sorted(m.cri_samples.keys())
            values = [m.cri_samples[i] for i in indices]
            finite_vals = [v for v in values if math.isfinite(v)]
            safe_vals = [v if math.isfinite(v) else 0.0 for v in values]
            labels = [TCS_SHORT_NAMES.get(i, f"R{i}") for i in indices]
            colors = [TCS_HEX_COLORS.get(i, m_col) for i in indices]

            bars = ax.bar(range(len(indices)), safe_vals, color=colors, edgecolor=m_col, linewidth=1.1, width=0.62)
            if 9 in indices:
                r9_pos = indices.index(9)
                bars[r9_pos].set_edgecolor("#FDD663")
                bars[r9_pos].set_linewidth(2.2)

            for bar, val in zip(bars, values):
                if not math.isfinite(val):
                    continue
                y_text = max(val, 0.0) + 1.5
                ax.text(bar.get_x() + bar.get_width() / 2.0, y_text, f"{val:.1f}", ha="center", va="bottom", color="#E3E3E3", fontsize=8.5, fontweight="bold")

            if m.ra is not None and math.isfinite(m.ra):
                ax.axhline(m.ra, color=m_col, linestyle="-", linewidth=1.7, label=f"Średnia CRI Ra = {m.ra:.1f}")
            min_y = min(0.0, (min(finite_vals) - 10.0) if finite_vals else 0.0)
            title_txt = f"{m.name} [{m_col}] — Wykres CRI (R1–R15) | Ra = {_fmt_opt(m.ra, '.1f')} | R9 = {_fmt_opt(m.cri_samples.get(9), '.1f')}"
        else:
            indices = sorted({k for m in vis_list for k in m.cri_samples.keys()})
            labels = [TCS_SHORT_NAMES.get(i, f"R{i}") for i in indices]
            x = np.arange(len(indices), dtype=float)
            all_vals: List[float] = []

            if len(vis_list) <= 6:
                n = len(vis_list)
                bw = 0.78 / n
                for k, m in enumerate(vis_list):
                    vals = [m.cri_samples.get(i, 0.0) for i in indices]
                    all_vals.extend([v for v in vals if math.isfinite(v)])
                    safe_v = [v if math.isfinite(v) else 0.0 for v in vals]
                    offs = (k - (n - 1) / 2.0) * bw
                    col = self._measurement_color(m)
                    ax.bar(
                        x + offs, safe_v, width=bw, color=col,
                        edgecolor="#131314", linewidth=0.6,
                        label=f"{m.name} [{col}] (Ra {_fmt_opt(m.ra, '.1f')})",
                    )
            else:
                leg_c_cnt = 0
                many_c = len(vis_list) > 20
                for m in vis_list:
                    vals = [m.cri_samples.get(i, np.nan) for i in indices]
                    all_vals.extend([v for v in vals if math.isfinite(v)])
                    is_active = (m.index == res.index)
                    col = self._measurement_color(m)
                    lbl = None
                    if is_active or leg_c_cnt < 8:
                        lbl = f"{'▶ ' if is_active else ''}{m.name} [{col}] (Ra {_fmt_opt(m.ra, '.1f')})"
                        if not is_active:
                            leg_c_cnt += 1
                    ax.plot(
                        x, vals, marker="o" if not many_c else None, markersize=3.5, color=col,
                        linewidth=2.2 if is_active else (0.9 if many_c else 1.3),
                        alpha=1.0 if is_active else (0.55 if many_c else 0.85),
                        label=lbl,
                    )
            min_y = min(0.0, (min(all_vals) - 10.0) if all_vals else 0.0)
            title_txt = f"Porównanie CRI (R1–R15) — {len(vis_list)} widocznych pomiarów"

        ax.axhline(90, color="#81C995", linestyle="--", linewidth=1.0, alpha=0.8, label="Próg Broadcast / Film (90)")
        ax.axhline(80, color="#FDD663", linestyle=":", linewidth=1.0, alpha=0.8, label="Próg ogólny (80)")
        ax.set_xticks(range(len(indices)))
        ax.set_xticklabels(labels, fontsize=8.0, color="#C4C7C5")
        ax.set_ylim(min_y, 112)
        ax.set_ylabel("Wartość wskaźnika Ri", color="#C4C7C5", fontweight="bold")
        ax.set_title(title_txt, color="#E3E3E3", fontsize=11, fontweight="bold")
        ax.grid(True, axis="y", color="#3C4043", linestyle="--", linewidth=0.6, alpha=0.7)
        ax.tick_params(colors="#C4C7C5")
        for spine in ax.spines.values():
            spine.set_color("#3C4043")
        leg = ax.legend(loc="lower right", ncol=2 if len(vis_list) > 5 else 1, facecolor="#1E1F20", edgecolor="#444746", labelcolor="#E3E3E3", fontsize=7.6)
        leg.get_frame().set_alpha(0.88)

        self._finish_canvas_draw(self.canvas_cri)

    def _plot_series_trends(self):
        vis = self._visible_measurements()
        if not vis:
            self.lbl_series_stats.setText("Statystyki serii: brak widocznych pomiarów.")
            self.fig_trend.clear()
            ax = self.fig_trend.add_subplot(111)
            ax.set_facecolor("#1E1F20")
            ax.text(0.5, 0.5, "Brak widocznych pomiarów w serii.", color="#8E918F", ha="center", va="center", fontsize=11, transform=ax.transAxes)
            ax.set_xticks([])
            ax.set_yticks([])
            for spine in ax.spines.values():
                spine.set_color("#3C4043")
            self._finish_canvas_draw(self.canvas_trend)
            return

        t = [m.elapsed_s for m in vis]
        ccts = np.array([m.cct for m in vis], dtype=float)
        duvs = np.array([m.duv for m in vis], dtype=float)
        luxes = np.array([m.lux for m in vis], dtype=float)

        if len(vis) >= 2:
            lux_drop_pct = ((luxes[-1] - luxes[0]) / luxes[0] * 100.0) if luxes[0] > 0 else 0.0
            cct_drift = ccts[-1] - ccts[0]
            self.lbl_series_stats.setText(
                f"Statystyki widocznych pomiarów (N={len(vis)}):  "
                f"CCT śr. {np.mean(ccts):.0f} K (σ={np.std(ccts):.1f} K, dryf {cct_drift:+.0f} K)  |  "
                f"Δuv śr. {np.mean(duvs):+.4f}  |  "
                f"Lux śr. {np.mean(luxes):.1f} lx (zmiana {lux_drop_pct:+.2f}%)"
            )
        else:
            self.lbl_series_stats.setText(
                f"Widoczny 1 pomiar ({vis[0].name}): CCT {vis[0].cct:.0f} K | Lux {vis[0].lux:.1f} lx"
            )

        self.fig_trend.clear()
        ax1 = self.fig_trend.add_subplot(311)
        ax2 = self.fig_trend.add_subplot(312, sharex=ax1)
        ax3 = self.fig_trend.add_subplot(313, sharex=ax1)

        for ax in (ax1, ax2, ax3):
            ax.set_facecolor("#1E1F20")
            ax.grid(True, color="#3C4043", linestyle="--", linewidth=0.6, alpha=0.7)
            ax.tick_params(colors="#C4C7C5")
            for spine in ax.spines.values():
                spine.set_color("#3C4043")

        ax1.plot(t, ccts, marker="o", markersize=4, color="#FDD663", linewidth=1.6)
        ax1.set_ylabel("CCT [K]", color="#FDD663", fontweight="bold")
        ax2.plot(t, duvs, marker="o", markersize=4, color="#81C995", linewidth=1.6)
        ax2.axhline(0, color="#8E918F", linestyle=":", linewidth=1.0)
        ax2.set_ylabel("Δuv", color="#81C995", fontweight="bold")

        if len(vis) == 1:
            ax3.plot(t, luxes, marker="o", markersize=5, color=self._measurement_color(vis[0]), linewidth=1.6)
        else:
            ax3.plot(t, luxes, color="#C4C7C5", linewidth=1.4)
            pt_colors = [self._measurement_color(m) for m in vis]
            ax3.scatter(t, luxes, c=pt_colors, s=24 if len(vis) < 80 else 14, zorder=5)

        ax3.set_ylabel("Lux [lx]", color="#C4C7C5", fontweight="bold")
        ax3.set_xlabel("Czas od startu serii [s]", color="#C4C7C5", fontweight="bold")
        for ax in (ax1, ax2):
            ax.tick_params(labelbottom=False)   # oś czasu jest wspólna, liczby pod górnymi wykresami nachodziły na dolne
        self.fig_trend.align_ylabels()

        self._finish_canvas_draw(self.canvas_trend)

    def _ies_data_note(self) -> str:
        total = int(self.ies_candela_matrix.size)
        measured = len(self._ies_measured_cells)
        if measured >= total:
            return f"All {total} candela values measured or entered by hand"
        return (
            f"Candela values: {measured} of {total} measured or entered by hand, "
            f"{total - measured} from beam model (beam {self.spin_ies_beam.value():g} deg, field {self.spin_ies_field.value():g} deg)"
        )

    def _confirm_replacing_measured_cells(self) -> bool:
        if not self._ies_measured_cells:
            return True
        n = len(self._ies_measured_cells)
        answer = QMessageBox.question(
            self,
            t_bi("Candela matrix", "Macierz światłości"),
            t_bi(
                f"The table contains {n} measured or edited values. Replace them with the beam model?",
                f"W tabeli jest {n} zmierzonych lub wpisanych wartości. Zastąpić je modelem wiązki?",
            ),
            QMessageBox.Yes | QMessageBox.No,
            QMessageBox.No,
        )
        return answer == QMessageBox.Yes

    def _rebuild_ies_grid_and_recalculate(self, synthesize: bool = True):
        if not self._confirm_replacing_measured_cells():
            for combo, idx in zip((self.cmb_ies_sym, self.cmb_ies_vstep), self._ies_grid_choice):
                combo.blockSignals(True)
                combo.setCurrentIndex(idx)
                combo.blockSignals(False)
            return
        self._ies_measured_cells.clear()
        self._ies_grid_choice = (self.cmb_ies_sym.currentIndex(), self.cmb_ies_vstep.currentIndex())

        sym_idx = self.cmb_ies_sym.currentIndex()
        if sym_idx == 0:
            self.ies_h_angles = np.array([0.0])
        elif sym_idx == 1:
            self.ies_h_angles = np.array([0.0, 90.0, 180.0, 270.0])
        else:
            self.ies_h_angles = np.arange(0.0, 360.0, 30.0)   # płaszczyznę C = 360° dopisuje eksport

        v_idx = self.cmb_ies_vstep.currentIndex()
        if v_idx == 0:
            self.ies_v_angles = self.ies_builder.auto_vertical_angles(
                float(self.spin_ies_beam.value()), float(self.spin_ies_field.value())
            )
        elif v_idx == 1:
            self.ies_v_angles = np.arange(0.0, 91.0, 5.0)
        elif v_idx == 2:
            self.ies_v_angles = np.arange(0.0, 91.0, 10.0)
        else:
            self.ies_v_angles = np.arange(0.0, 181.0, 10.0)

        if synthesize:
            dist = float(self.spin_ies_dist.value())
            e0 = float(self.spin_ies_e0.value())
            i0_cd = e0 * (dist ** 2)
            beam = float(self.spin_ies_beam.value())
            field = float(self.spin_ies_field.value())
            self.ies_candela_matrix = self.ies_builder.synthesize_beam_matrix(
                center_candela=i0_cd,
                beam_angle_deg=beam,
                field_angle_deg=field,
                v_angles=self.ies_v_angles,
                h_angles=self.ies_h_angles,
            )

        self.table_ies.blockSignals(True)
        self.table_ies.setRowCount(len(self.ies_v_angles))
        self.table_ies.setColumnCount(len(self.ies_h_angles))
        prev_widths = [self.table_ies.columnWidth(c) for c in range(self.table_ies.columnCount())]
        self.table_ies.setVerticalHeaderLabels([f"γ={v:g}°" for v in self.ies_v_angles])
        self.table_ies.setHorizontalHeaderLabels([f"C={h:.0f}°" for h in self.ies_h_angles])
        hdr_ies = self.table_ies.horizontalHeader()
        hdr_ies.setSectionResizeMode(QHeaderView.Interactive)
        hdr_ies.setStretchLastSection(False)
        default_w = 110 if len(self.ies_h_angles) == 1 else 76
        for c_i in range(len(self.ies_h_angles)):
            if c_i < len(prev_widths) and prev_widths[c_i] >= 44:
                self.table_ies.setColumnWidth(c_i, prev_widths[c_i])
            elif c_i < len(self._saved_ies_col_widths) and self._saved_ies_col_widths[c_i] >= 44:
                self.table_ies.setColumnWidth(c_i, self._saved_ies_col_widths[c_i])
            else:
                self.table_ies.setColumnWidth(c_i, default_w)

        for r in range(len(self.ies_v_angles)):
            for c in range(len(self.ies_h_angles)):
                val = self.ies_candela_matrix[c, r]
                it = QTableWidgetItem(f"{val:.1f}")
                it.setTextAlignment(Qt.AlignCenter)
                self.table_ies.setItem(r, c, it)
        self.table_ies.blockSignals(False)

        self._update_ies_polar_plot()

    def _on_ies_table_edited(self, item: QTableWidgetItem):
        r = item.row()
        c = item.column()
        try:
            val = float(item.text().replace(",", ".").replace(" ", ""))
            if not math.isfinite(val):
                raise ValueError(item.text())
        except ValueError:
            # Tekst, który nie jest liczbą, nie może udawać wartości z macierzy
            self.table_ies.blockSignals(True)
            item.setText(f"{self.ies_candela_matrix[c, r]:.1f}")
            self.table_ies.blockSignals(False)
            return
        self.ies_candela_matrix[c, r] = max(0.0, val)
        self._ies_measured_cells.add((c, r))
        self._update_ies_polar_plot()

    def _ies_import_from_last_measurement(self):
        if self.current_result is None:
            QMessageBox.information(self, "Import z pomiaru", "Brak wykonanego pomiaru w bieżącej sesji.")
            return
        res = self.current_result
        self.spin_ies_e0.setValue(max(1.0, res.lux))
        self.ed_ies_lamp.setText(
            f"LED {res.cct:.0f}K | CRI Ra {_fmt_opt(res.ra, '.1f')} (R9 {_fmt_opt(res.cri_samples.get(9), '.0f')}) | TLCI est. {_fmt_opt(res.tlci, '.0f')}"
        )
        self._rebuild_ies_grid_and_recalculate(synthesize=True)
        self.status_bar.showMessage(
            f"Zaktualizowano kreator .IES danymi z '{res.name}' (E0={res.lux:.1f} lx, CCT={res.cct:.0f} K)."
        )

    def _ies_measure_selected_angle_with_c800(self):
        if self._meter_busy() or not self.btn_measure_single.isEnabled():
            self.status_bar.showMessage(t_bi("Stop the current measurement first.", "Najpierw zakończ bieżący pomiar."))
            return
        if self.table_ies.currentRow() < 0 or self.table_ies.currentColumn() < 0:
            self.table_ies.setCurrentCell(0, 0)
        self.gonio_measuring_active = True
        self._gonio_cell = (self.table_ies.currentRow(), self.table_ies.currentColumn())
        self.trigger_single_measurement()

    def _apply_gonio_measurement_to_ies_cell(self, res: MeasurementResult):
        r, c = self._gonio_cell
        if r >= len(self.ies_v_angles) or c >= len(self.ies_h_angles):
            return   # siatka zmieniła się w trakcie pomiaru
        dist = float(self.spin_ies_dist.value())
        candela = res.lux * (dist ** 2)

        self.ies_candela_matrix[c, r] = candela
        self._ies_measured_cells.add((c, r))
        self.table_ies.blockSignals(True)
        it = self.table_ies.item(r, c)
        if it is not None:
            it.setText(f"{candela:.1f}")
            it.setBackground(QColor("#1D3024"))
        self.table_ies.blockSignals(False)

        next_r = r + 1
        next_c = c
        if next_r >= len(self.ies_v_angles):
            next_r = 0
            next_c = (c + 1) % len(self.ies_h_angles)
        self.table_ies.setCurrentCell(next_r, next_c)
        self._update_ies_polar_plot()

    def _update_ies_polar_plot(self):
        calc_lm, peak_cd, beam_deg, field_deg = self.ies_builder.compute_total_lumens_and_angles(
            self.ies_v_angles, self.ies_h_angles, self.ies_candela_matrix
        )
        target_lm = float(self.spin_ies_target_lm.value())
        scale = (target_lm / calc_lm) if (target_lm > 0 and calc_lm > 0) else 1.0
        disp_lm = calc_lm * scale
        disp_peak = peak_cd * scale

        self.lbl_ies_summary.setText(
            f"Peak: {disp_peak:.0f} cd | Strumień: {disp_lm:.0f} lm | "
            f"Beam (50%): {beam_deg:.1f}° | Field (10%): {field_deg:.1f}°"
        )

        self.fig_ies.clear()
        ax = self.fig_ies.add_subplot(111, projection="polar")
        ax.set_facecolor("#1E1F20")
        ax.set_theta_zero_location("S")
        ax.set_theta_direction(1)

        v_rad = np.radians(self.ies_v_angles)
        c0_vals = self.ies_candela_matrix[0, :] * scale
        if len(self.ies_h_angles) >= 3:
            c180_idx = len(self.ies_h_angles) // 2
            c180_vals = self.ies_candela_matrix[c180_idx, :] * scale
        else:
            c180_vals = c0_vals

        theta_full = np.concatenate([v_rad, -v_rad[::-1]])
        r_full = np.concatenate([c0_vals, c180_vals[::-1]])

        pol_col = self._measurement_color(self.current_result) if self.current_result is not None else "#E3E3E3"
        ax.plot(theta_full, r_full, color=pol_col, linewidth=2.0, label="C0–C180 [cd]")
        ax.fill(theta_full, r_full, color=pol_col, alpha=0.20)

        if len(self.ies_h_angles) >= 4:
            q_idx = len(self.ies_h_angles) // 4
            q3_idx = (3 * len(self.ies_h_angles)) // 4
            c90_vals = self.ies_candela_matrix[q_idx, :] * scale
            c270_vals = self.ies_candela_matrix[q3_idx, :] * scale
            r_perp = np.concatenate([c90_vals, c270_vals[::-1]])
            ax.plot(theta_full, r_perp, color="#FDD663", linestyle="--", linewidth=1.6, label="C90–C270 [cd]")

        ax.grid(True, color="#3C4043", linestyle="--", linewidth=0.7)
        ax.tick_params(colors="#C4C7C5", labelsize=8)
        ax.spines["polar"].set_color("#3C4043")
        leg = ax.legend(loc="upper right", facecolor="#1E1F20", edgecolor="#444746", labelcolor="#E3E3E3", fontsize=8)
        leg.get_frame().set_alpha(0.85)

        self._finish_canvas_draw(self.canvas_ies)

    def export_ies_file(self):
        default_name = f"{_sanitize_filename(self.ed_ies_lumcat.text().strip() or self.project_metadata.get('fixture_name') or 'luminaire')}.ies"
        path = self._ask_save_path(
            self, "Zapisz plik fotometryczny IESNA LM-63-2002", default_name, "Pliki fotometryczne IES (*.ies)", ".ies"
        )
        if path is None:
            return

        target_lm = float(self.spin_ies_target_lm.value())
        ies_content = self.ies_builder.build_ies_lm63_string(
            manufacturer=self.ed_ies_manufac.text().strip(),
            lumcat=self.ed_ies_lumcat.text().strip(),
            luminaire=self.ed_ies_luminaire.text().strip(),
            lampcat="LED-MODULE",
            lamp_desc=self.ed_ies_lamp.text().strip(),
            test_id=f"TEST-{datetime.now().strftime('%Y%m%d-%H%M')}",
            test_lab="SekonicLAB",
            v_angles=self.ies_v_angles,
            h_angles=self.ies_h_angles,
            candela_matrix=self.ies_candela_matrix,
            input_watts=float(self.spin_ies_watts.value()),
            width_m=float(self.spin_ies_w.value()),
            length_m=float(self.spin_ies_l.value()),
            height_m=float(self.spin_ies_h.value()),
            target_total_lumens=(target_lm if target_lm > 0 else None),
            data_note=self._ies_data_note(),
        )

        try:
            _atomic_write(path, lambda f: f.write(ies_content), encoding="ascii", errors="replace", newline="")
        except OSError as exc:
            self._show_save_error(self, "Eksport .IES", path, exc)
            return

        self.status_bar.showMessage(f"Zapisano plik fotometryczny IESNA LM-63-2002: {path}")
        QMessageBox.information(
            self,
            "Eksport .IES zakończony",
            f"Plik fotometryczny IESNA:LM-63-2002 został zapisany:\n{path}\n\n"
            "Plik można bezpośrednio zaimportować do Capture, Depence, DIALux, WYSIWYG lub Unreal Engine.",
        )

    def _csv_export_paths(self, chosen: str) -> Tuple[Path, List[Tuple[Path, MeasurementResult]]]:
        """Plik SL_ ze wszystkimi pomiarami i pliki w układzie GL Optics, w którym na jeden plik przypada jeden pomiar."""
        folder, stem = Path(chosen).parent, Path(chosen).stem
        if stem.lower().startswith("sl_") and len(stem) > 3:
            stem = stem[3:]
        gl_files: List[Tuple[Path, MeasurementResult]] = []
        used = {f"sl_{stem}".lower()}
        for m in self.measurements:
            base = stem if len(self.measurements) == 1 else f"{stem}_{_sanitize_filename(m.name)[:80]}"
            name, n = base, 2
            while name.lower() in used:
                name, n = f"{base}_{n}", n + 1
            used.add(name.lower())
            gl_files.append((folder / f"{name}.csv", m))
        return folder / f"SL_{stem}.csv", gl_files

    def export_csv(self) -> bool:
        if not self.measurements:
            QMessageBox.information(self, "Eksport CSV", "Brak pomiarów do wyeksportowania.")
            return False
        csv_fallback = f"sekoniclab_seria_{datetime.now().strftime('%Y%m%d_%H%M%S')}"
        csv_default = (
            f"{resolve_export_filename_template('%Nazwa projektu_%DataCzas', self, self.current_result, count=len(self.measurements), fallback_stem=csv_fallback)}.csv"
        )
        title = t_bi("Save CSV (GL Optics + SL_)", "Zapisz CSV (GL Optics + SL_)")
        path = self._ask_save_path(self, title, csv_default, "Pliki CSV (*.csv)", ".csv")
        if path is None:
            return False
        sl_path, gl_files = self._csv_export_paths(path)
        # O plik wybrany w oknie pytało już okno zapisu
        existing = [p for p in [sl_path, *(p for p, _ in gl_files)] if p != Path(path) and p.exists()]
        if existing:
            shown = "\n".join(p.name for p in existing[:8]) + ("\n…" if len(existing) > 8 else "")
            answer = QMessageBox.question(
                self,
                title,
                t_bi(
                    f"These files already exist in {sl_path.parent}:\n{shown}\n\nReplace them?",
                    f"Te pliki już istnieją w folderze {sl_path.parent}:\n{shown}\n\nZastąpić je?",
                ),
                QMessageBox.Yes | QMessageBox.No,
                QMessageBox.No,
            )
            if answer != QMessageBox.Yes:
                return False

        meta_headers = [
            "Nr",
            "Name",
            "Visible",
            "Color_HEX",
            "Timestamp",
            "Elapsed_s",
            "QA_Status",
            "Source",
            "Illuminance_lx",
            "Y_vs_Baseline",
            "Illuminance_fc",
            "Irradiance_mW_m2",
            "PPFD_umol_m2_s",
            "ePPFD_umol_m2_s",
            "Melanopic_EDI_lx",
            "MP_Ratio",
            "SP_Ratio",
            "CCT_K",
            "CCI",
            "Duv",
            "Peak_nm",
            "Centroid_nm",
            "Dominant_nm",
            "Purity_pct",
            "FWHM_nm",
            "CIE_x",
            "CIE_y",
            "CIE_u_prime",
            "CIE_v_prime",
            "CRI_Ra",
        ] + [f"CRI_R{i}" for i in range(1, 16)] + [
            "TLCI_est",
            "SSIt",
            "SSId",
            "SSI_vs_Baseline",
            "TM30_Rf",
            "TM30_Rg",
        ] + [f"TM30_Rcs_h{j}" for j in range(1, 17)]
        wl_headers = [f"{int(w)}nm" for w in WAVELENGTHS]

        def _write_rows(f):
            writer = csv.writer(f, delimiter=";", quoting=csv.QUOTE_MINIMAL, lineterminator="\n")
            writer.writerow(meta_headers + wl_headers)
            for m in self.measurements:
                row_meta = [
                    str(m.index),
                    _csv_safe_cell(m.name),
                    "1" if m.visible else "0",
                    _csv_safe_cell(_safe_hex_color(self._measurement_color(m))),
                    _csv_safe_cell(m.timestamp),
                    f"{_finite_float(m.elapsed_s):.3f}",
                    qa_label(m),
                    _csv_safe_cell(m.source_label),
                    f"{_finite_float(m.lux):.3f}",
                    _fmt_opt(self._compute_y_ratio_vs_baseline(m), ".5f", ""),
                    f"{_finite_float(m.foot_candles):.3f}",
                    f"{_finite_float(m.irradiance_mw_m2):.3f}",
                    f"{_finite_float(m.ppfd):.3f}",
                    f"{_finite_float(m.eppfd):.3f}",
                    f"{_finite_float(m.melanopic_edi_lx):.3f}",
                    f"{_finite_float(m.mp_ratio):.4f}",
                    f"{_finite_float(m.sp_ratio):.4f}",
                    f"{_finite_float(m.cct):.2f}",
                    _csv_safe_cell(m.cci_text),
                    f"{_finite_float(m.duv):.6f}",
                    f"{_finite_float(m.peak_wl):.1f}",
                    f"{_finite_float(m.centroid_wl):.1f}",
                    f"{_finite_float(m.dominant_wl):.1f}",
                    f"{_finite_float(m.excitation_purity_pct):.2f}",
                    f"{_finite_float(m.fwhm_nm):.1f}",
                    f"{_finite_float(m.cie_x):.6f}",
                    f"{_finite_float(m.cie_y):.6f}",
                    f"{_finite_float(m.cie_u_prime):.6f}",
                    f"{_finite_float(m.cie_v_prime):.6f}",
                    _fmt_opt(m.ra, ".2f", ""),
                ] + [_fmt_opt(m.cri_samples.get(i), ".2f", "") for i in range(1, 16)] + [
                    _fmt_opt(m.tlci, ".2f", ""),
                    _fmt_opt(m.ssit, ".2f", ""),
                    _fmt_opt(m.ssid, ".2f", ""),
                    _fmt_opt(m.ssi_ref, ".2f", ""),
                    _fmt_opt(m.tm30_rf, ".2f", ""),
                    _fmt_opt(m.tm30_rg, ".2f", ""),
                ] + [f"{_finite_float(v):.4f}" for v in m.tm30_rcs]
                row_spd = [f"{_finite_float(val):.8e}" for val in m.spd]
                writer.writerow(row_meta + row_spd)

        target = sl_path
        try:
            _atomic_write(target, _write_rows, encoding="utf-8-sig", newline="")
            for target, m in gl_files:
                _atomic_write(target, lambda f, m=m: write_gl_csv(f, m), encoding="utf-8-sig", newline="")
        except OSError as exc:
            self._show_save_error(self, "Eksport CSV", str(target), exc)
            return False

        self._dirty_data = False
        self._update_session_summary_ui()
        self.status_bar.showMessage(t_bi(
            f"Saved {sl_path.name} and GL Optics files ({len(gl_files)}) in: {sl_path.parent}",
            f"Zapisano {sl_path.name} i pliki w układzie GL Optics ({len(gl_files)}) w folderze: {sl_path.parent}",
        ))
        return True

    def export_mmg(self):
        """Zapisuje pomiary do pliku MMG programu GL SpectroSoft: całą sesję albo tylko bieżący pomiar."""
        if not self.measurements:
            QMessageBox.information(self, "Eksport MMG", t_bi("No measurements to export.", "Brak pomiarów do wyeksportowania."))
            return
        chosen = list(self.measurements)
        if len(chosen) > 1 and self.current_result is not None:
            box = QMessageBox(self)
            box.setIcon(QMessageBox.Question)
            box.setWindowTitle(t_bi("Export MMG", "Eksport MMG"))
            box.setText(t_bi("What should the MMG file contain?", "Co ma zawierać plik MMG?"))
            btn_all = box.addButton(t_bi(f"All measurements ({len(chosen)})", f"Wszystkie pomiary ({len(chosen)})"), QMessageBox.AcceptRole)
            btn_one = box.addButton(t_bi("Only the current measurement", "Tylko bieżący pomiar"), QMessageBox.AcceptRole)
            box.addButton(t_bi("Cancel", "Anuluj"), QMessageBox.RejectRole)
            box.setDefaultButton(btn_all)
            box.exec()
            if box.clickedButton() == btn_one:
                chosen = [self.current_result]
            elif box.clickedButton() != btn_all:
                return
        # Nazwy jak w GL Optic: grupa ma samą datę pierwszego pomiaru, pojedynczy pomiar literę "m" przed datą
        default = f"{'m' if len(chosen) == 1 else ''}{_gl_file_date(chosen[0])}.mmg"
        path = self._ask_save_path(
            self, t_bi("Save MMG (GL Optics)", "Zapisz MMG (GL Optics)"), default, "GL SpectroSoft (*.mmg)", ".mmg"
        )
        if path is None:
            return
        xml_str = build_gl_mmg_xml([(m, _safe_hex_color(self._measurement_color(m))) for m in chosen])
        try:
            _atomic_write(path, lambda f: f.write(xml_str), newline="")
        except OSError as exc:
            self._show_save_error(self, "Eksport MMG", path, exc)
            return
        self.status_bar.showMessage(t_bi(f"Saved MMG file ({len(chosen)}): {path}", f"Zapisano plik MMG, pomiarów: {len(chosen)}: {path}"))

    def export_spdx(self):
        if self.current_result is None:
            QMessageBox.information(self, "Eksport .SPDX", "Najpierw wykonaj pomiar widma.")
            return
        spdx_default = f"{resolve_export_filename_template('%Nazwa pomiaru_%CCT [K]K', self, self.current_result, fallback_stem=f'{self.current_result.name}_{self.current_result.cct:.0f}K')}.spdx"
        path = self._ask_save_path(
            self, "Zapisz widmo w standardzie IES TM-27-14 (.spdx)", spdx_default, "Pliki widmowe IES TM-27-14 (*.spdx)", ".spdx"
        )
        if path is None:
            return
        xml_str = self.ies_builder.build_spdx_tm27_xml(self.current_result)
        try:
            _atomic_write(path, lambda f: f.write(xml_str))
        except OSError as exc:
            self._show_save_error(self, "Eksport .SPDX", path, exc)
            return
        self.status_bar.showMessage(f"Zapisano plik widmowy IES TM-27-14 (.spdx): {path}")


    def export_json(self, _checked: bool = False, *, path_override: Optional[str] = None) -> bool:
        """Zapisuje pełny projekt JSON (metadane projektu i lampy + wszystkie pomiary)."""
        if isinstance(_checked, (str, Path)) and path_override is None:
            path_override = str(_checked)
        if not isinstance(path_override, (str, Path)) or not str(path_override).strip():
            path_override = None

        if path_override is None:
            json_fallback = f"sekoniclab_projekt_{datetime.now().strftime('%Y%m%d_%H%M%S')}"
            default_stem = resolve_export_filename_template(
                "%Nazwa projektu_%DataCzas",
                self,
                self.current_result,
                count=len(self.measurements),
                fallback_stem=json_fallback,
            )
            path = self._ask_save_path(
                self, "Zapisz projekt (metadane + pomiary) do JSON", f"{default_stem}.json", "Pliki JSON (*.json)", ".json"
            )
            if path is None:
                return False
        else:
            path = str(path_override)
            Path(path).parent.mkdir(parents=True, exist_ok=True)

        meas_payload = []
        for m in self.measurements:
            d = asdict(m)
            d["color"] = self._measurement_color(m)
            if np.array_equal(m.wavelengths, WAVELENGTHS):
                d.pop("wavelengths")   # siatka 380–780 nm co 1 nm jest domyślna przy wczytywaniu
            else:
                d["wavelengths"] = m.wavelengths.tolist()
            d["spd"] = m.spd.tolist()
            d["tm30_rcs"] = m.tm30_rcs.tolist()
            d["tm30_rhs"] = m.tm30_rhs.tolist()
            d["tm30_rfs"] = m.tm30_rfs.tolist()
            meas_payload.append(d)

        project_doc = {
            "format": "SekonicLAB_Project",
            "version": 2,
            "app_version": APP_VERSION,
            "saved_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
            "project_metadata": dict(self.project_metadata),
            "baseline_index": self.baseline_result.index if self.baseline_result is not None else None,
            "measurements": meas_payload,
        }

        try:
            _atomic_write(path, lambda f: json.dump(project_doc, f, ensure_ascii=False, separators=(",", ":")))
        except OSError as exc:
            self._show_save_error(self, "Zapis projektu JSON", path, exc)
            return False

        self._dirty_data = False
        self._update_session_summary_ui()
        self.status_bar.showMessage(f"Zapisano projekt JSON do: {path}")
        return True

    def _import_progress(self, total: int) -> QProgressDialog:
        dlg = QProgressDialog(t_bi("Loading measurements…", "Wczytywanie pomiarów…"), t_bi("Cancel", "Anuluj"), 0, max(1, total), self)
        dlg.setWindowModality(Qt.WindowModal)
        dlg.setMinimumDuration(700)
        return dlg

    @staticmethod
    def _advance_import(dlg: QProgressDialog, value: int):
        dlg.setValue(value)
        if dlg.wasCanceled():
            raise _ImportCancelled()

    def _update_from_old_version(self, res: MeasurementResult) -> bool:
        """
        Projekty zapisane przed wersją 1.0.8 mają błędne Rcs, R13/R15 i wartości melanopowe.
        Widmo w pliku jest poprawne, więc te pola liczymy z niego od nowa.
        """
        if not np.any(res.spd > 0):
            return False
        fresh = self.engine.analyze(
            wavelengths=res.wavelengths,
            spd_raw=res.spd,
            index=res.index,
            elapsed_s=res.elapsed_s,
            source_label=res.source_label,
            reference_lux=res.lux if res.lux > 0 else None,
            name=res.name,
        )
        for field_name in ("melanopic_edi_lx", "mp_ratio", "ra", "cri_samples", "tm30_rf", "tm30_rg", "tm30_rcs", "tm30_rhs", "tm30_rfs"):
            setattr(res, field_name, getattr(fresh, field_name))
        return True

    def import_measurements(
        self,
        _checked: bool = False,
        *,
        path_override: Optional[str] = None,
        file_filter: Optional[str] = None,
    ):
        if isinstance(_checked, (str, Path)) and path_override is None:
            path_override = str(_checked)
        if not isinstance(path_override, (str, Path)) or not str(path_override).strip():
            path_override = None

        if path_override is None:
            flt = file_filter or "Pliki pomiarowe (*.json *.csv);;Pliki JSON (*.json);;Pliki CSV (*.csv)"
            proj_dir = self._get_project_export_dir(create=False)
            start_dir = str(proj_dir) if proj_dir.exists() else str(self._get_export_base_dir())
            path, _ = QFileDialog.getOpenFileName(
                self,
                "Importuj projekt JSON lub pomiary (JSON / CSV)",
                start_dir,
                flt,
            )
            if not path:
                return
        else:
            path = str(path_override)

        had_measurements = bool(self.measurements)
        self._import_updated_count = 0
        try:
            p_imp = Path(path)
            if p_imp.stat().st_size > MAX_PROJECT_FILE_BYTES:
                raise ValueError(f"Plik przekracza maksymalny bezpieczny rozmiar importu ({MAX_PROJECT_FILE_BYTES // (1024 * 1024)} MB).")
            ext = p_imp.suffix.lower()
            if ext == ".json":
                imported, loaded_meta, loaded_base_idx = self._import_from_json(path)
            elif ext == ".csv":
                imported = self._import_from_csv(path)
                loaded_meta, loaded_base_idx = None, None
            else:
                raise ValueError(f"Nieobsługiwane rozszerzenie pliku: {ext}")
        except _ImportCancelled:
            self.status_bar.showMessage(t_bi("Import cancelled.", "Przerwano import."))
            return
        except MemoryError:
            QMessageBox.critical(self, "Błąd importu", "Plik jest zbyt duży dla dostępnej pamięci.")
            return
        except Exception as exc:
            if path_override is None:
                QMessageBox.critical(self, "Błąd importu", f"Nie udało się wczytać pliku:\n{exc}")
            return

        if isinstance(loaded_meta, dict) and loaded_meta:
            for k in self._default_project_metadata().keys():
                if k == "logo_path":
                    # Ze względów bezpieczeństwa nie ładujemy automatycznie arbitralnej ścieżki lokalnej z zewnętrznego pliku JSON
                    continue
                if k in loaded_meta:
                    self.project_metadata[k] = loaded_meta[k]
            self._apply_project_metadata_to_ui()

        if not imported and not loaded_meta:
            if path_override is None:
                QMessageBox.information(self, "Import", "Nie znaleziono poprawnych pomiarów w pliku.")
            return

        self.table.setUpdatesEnabled(False)
        try:
            for m in imported:
                self.measurements.append(m)
                self._append_measurement_rows(m)
        finally:
            self.table.setUpdatesEnabled(True)

        if loaded_base_idx is not None and imported:
            for m in imported:
                if getattr(m, "_orig_index", None) == loaded_base_idx:
                    self.baseline_result = m
                    self._update_baseline_button_ui()
                    self._rebuild_measurement_views(select_index=m.index)
                    break

        # Zapisany stan to tylko projekt wczytany do pustej sesji i bez przeliczeń. Każda inna treść jest nowa.
        self._dirty_data = had_measurements or not loaded_meta or self._import_updated_count > 0
        self._last_saved_mono = None
        self._update_manager_header()
        self._dirty_tabs.add(4)
        if imported:
            self._display_measurement(imported[-1], immediate=True)
        self._update_session_summary_ui()
        note = ""
        if self._import_updated_count:
            note = t_bi(
                f" | Rcs, R1–R15 and melanopic values recalculated from the spectrum for {self._import_updated_count} (file from an older version)",
                f" | Przeliczono z widma Rcs, R1–R15 i wartości melanopowe: {self._import_updated_count} (plik ze starszej wersji)",
            )
        self.status_bar.showMessage(t_bi(
            f"Imported {len(imported)} measurements from: {path}", f"Zaimportowano {len(imported)} pomiarów z: {path}",
        ) + note)

    def _import_from_json(self, path: str) -> Tuple[List[MeasurementResult], Optional[dict], Optional[int]]:
        with open(path, "r", encoding="utf-8-sig") as f:
            payload = json.load(f)

        loaded_meta = None
        loaded_base_idx = None
        if isinstance(payload, dict) and "measurements" in payload:
            loaded_meta = payload.get("project_metadata") if isinstance(payload.get("project_metadata"), dict) else None
            loaded_base_idx = payload.get("baseline_index")
            entries = payload.get("measurements") or []
        elif isinstance(payload, dict):
            entries = [payload]
        elif isinstance(payload, list):
            entries = payload
        else:
            raise ValueError("Plik JSON powinien zawierać obiekt projektu lub listę pomiarów.")

        if not isinstance(entries, list):
            raise ValueError("Pole 'measurements' w pliku JSON powinno być listą.")
        if len(entries) > MAX_IMPORT_MEASUREMENTS:
            raise ValueError(f"Plik JSON zawiera zbyt wiele pomiarów ({len(entries)} > {MAX_IMPORT_MEASUREMENTS}).")

        from_old_version = not (isinstance(payload, dict) and payload.get("app_version"))
        results: List[MeasurementResult] = []
        progress = self._import_progress(len(entries))
        for entry_no, entry in enumerate(entries):
            self._advance_import(progress, entry_no)
            if not isinstance(entry, dict):
                continue
            try:
                wls = np.asarray(entry.get("wavelengths", WAVELENGTHS), dtype=float).ravel()
                spd = np.asarray(entry.get("spd", np.zeros_like(WAVELENGTHS)), dtype=float).ravel()
            except Exception:
                wls = WAVELENGTHS.copy()
                spd = np.zeros_like(WAVELENGTHS)
            if wls.size == 0 or spd.size == 0 or wls.size != spd.size or wls.size > 5000:
                wls = WAVELENGTHS.copy()
                spd = np.zeros_like(WAVELENGTHS)
            else:
                spd = np.maximum(np.where(np.isfinite(spd), spd, 0.0), 0.0)
                if not np.array_equal(wls, WAVELENGTHS):
                    # Reszta programu zakłada siatkę 380–780 nm co 1 nm i rosnące długości fali
                    good = np.isfinite(wls)
                    order = np.argsort(wls[good], kind="stable")
                    wls, spd = wls[good][order], spd[good][order]
                    spd = np.interp(WAVELENGTHS, wls, spd, left=0.0, right=0.0) if wls.size else np.zeros(len(WAVELENGTHS))
                    wls = WAVELENGTHS.copy()

            orig_idx = entry.get("index")
            idx = self._alloc_measurement_id()
            cri_raw = entry.get("cri_samples", {}) if isinstance(entry.get("cri_samples"), dict) else {}
            cri_samples = {}
            for k, v in cri_raw.items():
                fv = _safe_float(v)
                if fv is not None and math.isfinite(fv):
                    try:
                        ik = int(k)
                        if 1 <= ik <= 15:
                            cri_samples[ik] = fv
                    except Exception:
                        continue
            xyz_raw = entry.get("XYZ", (0.0, 0.0, 0.0))
            if not isinstance(xyz_raw, (list, tuple)):
                xyz_raw = (0.0, 0.0, 0.0)
            xyz_tuple = (
                _finite_float(xyz_raw[0], 0.0) if len(xyz_raw) > 0 else 0.0,
                _finite_float(xyz_raw[1], 0.0) if len(xyz_raw) > 1 else 0.0,
                _finite_float(xyz_raw[2], 0.0) if len(xyz_raw) > 2 else 0.0,
            )
            cie_x = _finite_float(entry.get("cie_x", 0.3127), 0.3127)
            cie_y = _finite_float(entry.get("cie_y", 0.3290), 0.3290)
            col_hex = _safe_hex_color(entry.get("color"), fallback=self.engine.xy_to_hex(cie_x, cie_y))

            def _opt_finite(v):
                fv = _safe_float(v)
                return fv if (fv is not None and math.isfinite(fv)) else None

            res = MeasurementResult(
                index=idx,
                timestamp=str(entry.get("timestamp", datetime.now().strftime("%Y-%m-%d %H:%M:%S.000")))[:64],
                elapsed_s=_finite_float(entry.get("elapsed_s", 0.0), 0.0),
                source_label=str(entry.get("source_label", "Import JSON"))[:120],
                wavelengths=wls,
                spd=spd,
                lux=_finite_float(entry.get("lux", 0.0), 0.0),
                foot_candles=_finite_float(entry.get("foot_candles", 0.0), 0.0),
                irradiance_mw_m2=_finite_float(entry.get("irradiance_mw_m2", 0.0), 0.0),
                ppfd=_finite_float(entry.get("ppfd", 0.0), 0.0),
                eppfd=_finite_float(entry.get("eppfd", 0.0), 0.0),
                band_blue_pct=_finite_float(entry.get("band_blue_pct", 0.0), 0.0),
                band_green_pct=_finite_float(entry.get("band_green_pct", 0.0), 0.0),
                band_red_pct=_finite_float(entry.get("band_red_pct", 0.0), 0.0),
                band_far_red_pct=_finite_float(entry.get("band_far_red_pct", 0.0), 0.0),
                melanopic_edi_lx=_finite_float(entry.get("melanopic_edi_lx", 0.0), 0.0),
                mp_ratio=_finite_float(entry.get("mp_ratio", 0.0), 0.0),
                sp_ratio=_finite_float(entry.get("sp_ratio", 0.0), 0.0),
                cct=_finite_float(entry.get("cct", 5600.0), 5600.0),
                duv=_finite_float(entry.get("duv", 0.0), 0.0),
                cci_text=str(entry.get("cci_text", "0"))[:24],
                cci_numeric=_finite_float(entry.get("cci_numeric", 0.0), 0.0),
                peak_wl=_finite_float(entry.get("peak_wl", 550.0), 550.0),
                centroid_wl=_finite_float(entry.get("centroid_wl", 550.0), 550.0),
                dominant_wl=_finite_float(entry.get("dominant_wl", 550.0), 550.0),
                excitation_purity_pct=_finite_float(entry.get("excitation_purity_pct", 0.0), 0.0),
                fwhm_nm=_finite_float(entry.get("fwhm_nm", 0.0), 0.0),
                cie_x=cie_x,
                cie_y=cie_y,
                cie_u_prime=_finite_float(entry.get("cie_u_prime", 0.2), 0.2),
                cie_v_prime=_finite_float(entry.get("cie_v_prime", 0.47), 0.47),
                XYZ=xyz_tuple,
                ra=_opt_finite(entry.get("ra")),
                cri_samples=cri_samples,
                tlci=_opt_finite(entry.get("tlci")),
                ssit=_opt_finite(entry.get("ssit")),
                ssid=_opt_finite(entry.get("ssid")),
                ssi_ref=_opt_finite(entry.get("ssi_ref")),
                tm30_rf=_opt_finite(entry.get("tm30_rf")),
                tm30_rg=_opt_finite(entry.get("tm30_rg")),
                tm30_rcs=_to_16_bin_array(entry.get("tm30_rcs")),
                tm30_rhs=_to_16_bin_array(entry.get("tm30_rhs")),
                tm30_rfs=_to_16_bin_array(entry.get("tm30_rfs")),
                qa_pass=entry.get("qa_pass"),
                qa_reasons=str(entry.get("qa_reasons", ""))[:500],
                status_note=str(entry.get("status_note", ""))[:200],
                metric_notes=str(entry.get("metric_notes", ""))[:300],
                name=str(entry.get("name") or f"Import #{idx}")[:160],
                visible=bool(entry.get("visible", True)),
                color=col_hex,
                gl_data=load_gl_data(entry.get("gl_data")),
            )
            res._orig_index = orig_idx
            if from_old_version and self._update_from_old_version(res):
                self._import_updated_count += 1
            passed, reasons = self._evaluate_qa(res)
            res.qa_pass = passed
            res.qa_reasons = reasons
            results.append(res)
        progress.setValue(progress.maximum())
        return results, loaded_meta, loaded_base_idx

    def _import_from_csv(self, path: str) -> List[MeasurementResult]:
        results: List[MeasurementResult] = []
        raw_text = None
        for enc in ("utf-8-sig", "cp1250", "latin-1"):
            try:
                raw_text = Path(path).read_text(encoding=enc)
                break
            except UnicodeDecodeError:
                continue
        if raw_text is None:
            raise ValueError("Nie udało się zdekodować pliku CSV.")
        if raw_text.lstrip('";').startswith("GL_SpectroSoft"):
            raise ValueError(t_bi(
                "This CSV has the GL Optics layout. To read measurements back, choose the file starting with SL_.",
                "Ten plik CSV ma układ GL Optics. Aby wczytać pomiary, wybierz plik zaczynający się od SL_.",
            ))

        sample = raw_text[:4096]
        delim = ";" if sample.count(";") >= sample.count(",") else ","
        with io.StringIO(raw_text, newline="") as f:
            reader = csv.DictReader(f, delimiter=delim)
            raw_fields = list(reader.fieldnames or [])
            norm_map: Dict[str, str] = {}
            for fn in raw_fields:
                if fn is None:
                    continue
                norm_map[fn.strip().lower().replace(" ", "")] = fn

            wl_col_keys: List[Optional[str]] = []
            for w in WAVELENGTHS:
                wi = int(w)
                matched = (
                    norm_map.get(f"{wi}nm")
                    or norm_map.get(f"{wi}.0nm")
                    or norm_map.get(f"{wi}")
                )
                wl_col_keys.append(matched)

            def _get_field(row_d: dict, *aliases: str) -> Optional[str]:
                for al in aliases:
                    orig_k = norm_map.get(al.strip().lower().replace(" ", ""))
                    if orig_k is not None and row_d.get(orig_k) is not None:
                        return str(row_d.get(orig_k))
                return None

            progress = self._import_progress(raw_text.count("\n"))
            for row_no, row in enumerate(reader):
                self._advance_import(progress, min(row_no, progress.maximum() - 1))
                if len(results) >= MAX_IMPORT_MEASUREMENTS:
                    raise ValueError(f"Plik CSV przekracza bezpieczny limit liczby pomiarów ({MAX_IMPORT_MEASUREMENTS}).")
                spd_vals = [_safe_float(row.get(k)) if k is not None else None for k in wl_col_keys]
                if not any(v is not None and math.isfinite(v) for v in spd_vals):
                    continue
                spd_arr = np.array([v if (v is not None and math.isfinite(v) and v >= 0.0) else 0.0 for v in spd_vals], dtype=float)
                idx = self._alloc_measurement_id()
                name = _csv_unescape_cell((_get_field(row, "Name", "Nazwa pomiaru", "Nazwa") or f"Import #{idx}").strip())[:160]
                elapsed = _finite_float(_safe_float(_get_field(row, "Elapsed_s", "dt", "Δt [s]")) or 0.0, 0.0)
                src_lbl = _csv_unescape_cell((_get_field(row, "Source", "Źródło") or "Import CSV").strip())[:120]
                native_lux_raw = _safe_float(_get_field(row, "Illuminance_lx", "Lux", "Lux [lx]"))
                native_lux = native_lux_raw if (native_lux_raw is not None and math.isfinite(native_lux_raw) and native_lux_raw > 0) else None

                res = self.engine.analyze(
                    wavelengths=WAVELENGTHS.copy(),
                    spd_raw=spd_arr,
                    index=idx,
                    elapsed_s=elapsed,
                    source_label=src_lbl,
                    reference_lux=native_lux,
                    name=name,
                )
                stamp = (_get_field(row, "Timestamp") or "").strip()
                try:
                    datetime.fromisoformat(stamp)
                    res.timestamp = stamp
                except ValueError:
                    pass   # brak daty w pliku: zostaje chwila importu
                vis_str = str(row.get("Visible", "1")).strip().lower()
                res.visible = vis_str not in ("0", "false", "no")
                hex_in = str(row.get("Color_HEX") or "").strip()
                if _HEX_COLOR_RE.match(hex_in):
                    res.color = hex_in.upper()
                passed, reasons = self._evaluate_qa(res)
                res.qa_pass = passed
                res.qa_reasons = reasons
                results.append(res)
            progress.setValue(progress.maximum())
        return results

    def export_to_google_sheets(self):
        if not self.measurements:
            QMessageBox.information(self, "Eksport do Google Sheets", "Brak pomiarów do wysłania.")
            return

        cfg_path = _app_base_dir() / "gsheets_config.json"
        saved_url = ""
        try:
            gs_cfg = _safe_read_json_file(cfg_path, max_bytes=MAX_CONFIG_FILE_BYTES)
            if isinstance(gs_cfg, dict):
                saved_url = str(gs_cfg.get("webapp_url") or "")
        except Exception:
            saved_url = ""

        url, ok = QInputDialog.getText(
            self,
            "Eksport do Arkuszy Google",
            "Wklej URL wdrożonego Google Apps Script Web App (.../exec):",
            text=saved_url,
        )
        if not ok or not url.strip():
            return
        try:
            url = _require_https_url(url)
        except ValueError as exc:
            QMessageBox.warning(self, t_bi("Google Sheets Export", "Eksport do Google Sheets"), str(exc))
            return

        gs_host = (urllib.parse.urlparse(url).hostname or "").lower()
        is_google_host = (
            gs_host == "script.google.com"
            or gs_host.endswith(".script.google.com")
            or gs_host == "script.googleusercontent.com"
            or gs_host.endswith(".googleusercontent.com")
        )
        if not is_google_host:
            ans = QMessageBox.warning(
                self,
                t_bi("External Destination Warning", "Ostrzeżenie — zewnętrzny serwer"),
                t_bi(
                    f"The URL host '{gs_host}' is not a Google Apps Script domain (script.google.com).\n"
                    "Are you sure you want to send your measurement data to this server?",
                    f"Domena '{gs_host}' nie należy do Google Apps Script (script.google.com).\n"
                    "Czy na pewno chcesz wysłać swoje dane pomiarowe na ten serwer?",
                ),
                QMessageBox.Yes | QMessageBox.No,
                QMessageBox.No,
            )
            if ans != QMessageBox.Yes:
                return

        try:
            cfg_path.write_text(json.dumps({"webapp_url": url}, indent=2), encoding="utf-8")
        except Exception:
            pass

        to_send = self._visible_measurements() or self.measurements
        headers = [
            "Nr", "Name", "Timestamp", "Color_HEX", "QA_Status",
            "Illuminance_lx", "Irradiance_mW_m2", "Y_vs_Baseline",
            "CCT_K", "CCI", "Duv",
            "CIE_x", "CIE_y", "CIE_u_prime", "CIE_v_prime",
            "CRI_Ra", "CRI_R9", "TLCI_est", "SSIt", "SSId",
            "TM30_Rf", "TM30_Rg", "PPFD_umol_m2_s", "Melanopic_EDI_lx",
            "Peak_nm", "Dominant_nm", "FWHM_nm",
        ]
        rows = []
        for m in to_send:
            yr = self._compute_y_ratio_vs_baseline(m)
            rows.append([
                m.index, _csv_safe_cell(m.name), m.timestamp, self._measurement_color(m),
                qa_label(m),
                round(m.lux, 2), round(m.irradiance_mw_m2, 2),
                round(yr, 5) if yr is not None else "",
                round(m.cct, 1), m.cci_text, round(m.duv, 5),
                round(m.cie_x, 5), round(m.cie_y, 5), round(m.cie_u_prime, 5), round(m.cie_v_prime, 5),
                round(m.ra, 1) if m.ra is not None else "",
                round(m.cri_samples[9], 1) if 9 in m.cri_samples else "",
                round(m.tlci, 1) if m.tlci is not None else "",
                round(m.ssit, 1) if m.ssit is not None else "",
                round(m.ssid, 1) if m.ssid is not None else "",
                round(m.tm30_rf, 1) if m.tm30_rf is not None else "",
                round(m.tm30_rg, 1) if m.tm30_rg is not None else "",
                round(m.ppfd, 2), round(m.melanopic_edi_lx, 2),
                round(m.peak_wl, 1), round(m.dominant_wl, 1), round(m.fwhm_nm, 1),
            ])

        payload = json.dumps({
            "sheetName": "Pomiary C-800",
            "headers": headers,
            "rows": rows,
        }).encode("utf-8")
        req = urllib.request.Request(
            url,
            data=payload,
            headers={"Content-Type": "application/json"},
            method="POST",
        )
        def _send() -> str:
            with _https_urlopen(req, timeout=20) as resp:
                return resp.read(65536).decode("utf-8", errors="replace")

        self.status_bar.showMessage(t_bi("Sending to Google Sheets…", "Wysyłanie do Google Sheets…"))
        self._run_background(
            _send,
            lambda body: self._on_sheets_sent(len(rows), body),
            self._on_sheets_failed,
            busy_widgets=(self.btn_export_gsheets,),
        )

    def _on_sheets_sent(self, count: int, body: str):
        # Apps Script odpowiada kodem 200 także wtedy, gdy skrypt zgłosił błąd albo pokazał stronę logowania
        text = body.strip()
        looks_like_page = text[:1] == "<"
        reports_error = False
        try:
            answer = json.loads(text)
            if isinstance(answer, dict):
                status = str(answer.get("status") or answer.get("result") or "").lower()
                reports_error = bool(answer.get("error")) or status in ("error", "fail", "failed") or answer.get("ok") is False
        except ValueError:
            pass
        failed = looks_like_page or reports_error
        shown = t_bi("(the server returned a web page, not a confirmation)", "(serwer zwrócił stronę WWW, a nie potwierdzenie)") if looks_like_page else text[:1500]
        title = t_bi("Google Sheets Export", "Eksport do Google Sheets")
        if failed:
            msg = t_bi(
                f"The data was sent, but the script did not confirm saving it. Check the spreadsheet.\nAnswer: {shown}",
                f"Dane wysłano, ale skrypt nie potwierdził zapisu. Sprawdź arkusz.\nOdpowiedź: {shown}",
            )
        else:
            msg = t_bi(
                f"Sent {count} measurements to Google Sheets.\nAnswer: {shown}",
                f"Wysłano {count} pomiarów do Arkusza Google.\nOdpowiedź: {shown}",
            )
        self._show_plain(QMessageBox.Warning if failed else QMessageBox.Information, title, msg)
        self.status_bar.showMessage(msg.splitlines()[0])

    def _on_sheets_failed(self, err: str):
        self.status_bar.showMessage(t_bi("Google Sheets export failed.", "Nie wysłano danych do Google Sheets."))
        QMessageBox.critical(self, "Błąd eksportu do Google Sheets", f"Nie udało się wysłać danych:\n{err}")

    def open_report_designer(self):
        """Przełącza prawy panel inspektora na kategorię 4 (Raporty) i odświeża podgląd."""
        self.flush_dirty_charts(sync=True)
        if hasattr(self, "inspector_nav"):
            self.inspector_nav.setCurrentRow(3)
        if hasattr(self, "report_widget"):
            self.report_widget.refresh_preview()

    def _refresh_kpi_grid_layout(self):
        if not hasattr(self, "_kpi_grid"):
            return
        for _, card, _ in self._kpi_tiles_meta:
            self._kpi_grid.removeWidget(card)
            card.hide()

        meta_map = {k: (card, col_cols) for k, card, col_cols in self._kpi_tiles_meta}
        visible_cards: List[MetricCard] = []
        sync_tbl = hasattr(self, "chk_kpi_sync_table") and self.chk_kpi_sync_table.isChecked()
        has_tbl = hasattr(self, "table")
        col_cnt = self.table.columnCount() if has_tbl else 0
        for k in self._kpi_order:
            card, col_cols = meta_map[k]
            if sync_tbl and has_tbl and col_cols:
                is_vis = any((0 <= c < col_cnt and not self.table.isColumnHidden(c)) for c in col_cols)
            else:
                is_vis = True
            if is_vis:
                visible_cards.append(card)

        cols_per_row = 2
        for idx_c, card in enumerate(visible_cards):
            self._kpi_grid.addWidget(card, idx_c // cols_per_row, idx_c % cols_per_row)
            card.show()

    def _move_selected_kpi_tile(self, delta: int):
        key_id = self.cmb_kpi_tile.currentData()
        if key_id not in self._kpi_order:
            return
        i = self._kpi_order.index(key_id)
        j = i + delta
        if 0 <= j < len(self._kpi_order):
            self._kpi_order[i], self._kpi_order[j] = self._kpi_order[j], self._kpi_order[i]
            self._refresh_kpi_grid_layout()

    def _reset_kpi_tile_order(self):
        self._kpi_order = [k for k, _, _ in self._kpi_tiles_meta]
        self._refresh_kpi_grid_layout()

    def _reset_kpi_and_charts(self):
        self._draw_empty_charts()
        self.lbl_band_summary.setText("Pasma: B:—% G:—% R:—% FR:—%")
        self.lbl_series_stats.setText(
            "Statystyki serii: wykonaj min. 2 pomiary, aby obliczyć dryf CCT, Δuv i spadki strumienia."
        )
        self.lbl_qa_banner.setText("OCZEKIWANIE NA POMIAR")
        self.lbl_qa_banner.setStyleSheet(
            "background-color: #282A2C; color: #8E918F; font-size: 16px; "
            "font-weight: 700; padding: 12px; border-radius: 8px; border: 1px solid #3C4043;"
        )
        self.lbl_qa_details.setText("")
        for card in (
            self.card_cct, self.card_cci, self.card_lux, self.card_irr,
            self.card_ppfd, self.card_mel, self.card_ra, self.card_tlci,
            self.card_ssi, self.card_tm30, self.card_wl, self.card_delta,
        ):
            card.set_data("—", "")
        self._update_gl_data_ui(None)

    def _toggle_history_floating(self):
        """Odpina złączoną tabelę jako osobne pływające okno lub dokuje ją z powrotem pod wykresami."""
        if not self._is_table_floating:
            self._saved_left_v_sizes = self.left_v_splitter.sizes()
            if self._floating_table_win is None:
                self._floating_table_win = _FloatingTableWindow(self, self._toggle_history_floating)
                self._floating_table_win.setStyleSheet(self.styleSheet())
            self.history_panel.setParent(self._floating_table_win)
            self._floating_table_win.body_layout.addWidget(self.history_panel)
            self.history_panel.show()
            self._is_table_floating = True
            self.btn_float_table.setText(t_bi("⬇ Dock Table", "⬇ Zadokuj tabelę"))
            self._floating_table_win.show()
            self._floating_table_win.raise_()
            self._floating_table_win.activateWindow()
        else:
            if self._floating_table_win is not None:
                self._floating_table_win.body_layout.removeWidget(self.history_panel)
                self._floating_table_win.hide()
            self.left_v_splitter.addWidget(self.history_panel)
            self.history_panel.show()
            if len(self._saved_left_v_sizes) == 2 and sum(self._saved_left_v_sizes) > 0:
                self.left_v_splitter.setSizes(self._saved_left_v_sizes)
            self._is_table_floating = False
            self.btn_float_table.setText(t_bi("🗗 Undock (Floating)", "🗗 Odepnij (Floating)"))

    def clear_history(self):
        if self.measurements:
            ok = self._confirm_save_before_action(
                "Wyczyścić dane pomiarowe?",
                f"W bieżącej sesji znajduje się {len(self.measurements)} pomiarów.\n"
                "Wszystkie pomiary zostaną usunięte. Czy chcesz wcześniej zapisać dane?",
                "Wyczyść bez zapisu",
                icon=QMessageBox.Warning,
            )
            if not ok:
                return
        if self.series_running:
            self.stop_series()
        self.measurements.clear()
        self._name_counters.clear()
        self._dirty_data = False
        self.current_result = None
        self.baseline_result = None
        self._update_baseline_button_ui()
        self._next_measurement_id = 1
        self._syncing_tables = True
        try:
            self.table.setRowCount(0)
            self._update_manager_header()
        finally:
            self._syncing_tables = False
        self._reset_kpi_and_charts()
        self._update_session_summary_ui()
        self.status_bar.showMessage("Wyczyszczono historię pomiarów.")


SpectroIESStudio = SekonicLAB


def _run_build_self_test(report_path: str) -> int:
    """
    Sprawdza skompilowany program (wywołuje go kompiluj.py): biblioteki USB, obliczenia, okno i raporty.
    Wynik trafia do pliku, bo program okienkowy nie ma konsoli. Zwraca 0, gdy wszystko działa.
    """
    lines: List[str] = [f"SekonicLAB {APP_VERSION} | Python {platform.python_version()} | {platform.platform()}"]
    failed = 0

    def check(label: str, fn):
        nonlocal failed
        try:
            lines.append(f"OK    {label}: {fn()}")
        except Exception as exc:
            failed += 1
            lines.append(f"BLAD  {label}: {type(exc).__name__}: {exc}")

    def usb_libraries() -> str:
        adapter = SekonicHardwareAdapter()
        adapter._ensure_skreader_patched()
        backend, dll = adapter._ensure_libusb_backend()
        if backend is None:
            raise RuntimeError("nie znaleziono libusb-1.0")
        return str(dll)

    def window_and_reports() -> str:
        app = QApplication.instance() or QApplication(sys.argv[:1])
        win = SekonicLAB()
        win.cmb_source.setCurrentIndex(win.cmb_source.findData("sim_5600"))
        win.trigger_single_measurement()
        deadline = time.monotonic() + 60.0
        while not win.measurements and time.monotonic() < deadline:
            app.processEvents(QEventLoop.AllEvents, 50)
        if not win.measurements:
            raise RuntimeError("symulator nie oddał pomiaru")
        if win.lbl_ogson_logo.pixmap().isNull():
            raise RuntimeError("logo w Setup nie wczytało się")
        while win.worker is not None:
            app.processEvents(QEventLoop.AllEvents, 50)
        res = win.measurements[0]
        if res.ra is None or res.tm30_rf is None or 15 not in res.cri_samples:
            raise RuntimeError(f"brak wskaźników: {res.metric_notes}")
        for tab in range(win.tabs.count()):
            win.tabs.setCurrentIndex(tab)
        win.flush_dirty_charts(sync=True)
        with tempfile.TemporaryDirectory(prefix="sekoniclab_test_") as tmp:
            pdf = Path(tmp) / "raport.pdf"
            if not win.report_widget._write_pdf_via_matplotlib_pdfpages(str(pdf), win.measurements):
                raise RuntimeError("raport PDF nie powstał")
            pdf_size = pdf.stat().st_size
        html_size = len(win.report_widget.render_html_report(for_qpdf=False))
        gl_values = {name: value for name, _, value in _gl_results(res)}
        if ET.fromstring(build_gl_mmg_xml([(res, "#00FF00")]).encode("utf-8")).tag != "measurement_group" or gl_values["Rf"] == "NaN":
            raise RuntimeError("eksport MMG nie działa")
        return f"CCT {res.cct:.0f} K, Ra {res.ra:.1f}, R15 {res.cri_samples[15]:.1f}, PDF {pdf_size} B, HTML {html_size} znaków"

    check("biblioteki USB", usb_libraries)
    check("okno, pomiar i raporty", window_and_reports)
    text = "\n".join(lines) + "\n"
    if report_path:
        Path(report_path).write_text(text, encoding="utf-8")
    else:
        print(text)
    return 1 if failed else 0


def main():
    if "--test-build" in sys.argv:
        pos = sys.argv.index("--test-build") + 1
        code = _run_build_self_test(sys.argv[pos] if pos < len(sys.argv) else "")
        # Bez sprzątania okna: test nie zapisuje ustawień użytkownika
        os._exit(code)

    if "--driver-action" in sys.argv:
        try:
            a_idx = sys.argv.index("--driver-action")
            action = sys.argv[a_idx + 1] if a_idx + 1 < len(sys.argv) else "status"
        except Exception:
            action = "status"
        if action not in ("install-winusb", "restore-original", "status"):
            sys.exit(2)

        out_path = ""
        if "--driver-out" in sys.argv:
            o_idx = sys.argv.index("--driver-out")
            if o_idx + 1 < len(sys.argv):
                out_path = sys.argv[o_idx + 1]

        if action == "install-winusb":
            ok, msg, reboot = SekonicWindowsDriverManager.install_winusb()
        elif action == "restore-original":
            ok, msg, reboot = SekonicWindowsDriverManager.restore_original_driver()
        else:
            dev = SekonicWindowsDriverManager.detect_device()
            ok, msg, reboot = bool(dev.get("present")), json.dumps(dev, ensure_ascii=False), False

        if out_path:
            try:
                raw_out = Path(out_path)
                p_out = raw_out.resolve()
                allowed_dir = SekonicWindowsDriverManager._private_tmp_dir().resolve()
                same_profile_ok = p_out.is_relative_to(allowed_dir)
                cross_account_ok = (
                    p_out.parent.name.lower() == "tmp"
                    and p_out.parent.parent.name.lower() == "sekoniclab"
                    and (not raw_out.parent.is_symlink())
                )
                if (
                    (same_profile_ok or cross_account_ok)
                    and _DRIVER_OUT_NAME_RE.match(p_out.name)
                    and (not raw_out.is_symlink())
                    and p_out.exists()
                    and p_out.is_file()
                    and p_out.stat().st_size == 0
                ):
                    payload_bytes = json.dumps({"ok": ok, "message": msg, "need_reboot": reboot}, ensure_ascii=False).encode("utf-8")
                    flags = os.O_WRONLY | os.O_TRUNC | getattr(os, "O_NOFOLLOW", 0)
                    fd = os.open(str(p_out), flags, 0o600)
                    try:
                        os.write(fd, payload_bytes)
                    finally:
                        os.close(fd)
            except Exception:
                pass
        else:
            print(msg)
        sys.exit(0 if ok else 1)

    if "--test-usb" in sys.argv:
        adapter = SekonicHardwareAdapter()
        ok, msg = adapter.test_usb_device()
        print(msg)
        adapter.close()
        sys.exit(0 if ok else 1)

    if "--test-metrics" in sys.argv:
        print(f"colour-science: {getattr(colour, '__version__', 'nieznana')}")
        adapter = SekonicHardwareAdapter()
        engine = ColorimetryEngine()
        wls, spd, _, _ = adapter.measure("sim_5600")
        res = engine.analyze(wls, spd, index=1, elapsed_s=0.0, source_label="SelfTest")
        print(f"Lux:   {res.lux:.2f} lx | HEX: {res.color}")
        print(f"CCT:   {res.cct:.1f} K | Duv: {res.duv:+.5f} | CCI: {res.cci_text}")
        print(f"PPFD:  {res.ppfd:.2f} umol/m2/s | Mel EDI: {res.melanopic_edi_lx:.2f} lx")
        print(f"CRI:   Ra={_fmt_opt(res.ra, '.1f')} | R9={_fmt_opt(res.cri_samples.get(9), '.1f')} (probek: {len(res.cri_samples)})")
        print(f"TLCI:  {_fmt_opt(res.tlci, '.1f')}")
        print(f"SSIt:  {_fmt_opt(res.ssit, '.1f')} | SSId: {_fmt_opt(res.ssid, '.1f')}")
        print(f"TM-30: Rf={_fmt_opt(res.tm30_rf, '.1f')} | Rg={_fmt_opt(res.tm30_rg, '.1f')} | len(Rcs)={len(res.tm30_rcs)}")
        if res.metric_notes:
            print(f"Uwagi: {res.metric_notes}")
        sys.exit(0)

    if platform.system() == "Windows":
        try:
            import ctypes
            ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID("SekonicLAB.Spectrometer.App")
        except Exception:
            pass

    app = QApplication(sys.argv)
    app.setApplicationName("SekonicLAB")
    app.setApplicationDisplayName(APP_DISPLAY_NAME)
    icon_names = ("sekoniclab.icns", "sekoniclab.png", "sekoniclab.ico") if sys.platform == "darwin" else ("sekoniclab.ico", "sekoniclab.png")
    for icon_root in (_bundle_resource_dir(), _app_base_dir()):
        loaded_icon = False
        for icon_name in icon_names:
            icon_cand = icon_root / icon_name
            if icon_cand.exists():
                app.setWindowIcon(QIcon(str(icon_cand)))
                loaded_icon = True
                break
        if loaded_icon:
            break
    win = SekonicLAB()
    win.show()
    sys.exit(app.exec())


if __name__ == "__main__":
    main()
