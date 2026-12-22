@echo off
setlocal
chcp 65001 >nul
cd /d "%~dp0"
set PYTHONUTF8=1
set PYTHONNOUSERSITE=1
set "PYCMD="

if exist ".venv\Scripts\python.exe" goto install

echo Szukam Pythona 3.14, 3.13 albo 3.12...
for %%V in (3.14 3.13 3.12) do if not defined PYCMD call :try py -%%V
if not defined PYCMD call :try python
if not defined PYCMD (
  echo.
  echo *** Nie znaleziono Pythona. Zainstaluj 64-bitowy Python 3.14 z https://www.python.org/downloads/windows/
  goto fail
)
echo Znaleziono: %PYCMD%
%PYCMD% -m venv .venv
if not exist ".venv\Scripts\python.exe" (
  echo *** Nie udalo sie utworzyc srodowiska .venv
  goto fail
)

:install
echo Instaluje biblioteki z requirements.txt...
".venv\Scripts\python.exe" -m pip install --disable-pip-version-check -r requirements.txt
if errorlevel 1 goto fail

".venv\Scripts\python.exe" kompiluj.py %*
if errorlevel 1 goto fail
echo.
pause
exit /b 0

:try
%* -c "import sys; sys.exit(not (3, 12) <= sys.version_info[:2] <= (3, 14))" >nul 2>&1
if %errorlevel% equ 0 set "PYCMD=%*"
exit /b 0

:fail
echo.
echo Kompilacja nie zostala ukonczona.
pause
exit /b 1
