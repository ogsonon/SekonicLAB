# SekonicLAB: kompilacja i wydania

## Co jest potrzebne

- Windows 10 lub 11, 64-bitowy.
- Python 3.14, 64-bitowy (działa też 3.12 i 3.13): <https://www.python.org/downloads/windows/>
- Inno Setup 6, do zbudowania instalatora: <https://jrsoftware.org/isdl.php>
- Internet przy pierwszym uruchomieniu, bo skrypt pobiera biblioteki z `requirements.txt`.

## Jak zbudować

1. Pobierz repozytorium, np. na Pulpit.
2. Uruchom `build.bat` dwuklikiem.
3. Gotowe pliki są w folderze `output`:
   - `SekonicLAB_Setup_v<wersja>.exe`
   - `SHA256SUMS.txt`

Skrypt najpierw kompiluje program, potem uruchamia go w trybie testowym (biblioteka USB, pomiar z symulatora, raport PDF i HTML), a na końcu tworzy instalator. Jeśli test nie przejdzie, instalator nie powstanie.

Sam program bez instalatora jest w `dist\SekonicLAB`. Aby pominąć instalator, uruchom `build.bat --bez-instalatora`.

## Wydanie na GitHub

Wydanie robi się samo (`.github/workflows/wydanie.yml`):

1. Zmień `APP_VERSION` w `sekoniclab.py` i dopisz sekcję `## Wersja x.y.z` w `ZMIANY.md`. Ta sekcja będzie opisem wydania.
2. Wgraj zmianę na `main`, najlepiej przez pull request. W pull requeście GitHub tylko kompiluje i testuje program. Instalator jest wtedy do pobrania w zakładce Actions.
3. Po wgraniu na `main` powstaje szkic wydania z instalatorem i `SHA256SUMS.txt`. Pobierz go, sprawdź i kliknij „Publish release”. Dopiero wtedy program zaproponuje użytkownikom aktualizację.

Aby wydania wychodziły bez kroku 3, dodaj zmienną repozytorium `WYDANIE_OD_RAZU` o wartości `true` (Settings, Secrets and variables, Actions, Variables).

Wersja, która jest już wydana, nie zostanie zmieniona. Numer w pliku .exe, w instalatorze i w nazwach plików bierze się z `APP_VERSION`. Nie zmieniaj nazw plików wydania ani `AppId` w `sekoniclab.iss`, bo aktualizacja przestanie działać.

## Pliki

| Plik | Do czego służy |
|---|---|
| `sekoniclab.py` | kod programu |
| `sekoniclab.ico` | ikona z wersji 1.0.7 |
| `requirements.txt` | wersje bibliotek |
| `sekoniclab.spec` | ustawienia PyInstaller |
| `sekoniclab.iss` | skrypt instalatora |
| `build.bat`, `kompiluj.py` | kompilacja jednym kliknięciem |
| `ZMIANY.md` | lista zmian |
| `wydaj.sh`, `.github/workflows/wydanie.yml` | automatyczne wydania |
