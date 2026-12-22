# SekonicLAB: lista zmian

## Wersja 1.1.0

### Pliki GL Optics: ten sam układ co w GL SpectroSoft

- Pliki CSV i MMG mają teraz wszystkie pola z plików GL, w tej samej kolejności i z tym samym zapisem liczb:
  - **CSV**: opis miernika (45 pól) i widmo od 340 do 780 nm,
  - **MMG**: 47 pól miernika, widmo piksel po pikselu i wszystkie wskaźniki, w tym PAR, ChErr, EML, RfSkin, CRI według ISO 3664 i wykres TM-30.
- Plik `SL_` nie zmienił się.

### Pomiary z GL SPECTIS

- Pomiar zapamiętuje komplet danych z miernika: surowe widmo, temperatury, czas integracji, kalibrację i wskaźniki. Są one też w projekcie JSON, więc eksport po ponownym otwarciu projektu jest taki sam.
- Wskaźniki, których miernik nie przyśle, liczy program.
- Zakładka „Pomiar bieżący” ma nową tabelę „GL SPECTIS” z tymi danymi. Widać ją tylko przy pomiarach z tego miernika.
- Ostatnia odpowiedź miernika zapisuje się w folderze ustawień programu jako `gl_ostatnia_odpowiedz.xml`. Przydaje się do sprawdzenia, co miernik wysyła.

### Czego program nie uzupełni sam

- **Danych miernika** (temperatury, czas integracji, kalibracja), jeśli miernik ich nie przyśle. Pola zostają wtedy puste. Tak jest zawsze przy pomiarach z Sekonica.
- **MIvis, MIuv i UV content**. Do ich policzenia potrzebne są tablice normy ISO 23603, które nie są publiczne. Bez danych z miernika jest tam `NaN`.
- **Widma 340–379 nm** przy pomiarach z Sekonica i ze starszych projektów. Są tam zera.
- **PAR** jest przybliżeniem dopasowanym do 14 pomiarów. Na nich różnica nie przekracza 0,03 %, a przy słabym świetle z dużą ilością podczerwieni może sięgnąć 3 %.
- **M-EDI** liczone przez program jest zgodne z normą CIE S 026. GL podaje wartości inne zwykle o około 1 %.

### Wygląd

- Logo nie ma już białego podkładu.
- Długa ścieżka folderu eksportu nie rozpycha już panelu bocznego. To przez nią przyciski i napisy były ucięte z prawej strony.
- Panel boczny i kolumny w zakładkach 5 i 6 są zawsze tak szerokie, jak ich zawartość.
- Wykresy zajmują całe wolne miejsce, a opisy osi nie są ucinane. W niższym oknie znikał opis „Długość fali”, a nad wykresem zostawał pusty pas.
- W nazwach, np. „Measurement Data & Charts”, nie znika już znak „&”.
- Okna nie da się zwęzić tak, żeby przyciski na górnym pasku zachodziły na siebie.

### Co było testowane, a co nie

- 14 pomiarów MMG z GL Optics wczytano do programu jako odpowiedzi miernika i zapisano ponownie. Każdy plik różni się od oryginału jednym wierszem na pomiar: zakresem osi wykresu.
- 11 plików CSV odtworzonych w ten sam sposób jest identycznych z oryginałami.
- Nie testowano prawdziwego GL SPECTIS ani otwierania plików w GL SpectroSoft.

---

## Wersja 1.0.10

### Eksport CSV: dwa rodzaje plików

- Jeden eksport zapisuje teraz:
  - **`SL_nazwa.csv`**: dotychczasowy plik SekonicLAB ze wszystkimi pomiarami i wskaźnikami, bez zmian w środku,
  - **`nazwa.csv`**: samo widmo w układzie GL Optics, czyli w mW/m²/nm, co 1 nm, z przecinkiem dziesiętnym.
- W układzie GL Optics na jeden plik przypada jeden pomiar. Gdy pomiarów jest więcej, powstają pliki `nazwa_nazwa pomiaru.csv`, np. `QTM_C.csv` i `QTM_M.csv`.
- Aby wczytać pomiary z powrotem do SekonicLAB, wybierz plik `SL_`. Przy pliku w układzie GL Optics program o tym przypomni.

### Eksport MMG

- Nowy przycisk „Eksport MMG” zapisuje plik pomiarowy programu GL SpectroSoft: wszystkie pomiary w jednym pliku albo tylko bieżący.
- Nazwy są takie jak w GL Optic, np. `2024-10-28T085718.mmg` dla grupy i `m2024-10-28T085718.mmg` dla jednego pomiaru.
- W pliku są widmo, kolor linii, nazwa oraz lux, CCT, CIE, CRI, TM-30, PPFD i M-EDI.

### Czego nie ma w plikach CSV i MMG w układzie GL Optics

- Widma 340–379 nm, bo SekonicLAB pracuje w zakresie 380–780 nm.
- Danych miernika GL, np. czasu integracji, temperatur i daty kalibracji.
- Wskaźników, które GL liczy po swojemu, np. PAR, ChErr i EML.

### GL SPECTIS

- Jeśli miernik odpowie w takim samym układzie, jaki mają pliki MMG, program odczyta z niego lux. Wersja 1.0.9 pokazałaby wtedy wartości 1000 razy za duże.

### Setup

- Nowe logo. Ma czarne litery i przezroczyste tło, więc dostało biały podkład.

### Co było testowane, a co nie

Zapis porównano z 11 plikami CSV i 14 pomiarami MMG z GL Optics. Układ plików jest ten sam, a w CSV zgadzają się wszystkie wartości widma od 380 do 780 nm. Otwieranie plików w samym GL SpectroSoft nie było testowane.

---

## Wersja 1.0.9

### Setup

- Widać tylko ustawienia wybranego źródła pomiaru:
  - **Sekonic C-800**: menedżer sterowników USB,
  - **GL SPECTIS**: Test USB i Połącz USB, a niżej pole Wi-Fi,
  - symulatory: bez dodatkowych ustawień.
- Na dole jest logo i napis „Copyright OGSON fixtures studio”.
- Panel mieści się w oknie bez przewijania w bok.

### GL SPECTIS przez USB

- **Test USB** pokazuje, czy miernik jest podłączony i czy Windows ma do niego sterownik.
- **Połącz USB** łączy na jeden z dwóch sposobów:
  - gdy na komputerze działa GL SPECTROSOFT PRO, pomiary idą przez ten program (port TCP 12001),
  - w innym przypadku SekonicLAB łączy się z miernikiem bezpośrednio przez kabel.
- Bezpośrednie połączenie wymaga sterownika Android USB Driver. Jest on w instalatorze GL SPECTROSOFT.
- Jeśli podłączone urządzenie nie przedstawia się jako GL SPECTIS, program pyta, czy to miernik. Telefon z Androidem wygląda na USB tak samo.
- Przycisk „Użyj źródła” nazywa się teraz „Użyj Wi-Fi” i rozłącza USB.

### GL SPECTIS: polecenia i dane

- Program najpierw wysyła polecenie pomiaru opisane w instrukcji GL Optic.
- Program odczytuje format odpowiedzi z tej instrukcji. Wersja 1.0.8 źle odczytałaby takie widmo, bo wzięłaby długości fal za wartości.

### Co było testowane, a co nie

Zmiany w Setup, polecenia i odczyt danych były testowane z udawanym miernikiem, a połączenie kablowe z prawdziwym programem adbd z Androida. Prawdziwy GL SPECTIS nie był testowany. Instrukcja opisuje polecenia tylko dla GL SPECTROSOFT PRO, więc nie wiadomo, czy sam miernik przyjmie je bezpośrednio przez kabel lub Wi-Fi.

---

# Wersja 1.0.8: zmiany względem 1.0.7

## Zmieni się w wynikach

- **C-800 poniżej 100 lx** pokazuje prawdziwy pomiar zamiast 0 lx i 0 K.
- **Lux** ma pełną dokładność miernika zamiast zaokrąglenia do 3 cyfr.
- **R15** jest liczone z własnej próbki. Wcześniej było kopią R13.
- **TM-30 Rcs** nie jest już zawyżone 100 razy dla źródeł bliskich wzorcowi.
- **Melanopic EDI i M/P** korzystają z tablicy CIE S 026 zamiast przybliżenia.
- **TLCI** jest podpisane jako szacunek i domyślnie nie wpływa na PASS / FAIL. Próg można włączyć w zakładce QA. Kolumna w CSV i Arkuszach Google nazywa się teraz `TLCI_est`.
- **Elipsy SDCM** mają wymiary z tabeli ANSI dla docelowej CCT.
- **Pliki .IES** mają gęstsze kąty przy osi, więc strumień wąskich wiązek nie jest zawyżony. Kąt Field 10% wychodzi taki, jak wpisany (oprócz skrajnych proporcji do kąta Beam).
- **QA wyłączone** daje pusty status zamiast PASS.

Projekty JSON z wersji 1.0.7 i starszych otwierają się normalnie. Program przelicza w nich Rcs, R1–R15 i wartości melanopowe z zapisanego widma i oznacza projekt jako niezapisany. Projekty z 1.0.8 da się też otworzyć w 1.0.7.

## Zapis danych

- Nieudany zapis (np. plik otwarty w Excelu) pokazuje komunikat, stary plik zostaje cały, a program się nie zamyka.
- Program pyta przed zastąpieniem pliku także wtedy, gdy zapisuje w podfolderze projektu.
- Import projektu do sesji z pomiarami nie kasuje już znacznika „niezapisane”.
- Projekt JSON zajmuje o połowę mniej. Limit importu wzrósł do 400 MB i 20 000 pomiarów.
- Import CSV zachowuje datę pomiaru. Import ma pasek postępu i można go przerwać.
- Widma z innym krokiem niż 1 nm są przeliczane przy imporcie.
- Eksport do Arkuszy Google działa. Program ostrzega, gdy skrypt nie potwierdzi zapisu.
- Raport HTML ma z powrotem style.

## Pomiary i serie

- Błąd odczytu nie kończy serii. Program ponawia próbkę raz, potem ją pomija i podaje liczbę utraconych. Zatrzymuje się po 3 kolejnych próbkach bez odczytu.
- Ostatnia próbka serii „bez zapisu” nie trafia już do tabeli, a Spacja w trakcie serii jest ignorowana.
- Δt pojedynczych pomiarów to rzeczywisty czas.
- Dark / Zero można wyłączyć i zmierzyć ponownie. Zerowe tło nie jest już zapisywane jako udana kalibracja, a zmiana źródła wyłącza Dark.
- Symulatory 5600K i RGBW 4400K dają temperatury zgodne z nazwą.

## GL SPECTIS i praca okna

- Milczące urządzenie nie blokuje okna, a program zamyka się od razu.
- Skanowanie obejmuje do 4 podsieci. Program sam wybiera tylko urządzenie rozpoznane jako GL SPECTIS.
- Test USB, test Wi-Fi, Dark i stan sterownika działają w tle.
- W długich seriach rysowanie wykresów zajmuje najwyżej około 1/4 czasu, więc przyciski reagują.
- Ustawienie wzorca nie przebudowuje całej tabeli.

## Pliki .IES

- Układ z 4 płaszczyznami kończy się na 360°.
- Program pyta przed skasowaniem zmierzonych lub wpisanych komórek.
- W pliku jest zapisane, ile wartości pochodzi z pomiaru, a ile z modelu wiązki.
- Do pomiaru kąt po kącie wybierz siatkę co 5° albo 10°. Domyślna „Auto” ma więcej kątów.

## Bezpieczeństwo i aktualizacje

- Tekst z urządzeń i sieci nie jest interpretowany jako HTML.
- Nazwy pomiarów w Arkuszach Google mają ochronę przed formułami.
- Na Windows najpierw ładowana jest biblioteka libusb dołączona do programu.
- Filtr adresów lokalnych obejmuje też zapisy typu `127.1` i nazwy wskazujące na sieć lokalną.
- Aktualizacja pomija wersje „pre-release”, przed zamknięciem pyta o niezapisane pomiary, a po błędzie przywraca poprzednie pliki. Dziennik: `update.log`.
- Przy przywracaniu sterownika program sprawdza sumę kontrolną kopii.

## Czego ta wersja nie zmienia

- Wydania nadal nie mają podpisu cyfrowego. Program sprawdza tylko sumę SHA-256.
- TLCI według EBU Tech 3355 nie jest zaimplementowane.
- Polecenia wysyłane bezpośrednio do GL SPECTIS nie są potwierdzone w dokumentacji producenta.

## Co było testowane, a co nie

Program przeszedł testy na symulatorze i na przykładowych danych z C-800. Kompilacja, uruchomienie .exe w trybie testowym i instalacja na wersji 1.0.7 przeszły w Wine, czyli w środowisku zastępującym Windows na Linuksie.

Nie były testowane: prawdziwy C-800 i GL SPECTIS, podmiana sterownika oraz prawdziwy Windows. Przed wydaniem sprawdź na swoim komputerze pomiar z C-800 (także poniżej 100 lx), podmianę i przywrócenie sterownika oraz instalację na wersji 1.0.7.
