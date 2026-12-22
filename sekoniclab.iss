; Instalator SekonicLAB (Inno Setup 6). Zwykle uruchamia go kompiluj.py.
; Ręcznie: ISCC.exe /DAppVersion=1.0.10 sekoniclab.iss
; AppId musi zostać bez zmian: dzięki niemu instalator aktualizuje wersję 1.0.7 i starsze zamiast dodawać drugą kopię.

#ifndef AppVersion
  #error Podaj numer wersji: /DAppVersion=x.y.z
#endif

[Setup]
AppId={{8D4F6E2A-9B31-4C7A-A1E2-5F0B3D9C8A11}
AppName=SekonicLAB
AppVersion={#AppVersion}
AppVerName=SekonicLAB v{#AppVersion}
AppPublisher=SekonicLAB
AppPublisherURL=https://github.com/ogsonon/SekonicLAB
AppSupportURL=https://github.com/ogsonon/SekonicLAB/releases
AppUpdatesURL=https://github.com/ogsonon/SekonicLAB/releases
VersionInfoVersion={#AppVersion}
VersionInfoCompany=SekonicLAB
VersionInfoProductName=SekonicLAB
VersionInfoDescription=SekonicLAB Setup
PrivilegesRequired=lowest
DefaultDirName={autopf}\SekonicLAB
DefaultGroupName=SekonicLAB
DisableProgramGroupPage=yes
ArchitecturesAllowed=x64compatible
ArchitecturesInstallIn64BitMode=x64compatible
SetupIconFile=sekoniclab.ico
UninstallDisplayIcon={app}\SekonicLAB.exe
CloseApplications=yes
Compression=lzma2/max
SolidCompression=yes
WizardStyle=modern
OutputDir=output
OutputBaseFilename=SekonicLAB_Setup_v{#AppVersion}

[Languages]
Name: "english"; MessagesFile: "compiler:Default.isl"

[Tasks]
Name: "desktopicon"; Description: "{cm:CreateDesktopIcon}"; GroupDescription: "{cm:AdditionalIcons}"

[InstallDelete]
; Biblioteki poprzedniej wersji nie mogą mieszać się z nowymi
Type: filesandordirs; Name: "{app}\_internal"

[Files]
Source: "dist\SekonicLAB\SekonicLAB.exe"; DestDir: "{app}"; Flags: ignoreversion
Source: "dist\SekonicLAB\_internal\*"; DestDir: "{app}\_internal"; Flags: ignoreversion recursesubdirs createallsubdirs

[Icons]
Name: "{group}\SekonicLAB"; Filename: "{app}\SekonicLAB.exe"
Name: "{group}\{cm:UninstallProgram,SekonicLAB}"; Filename: "{uninstallexe}"
Name: "{autodesktop}\SekonicLAB"; Filename: "{app}\SekonicLAB.exe"; Tasks: desktopicon

[Run]
Filename: "{app}\SekonicLAB.exe"; Description: "{cm:LaunchProgram,SekonicLAB}"; Flags: nowait postinstall skipifsilent
