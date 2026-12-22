#!/usr/bin/env bash
# Tworzy wydanie SekonicLAB z plików w output/. Uruchamia go .github/workflows/wydanie.yml.
# Wymaga: GH_TOKEN, WERSJA oraz zmiennych GITHUB_REPOSITORY i GITHUB_SHA, które ustawia GitHub Actions.
# OD_RAZU=true publikuje od razu, inaczej powstaje szkic.
set -euo pipefail

: "${GH_TOKEN:?}" "${GITHUB_REPOSITORY:?}" "${GITHUB_SHA:?}" "${WERSJA:?}"
tag="v$WERSJA"
instalator="SekonicLAB_Setup_$tag.exe"

(cd output && sha256sum --check --strict SHA256SUMS.txt && test -f "$instalator")

# Lista zamiast "gh release view", żeby błąd tokena nie wyglądał jak brak wydania.
stan=$(gh api --paginate "repos/$GITHUB_REPOSITORY/releases?per_page=100" \
  --jq ".[] | select(.tag_name == \"$tag\") | if .draft then \"szkic\" else \"wydane\" end")

if [[ "$stan" == *wydane* ]]; then
  echo "$tag jest już wydane, nic nie zmieniam. Nowe wydanie wymaga nowego APP_VERSION."
  exit 0
fi

# Opis wydania: sekcja tej wersji z ZMIANY.md
opis=$(mktemp)
awk -v w="$WERSJA" '
  /^##? / { if (jest) exit; for (i = 2; i <= NF; i++) if ($i == w || $i == w ":" || $i == "v" w) { jest = 1; next } }
  jest && $0 != "---"' ZMIANY.md > "$opis"
[[ -s "$opis" ]] || echo "SekonicLAB $tag" > "$opis"

if [[ "$stan" == *szkic* ]]; then
  gh release upload "$tag" --repo "$GITHUB_REPOSITORY" --clobber "output/$instalator" output/SHA256SUMS.txt
  gh release edit "$tag" --repo "$GITHUB_REPOSITORY" --target "$GITHUB_SHA" --notes-file "$opis"
else
  gh release create "$tag" --repo "$GITHUB_REPOSITORY" --target "$GITHUB_SHA" --draft \
    --title "SekonicLAB $tag" --notes-file "$opis" "output/$instalator" output/SHA256SUMS.txt
fi

# Publikacja dopiero po wgraniu obu plików, żeby program nie trafił na niepełne wydanie.
if [[ "${OD_RAZU:-}" == "true" ]]; then
  gh release edit "$tag" --repo "$GITHUB_REPOSITORY" --draft=false --latest
  echo "Opublikowano $tag"
else
  echo "Szkic $tag czeka na publikację: https://github.com/$GITHUB_REPOSITORY/releases"
fi
