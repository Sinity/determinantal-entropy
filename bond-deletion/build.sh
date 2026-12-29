#!/usr/bin/env bash
# Run with bash. The default checks the distributed PDF without replacing it.
set -euo pipefail
cd "$(dirname "$0")"
case ${1:---check} in
  --write|--check) mode=${1:---check} ;;
  *) echo "Use bash build.sh [--check | --write]" >&2; exit 2 ;;
esac
export LC_ALL=C TZ=UTC SOURCE_DATE_EPOCH=1798502400 FORCE_SOURCE_DATE=1
mkdir -p .build
work=$(mktemp -d .build/replay.XXXXXXXX)
echo "Run directory $work"
pdflatex --version | sed -n '1p'
pdfinfo -v 2>&1 | sed -n '1p'
for copy in first second; do
  out=$work/$copy
  mkdir "$out"
  cp deletion.tex "$out/"
  (
    cd "$out"
    for pass in 1 2 3; do
      pdflatex -halt-on-error -no-shell-escape -file-line-error -interaction=nonstopmode \
        deletion.tex > "pass-$pass.txt" || { tail -60 "pass-$pass.txt"; exit 1; }
    done
    if grep -Ei 'warning[: (]|overfull|underfull|missing character|^!|undefined references|multiply defined' deletion.log; then
      echo "Inspect final log" >&2
      exit 1
    fi
    grep 'Output written' deletion.log
    sha256sum deletion.pdf
  )
done
cmp "$work/first/deletion.pdf" "$work/second/deletion.pdf"
echo "Two clean triples of passes agree byte for byte. No final log diagnostics."
pdf="$work/first/deletion.pdf"
pdfinfo "$pdf" > "$work/info.txt"
cat "$work/info.txt"
pdffonts "$pdf" > "$work/fonts.txt"
awk 'NR>2 && ($(NF-4)!="yes" || /Type 3/) { print; exit 1 } END { if (NR<=2) exit 1 }' "$work/fonts.txt"
echo "All fonts embedded. No Type 3 font."
pdftotext -layout "$pdf" "$work/readback.txt"
if grep -nE '\?\?|\[\?\]' "$work/readback.txt"; then
  echo "Inspect extracted text" >&2
  exit 1
fi
for term in 'Theorem A' 'Theorem B' 'Theorem C' 'Theorem D' '4.37.1' 'Ganz' 'user507474' 'deepqntm' 'shubhamphal' '2609.18458' 'OpenAI Codex'; do
  grep -Fq "$term" "$work/readback.txt" || { echo "Missing $term"; exit 1; }
done
echo "Extracted text passed reference and attribution checks."
if [[ $mode == --write ]]; then
  cp "$pdf" deletion.pdf
else
  cmp "$pdf" deletion.pdf
  echo "Distributed PDF matches."
fi
sha256sum deletion.tex deletion.pdf
