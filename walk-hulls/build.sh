#!/usr/bin/env bash
# Build in a fresh directory, without shell escape. Run from any location.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p build
out=$(mktemp -d build/run.XXXXXXXX)
echo "$out"
export SOURCE_DATE_EPOCH=1798502400 FORCE_SOURCE_DATE=1
for i in 1 2 3; do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode \
        -output-directory="$out" paper.tex >"$out/pass$i.log" || {
            tail -60 "$out/pass$i.log"
            exit 1
        }
done
pdftotext -layout "$out/paper.pdf" "$out/paper.txt"
pdfinfo "$out/paper.pdf" | grep -E '^(Title|Author|Pages|Producer|CreationDate):'
if grep -E 'Warning:|Overfull|Underfull|undefined|Missing character|^!' "$out/paper.log"; then
    exit 1
fi
if grep -F '??' "$out/paper.txt"; then
    exit 1
fi
sha256sum *.tex "$out/paper.pdf"
if [[ "${1:-}" == "--write" ]]; then
    cp "$out/paper.pdf" paper.pdf
elif [[ -f paper.pdf ]]; then
    cmp paper.pdf "$out/paper.pdf"
fi
