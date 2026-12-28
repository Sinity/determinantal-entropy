#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 -B chain.py --rebuild
python3 -B three.py
python3 -B runs.py
python3 -B direct.py
python3 -B independent.py
python3 -B verify.py square.json separation.json
python3 -B square.py square.json separation.json
python3 -B check_pseudo.py
python3 -B window.py
