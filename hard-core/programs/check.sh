#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# All exact checks of the paper. Python 3.10 or later, standard library only. About 25 seconds.
set -euo pipefail
cd "$(dirname "$0")"
(cd lower && python3 -B replay.py)
python3 -I -B lower/pair/check.py
cd density
python3 -B chain.py --rebuild
python3 -B three.py
python3 -B runs.py
python3 -B direct.py
python3 -B independent.py
python3 -B verify.py square.json separation.json
python3 -B square.py square.json separation.json
python3 -B check_pseudo.py
python3 -B window.py
python3 -B ../renewal/check.py
echo 'all exact checks passed'
