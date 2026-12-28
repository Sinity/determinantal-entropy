#!/usr/bin/env bash
# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
# From a prepared Mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
# checkout (Lean 4.37.1), run lake env bash /path/to/renewal/check.sh
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp "$src/Renewal.lean" "$tmp/"
lean -j1 "$tmp/Renewal.lean" | tee "$tmp/report"
python3 -IB - "$tmp/report" <<'PY'
from pathlib import Path
import sys
names = "jump optimum exists_root sharp feasible unique_root support".split()
expected = {f"'Renewal.{name}' depends on axioms: "
            "[propext, Classical.choice, Quot.sound]" for name in names}
lines = Path(sys.argv[1]).read_text().splitlines()
reports = [line for line in lines if "axiom" in line]
if set(reports) != expected or len(reports) != len(expected):
    raise SystemExit("Unexpected or missing axiom report")
PY
