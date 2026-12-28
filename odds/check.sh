#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Sinity
# Run from a Lean 4.37.1 Mathlib environment with lake env bash ../odds/check.sh.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp "$src/AlmostEndpoints.lean" "$tmp/"
lean -j1 "$tmp/AlmostEndpoints.lean" | tee "$tmp/report"
python3 -IB - "$tmp/report" <<'PY'
from pathlib import Path
import sys
names = "vanishing endpoints usable inside box".split()
wanted = {f"'AlmostEndpoints.{n}' depends on axioms: "
          "[propext, Classical.choice, Quot.sound]" for n in names}
lines = Path(sys.argv[1]).read_text().splitlines()
if set(lines) != wanted or len(lines) != len(wanted):
    raise SystemExit("Unexpected Lean diagnostics or axiom reports")
PY
