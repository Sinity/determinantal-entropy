#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Sinity
# Run from a Lean 4.37.1 Mathlib environment with lake env bash ../check.sh.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp "$src/SpectralSeparation.lean" "$tmp/"
lean -j1 "$tmp/SpectralSeparation.lean" | tee "$tmp/report"
python3 -IB - "$tmp/report" <<'PY'
from pathlib import Path
import sys
names = "swap split telescope strong descend window".split()
wanted = {f"'SpectralSeparation.Tests.{n}' depends on axioms: "
          "[propext, Classical.choice, Quot.sound]" for n in names}
lines = Path(sys.argv[1]).read_text().splitlines()
if set(lines) != wanted or len(lines) != len(wanted):
    raise SystemExit("Unexpected Lean diagnostics or axiom reports")
PY
