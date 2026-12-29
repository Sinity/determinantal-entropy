#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Rebuild the reweighted certificate, process proof and supremum comparison.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if (( $# > 1 )); then echo 'Usage: bash check.sh [NEW_DIRECTORY]' >&2; exit 2; fi
if (( $# )); then
  out=$(python3 -I -c 'from pathlib import Path; import sys; print(Path(sys.argv[1]).resolve())' "$1")
else
  tmp=$(mktemp -d)
  tmp=$(cd "$tmp" && pwd)
  trap 'rm -rf -- "$tmp"' EXIT
  out="$tmp/build"
fi

# Select the existing toolchain before changing to the isolated build directory.
unset LEAN_PATH
cd "$here/../renewal"
compiler="$(lean --print-prefix)/bin/lean"
"$compiler" --version | grep -F '6be762c4573d467cf3159beda61a8e74cc269a36'
if [[ -n ${PROCESS34_MATHLIB_PATH:-} ]]; then
  deps=$PROCESS34_MATHLIB_PATH
else
  lake build Mathlib.Probability.IdentDistrib Mathlib.Data.Nat.Nth
  deps=$(lake env printenv LEAN_PATH)
fi
python3 -I -B "$here/prepare.py" "$out"
cd "$out"
export LEAN_PATH="$PWD"
compile() {
  local m
  for m in "$@"; do
    echo "$m"
    "$compiler" -j1 -s131072 -o "$m.olean" "$m.lean"
  done
}
compile Kernel Law Thinning Boundaries Data34 Dimensions Fast Value Scan Sound34 Chunks Certificate34
compile Target Controls RunCaps Shapes Terminal Exclusion Checks
export LEAN_PATH="$PWD:$deps"
compile Renewal/Process Renewal/Moments Renewal/Necessity
compile MixedEvents RealEmbed MixedLaw Process34 Supremum34
"$compiler" -j1 -s131072 CheckProcess.lean | tee check.log
for decl in Finite28.margin34 Finite28.exclude34 Finite28.excludeLaw34 Finite28.Law.lt_of_exclusion \
    Renewal.HardCore.mixedLaw Renewal.HardCore.density_lt_305026_843779 \
    Renewal.sSup_densities_le Renewal.sSup_densities_lt; do
  grep -Fxq "'$decl' depends on axioms: [propext, Classical.choice, Quot.sound]" check.log
done
echo 'Passed: sSup ≤ 305026/843779 < 723/2000'
