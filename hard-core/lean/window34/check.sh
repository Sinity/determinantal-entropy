#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Compiles the finite certificate for windows of 34 sites from empty objects. Needs Lean 4.37.1 (elan or on PATH), no Mathlib.
# About four minutes and 2.1 GB of memory.
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.37.1,'
t=$(mktemp -d); trap 'rm -rf -- "$t"' EXIT
export LEAN_PATH="$t"
for m in Kernel Data34 Dimensions Fast Value Scan Sound34 Chunks Certificate34; do lean -j1 -s131072 -o "$t/$m.olean" "$m.lean"; done
printf 'import Certificate34\n#check Finite28.exclude34\n#print axioms Finite28.margin34\n#print axioms Finite28.exclude34\n' > "$t/Report.lean"
out=$(lean -j1 -s131072 "$t/Report.lean")
printf '%s\n' "$out"
test "$(printf '%s\n' "$out" | grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]')" = 2
lean -j1 -s131072 Controls.lean
echo 'Finite28.margin34 and Finite28.exclude34: passed'
