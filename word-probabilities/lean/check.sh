#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Rebuild the Lean proofs of Theorems 1 and 6. Needs Lean 4.37.1 (elan or on PATH) and network access for Mathlib.
set -euo pipefail
cd "$(dirname "$0")/rates"
lake exe cache get
lake build
out=$(lake env lean Align.lean; lake env lean ../Pair.lean)
printf '%s\n' "$out" | grep 'depends on axioms'
test "$(printf '%s\n' "$out" | grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]')" = 6
echo 'Theorem 1 (aligned, aligned_dimension) and Theorem 6 (FLQ.counterexample): passed'
