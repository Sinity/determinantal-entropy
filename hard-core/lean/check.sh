#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Rebuild the Lean proofs for Theorem 2 and the steps for Theorem 3. Needs Lean 4.37.1 (elan or on PATH) and network access for Mathlib.
set -euo pipefail
cd "$(dirname "$0")/renewal"
lake exe cache get
lake build
t=$(mktemp -d); trap 'rm -rf -- "$t"' EXIT
{ printf 'import Renewal.Statement\nimport Renewal.Criterion\n#print axioms theorem_one\n'
  printf '#print axioms Renewal.%s\n' densest_renewal densest_of_gaps densest_of_runs unique_maximizer renewal_iff
} > "$t/Report.lean"
out=$(lake env lean "$t/Report.lean")
printf '%s\n' "$out"
test "$(printf '%s\n' "$out" | grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]')" = 6
lake env lean ../Density.lean
echo 'Theorem 2 (theorem_one, densest_renewal, densest_of_gaps, densest_of_runs, unique_maximizer), the criterion (renewal_iff) and Density.lean: passed'
