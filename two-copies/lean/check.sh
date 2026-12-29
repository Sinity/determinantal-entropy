#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Compiles Variance.lean from scratch. Needs Lean 4.37.1 (elan or on PATH), no Mathlib.
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.37.1,'
t=$(mktemp -d); trap 'rm -rf -- "$t"' EXIT
out=$(lean -o "$t/Variance.olean" Variance.lean)
printf '%s\n' "$out"
r=$(printf '%s\n' "$out" | grep -E "^'MO58275[^']*' (depends on axioms: \[|does not depend on any axioms)")
test "$(printf '%s\n' "$r" | wc -l)" = 12
if printf '%s\n' "$r" | sed -E 's/propext|Classical\.choice|Quot\.sound//g' | grep -E '\[[^]]*[A-Za-z]'; then echo 'unexpected axiom'; exit 1; fi
echo 'Variance.lean: passed'
