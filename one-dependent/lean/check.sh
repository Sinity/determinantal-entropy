#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Sinity
# Rebuild all Lean files of the paper. Needs Lean 4.37.1 (elan or on PATH) and network access for Mathlib.
set -euo pipefail
cd "$(dirname "$0")/fresh-reads"
lake exe cache get
lake env bash check.sh
t=$(mktemp -d); trap 'rm -rf -- "$t"' EXIT
lake env lean -j1 ../FreshReads.lean | tee "$t/report"
test "$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]' "$t/report")" = 12
test "$(grep -c 'depends on axioms' "$t/report")" = 12
echo 'Theorem 1 and FreshReads.lean: passed'
