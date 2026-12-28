#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Sinity
# Rebuild all Lean files of the paper. Needs Lean 4.37.1 (elan or on PATH) and network access for Mathlib.
set -euo pipefail
cd "$(dirname "$0")/remote-past"
lake exe cache get
lake env bash check.sh
t=$(mktemp -d); trap 'rm -rf -- "$t"' EXIT
for f in AlmostEndpoints Endpoint; do lake env lean -j1 "../$f.lean" | tee -a "$t/report"; done
test "$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]' "$t/report")" = 12
test "$(wc -l < "$t/report")" = 12
echo 'Theorem 2, AlmostEndpoints.lean and Endpoint.lean: passed'
