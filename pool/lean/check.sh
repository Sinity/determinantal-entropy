#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Sinity
# Compile Pool.lean and check its axioms. Needs only Lean 4.37.1 on PATH, no Mathlib.
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.37.1,'
if grep -nwE 'sorry|admit|axiom|native_decide|unsafe|opaque|extern|implemented_by|csimp' Pool.lean; then exit 1; fi
t=$(mktemp -d); trap 'rm -rf -- "$t"' EXIT
lean -DwarningAsError=true Pool.lean | tee "$t/report"
test "$(wc -l < "$t/report")" = 20
test "$(grep -cE 'depends on axioms: \[propext(, Classical.choice, Quot.sound)?\]$' "$t/report")" = 20
echo 'Pool.lean: passed'
