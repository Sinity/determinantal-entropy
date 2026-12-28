#!/usr/bin/env bash
# Copyright 2026 Sinity
# SPDX-License-Identifier: Apache-2.0
# Compiles the proof from its sources in a new directory, compares the final statements and their
# axioms with audit.txt, and checks every module a second time with leanchecker.
# Run it from a Mathlib checkout with prebuilt files and Lean 4.37.1: lake env bash PATH/TO/check.sh
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
pin=58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
modules=(IntervalPacking WeightedReads/{Statement,Gibbs,Entropy,Trees,Best,Suffix,Upper,Blocks,Attain,Value,Main} WeightedReads)

lean --version | grep -F 'version 4.37.1,'
mathlib=.
if [ -d .lake/packages/mathlib ]; then mathlib=.lake/packages/mathlib; fi
test "$(git -C "$mathlib" rev-parse HEAD)" = "$pin"
test -z "$(git -C "$mathlib" status --porcelain --untracked-files=no)"
echo "Mathlib $pin, no changed files"

out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
cd "$src"
sha256sum --quiet -c SHA256SUMS
echo "The sources agree with SHA256SUMS"
if grep -nwE 'sorry|admit|axiom|native_decide|unsafe|opaque|extern|implemented_by|csimp|elab|macro|syntax' "${modules[@]/%/.lean}"; then
  echo "Unexpected keyword" >&2
  exit 1
fi
mkdir "$out/WeightedReads"
cp IntervalPacking.lean WeightedReads.lean Audit.lean "$out/"
cp WeightedReads/*.lean "$out/WeightedReads/"

cd "$out"
for m in "${modules[@]}"; do
  if ! lean -j1 -o "$m.olean" "$m.lean" > log; then cat log; exit 1; fi
  echo "compiled $m"
done
lean -j1 Audit.lean > audit.txt
diff "$src/audit.txt" audit.txt
echo "Statements and axioms agree with audit.txt"
if command -v leanchecker > /dev/null; then
  leanchecker "${modules[@]//\//.}"
  echo "leanchecker accepts all ${#modules[@]} modules"
else
  echo "leanchecker is not installed, so the second kernel check was skipped"
fi
