#!/usr/bin/env bash
# Copyright 2026 Sinity
# SPDX-License-Identifier: Apache-2.0
# Compiles the proof from its sources in a new directory, compares definitions, statements and axioms
# with audit.txt, and checks every module a second time with leanchecker.
# Run lake env bash check.sh here after lake exe cache get.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
pin=58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
modules=(Prediction/{Statement,Process,Cylinder,Regression,Distance,Torus,Symbol,Lower,Average,Necessity,Condition,Weighted,Trace,Box,Stationary,Bounds,Theorem} Prediction)

cd "$src"
lean --version | grep -F 'version 4.37.1,'
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "$pin"
test -z "$(git -C .lake/packages/mathlib status --porcelain --untracked-files=no)"
echo "Mathlib $pin, no changed files"
sha256sum --quiet -c SHA256SUMS
echo "The sources agree with SHA256SUMS"
if grep -nwE 'sorry|admit|axiom|native_decide|unsafe|opaque|extern|implemented_by|csimp|elab|macro|syntax' "${modules[@]/%/.lean}"; then
  echo "Unexpected keyword" >&2
  exit 1
fi

out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
mkdir "$out/Prediction"
cp Prediction.lean Audit.lean "$out/"
cp Prediction/*.lean "$out/Prediction/"
# Only the packages of the project and the new directory are searched, no earlier build of these files.
path=$out
IFS=: read -ra dirs <<< "$LEAN_PATH"
for d in "${dirs[@]}"; do
  if [ ! -e "$d/Prediction.olean" ]; then path=$path:$d; fi
done
export LEAN_PATH=$path
cd "$out"
for m in "${modules[@]}"; do
  if ! lean -j1 -o "$m.olean" "$m.lean" > log; then cat log; exit 1; fi
  echo "compiled $m"
done
lean -j1 Audit.lean > audit.txt
diff "$src/audit.txt" audit.txt
echo "Definitions, statements and axioms agree with audit.txt"
if command -v leanchecker > /dev/null; then
  leanchecker "${modules[@]//\//.}"
  echo "leanchecker accepts all ${#modules[@]} modules"
else
  echo "leanchecker is not installed, so the second kernel check was skipped"
fi
