#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Rebuild the two-sided process, the certificate and the joint comparison.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
if (( $# > 1 )); then echo 'Usage: bash check.sh [NEW_DIRECTORY]' >&2; exit 2; fi
if (( $# )); then
  mkdir "$1"
  root=$(cd "$1" && pwd)
else
  root=$(mktemp -d)
  root=$(cd "$root" && pwd)
  trap 'rm -rf -- "$root"' EXIT
fi

# Use the same compiler, dependencies and copy of Renewal.Process throughout.
unset LEAN_PATH
cd "$src/../renewal"
compiler="$(lean --print-prefix)/bin/lean"
"$compiler" --version | grep -F '6be762c4573d467cf3159beda61a8e74cc269a36'
if [[ -z ${PROCESS34_MATHLIB_PATH:-} ]]; then
  lake build Mathlib.Probability.IdentDistrib Mathlib.Data.Nat.Nth \
    Mathlib.MeasureTheory.Constructions.KolmogorovExtension
  PROCESS34_MATHLIB_PATH=$(lake env printenv LEAN_PATH)
  export PROCESS34_MATHLIB_PATH
fi
bash "$src/../process34/check.sh" "$root/upper"
out="$root/lower"
mkdir "$out"
cp "$src"/*.lean "$out/"
cd "$out"
export LEAN_PATH="$PWD"
python3 -I -B "$src/generate.py" "$src/../../programs/lower/pair/witness.json"
python3 -I -B - "$src/generated.sha256" <<'PYHASH'
from hashlib import sha256
from pathlib import Path
import sys
entries = Path(sys.argv[1]).read_text().splitlines()
for line in entries:
    digest, name = line.split()
    if sha256(Path(name).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"input mismatch in {name}")
print(f"Matched {len(entries)} generated input hashes")
PYHASH
compile() {
  local m
  for m in "$@"; do
    echo "$m"
    "$compiler" -j2 -DwarningAsError=true -o "$m.olean" "$m.lean"
  done
}
compile IntPanelBasic IntPanelData ShiftData ShiftModel ShiftCoordinates ShiftPowers \
  ShiftIdentity ShiftPanelData IntShift IntShiftLink IntPanelRays IntPanelCheck \
  IntPanelFrames IntPanelRow0 IntPanelRows1To14 IntPanelRows15To28 \
  IntPanelAll IntPanel FiveWitness
LC_ALL=C awk '/^namespace HardCoreTransfer\./ { ns = $2 }
     /^theorem / { print "#check " ns "." $2; print "#print axioms " ns "." $2 }
    ' IntPanel*.lean Shift*.lean IntShift*.lean FiveWitness.lean >> Audit.lean
"$compiler" -j2 -DwarningAsError=true Audit.lean > integer.log
export LEAN_PATH="$PWD:$PROCESS34_MATHLIB_PATH"
compile WindowLawDefs GapRealization ConeShift FiveAction PowerShift DirectModel DirectShift DirectLift
"$compiler" -j2 -DwarningAsError=true CheckDirectLift.lean > transfer.log
export LEAN_PATH="$PWD:$root/upper:$PROCESS34_MATHLIB_PATH"
compile WindowLaw
"$compiler" -j2 -DwarningAsError=true CheckWindow.lean > window.log
compile Bounds
"$compiler" -j2 -DwarningAsError=true CheckBounds.lean | tee bounds.log
python3 -I -B - <<'PY'
from pathlib import Path
import re
for name, count in (("integer", 109), ("transfer", 26), ("window", 24), ("bounds", 8)):
    text = Path(name + ".log").read_text()
    reports = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", text, re.M)
    if len(reports) != count:
        raise SystemExit(f"missing axiom reports in {name}")
    for decl, deps in reports:
        extra = set(deps.replace(",", " ").split()) - {"propext", "Classical.choice", "Quot.sound"}
        if extra:
            raise SystemExit(f"{decl}: {extra}")
    print(f"{name} passed ({count} axiom reports)")
PY
