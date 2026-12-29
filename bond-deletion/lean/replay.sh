#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
version=$(lean --version)
echo "$version"
case "$version" in
  *"version 4.37.1,"*"commit 6be762c4573d467cf3159beda61a8e74cc269a36,"*) ;;
  *) echo 'Expected the release specified in lean-toolchain' >&2; exit 1 ;;
esac
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cp lean-toolchain *.lean "$build/"
(
  cd "$build"
  export LEAN_PATH=.
  for module in VoidProduct BitProduct BiasedFourier Characters Survival Spectrum MergeCharge Deletion Checks; do
    lean -DwarningAsError=true -o "$module.olean" "$module.lean"
  done
  lean -DwarningAsError=true Audit.lean | tee reports
  python3 - <<'PY'
from pathlib import Path
import re

expected = re.findall(r"^#print axioms (\S+)$", Path("Audit.lean").read_text(), re.M)
count = sum(len(re.findall(r"^theorem ", p.read_text(), re.M)) for p in Path(".").glob("*.lean"))
reports = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",
                     Path("reports").read_text(), re.M)
if not expected or len(set(expected)) != count or len(expected) != count:
    raise SystemExit("Check theorem coverage in Audit.lean")
if [name for name, _ in reports] != expected:
    raise SystemExit("Missing or unexpected axiom report")
for name, axioms in reports:
    if axioms and set(axioms.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit("Unexpected axioms for " + name)
print(f"Passed {count} axiom checks")
PY
)
