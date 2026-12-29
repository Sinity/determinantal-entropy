#!/usr/bin/env bash
# Build just the Mathlib imports. Rebuild all local proofs in a fresh directory.
set -euo pipefail
cd "$(dirname "$0")"
unset LEAN_PATH LEAN_SRC_PATH
test "$(lean --githash)" = 6be762c4573d467cf3159beda61a8e74cc269a36
lean --version
mapfile -t imports < <(awk '/^import Mathlib\./ {print "+" $2 ":olean"}' ReadProduct/*.lean *.lean | sort -u)
lake build "${imports[@]}"
work=$(mktemp -d "$PWD/.lake/replay.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
# Reuse only the external dependencies in the manifest, excluding the
# project's Lake build directory and all other local Lean search paths.
python3 -IB - "$work" <<'PY'
import json, os, subprocess, sys
from pathlib import Path

lock = json.loads(Path("lake-manifest.json").read_text())
pins = {pkg["name"]: pkg["rev"] for pkg in lock["packages"]}
if pins["mathlib"] != "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf":
    raise SystemExit("Unexpected Mathlib revision")
paths = []
for name, rev in pins.items():
    path = (Path(lock["packagesDir"]) / name).resolve(strict=True)
    git = ["git", "-C", str(path)]
    if subprocess.check_output(git + ["rev-parse", "HEAD"], text=True).strip() != rev:
        raise SystemExit(f"Revision mismatch for {name}")
    subprocess.run(git + ["diff", "--quiet", "HEAD", "--"], check=True)
    print(name, rev)
    paths.append(str(path / ".lake/build/lib/lean"))
Path(sys.argv[1], "dependencies").write_text(os.pathsep.join(paths))
PY
sha256sum lean-toolchain lakefile.toml lake-manifest.json ReadProduct/*.lean *.lean replay.sh
mkdir "$work/ReadProduct"
cp ReadProduct/*.lean "$work/ReadProduct/"
cp *.lean "$work/"
cd "$work"
export LEAN_PATH="$work:$(cat dependencies)"
for module in ReadProduct/{Face,Extremes,Bits,Support,Resample,Block,Iteration,Domination,Copies,Sharpness} \
    Overlap Checks; do
  echo "Checking $module"
  lean -DwarningAsError=true -o "$module.olean" "$module.lean"
done
for module in IntegrationChecks Audit; do
  lean -DwarningAsError=true "$module.lean" | tee -a report.txt
done
python3 -IB - <<'PY'
import re
from pathlib import Path
expected = [s.split()[-1] for p in ("IntegrationChecks.lean", "Audit.lean")
            for s in Path(p).read_text().splitlines() if s.startswith("#print axioms ")]
reports = re.findall(r"'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",
                     Path("report.txt").read_text(), re.DOTALL)
if not expected or sorted(expected) != sorted(name for name, _ in reports):
    raise SystemExit("Missing or unexpected reports")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, axioms in reports:
    extra = set(axioms.replace(",", " ").split()) - allowed
    if extra:
        raise SystemExit(f"Unexpected axioms for {name} {extra}")
print(f"Passed {len(reports)} axiom checks")
PY
