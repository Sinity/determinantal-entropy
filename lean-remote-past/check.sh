#!/usr/bin/env bash
# From the pinned project, run lake env bash /path/to/check.sh
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)/RemotePast.lean"
lean --version | grep -F 'version 4.37.1,'
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cp "$src" "$out/RemotePast.lean"
cd "$out"
sha256sum RemotePast.lean
lean -j1 -o RemotePast.olean RemotePast.lean
cat > Audit.lean <<'LEAN'
import RemotePast
#print RemotePast.Side
#print RemotePast.Side.gap
#print RemotePast.Side.radius
#check RemotePast.pinsker
#check RemotePast.budget
#check RemotePast.Side.likelihood
#check RemotePast.Side.average
#check RemotePast.width
#check RemotePast.forgetting
#check RemotePast.sharp_at_one
LEAN
names=(
  RemotePast.{pinsker,total_succ,positive,budget,width,forgetting,sharp_at_one}
  RemotePast.Side.{run,likelihood,convergence,average,log_run,vanish,nonneg}
)
printf '#print axioms %s\n' "${names[@]}" >> Audit.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -j1 Audit.lean | tee audit.log
for name in "${names[@]}"; do
  grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log ||
    { echo "Missing or unexpected axiom report for $name" >&2; exit 1; }
done
echo "Verified ${#names[@]} theorem reports."
