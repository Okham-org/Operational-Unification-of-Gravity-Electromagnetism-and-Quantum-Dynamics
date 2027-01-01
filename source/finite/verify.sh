#!/usr/bin/env bash
# Run with Lean 4.38.0-rc2 and absolute paths to compiled Mathlib and dependencies.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
base="$here/../observations/gravity"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
export LEAN_PATH="$tmp:${LEAN_PATH:?Supply the absolute Mathlib library paths}"
lean --version
deps=(Modelos ResponseLaw ResponseNetwork RadialGravity ClockSimilarity Shell Rigidity Exchange Matter Beam Flux ExteriorField Komar Cases Tests Active Layers Resolution Sky)
cp "$base"/base/*.lean "$base"/uniqueness/{Shell,Rigidity}.lean "$base"/exchange/*.lean "$base"/resolution/Sky.lean .
cp "$here"/*.lean .
studies=(JointBox SkyBound SharedSky FinitePairs Receiver SharedBias RadiationIntervals CorrelatedBox OpticalChecks PulseLoss)
for m in "${deps[@]}" "${studies[@]}"; do
  sha256sum "$m.lean"
  if grep -nE '\b(sorry|admit|axiom|unsafe|native_decide)\b' "$m.lean"; then exit 1; fi
  lean -j2 -DwarningAsError=true -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || { cat "$m.log"; exit 1; }
done
for m in "${studies[@]}"; do
  n=$(grep -c '^#print axioms ' "$m.lean")
  test "$(grep -cF 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$m.log")" = "$n"
  grep -F 'depends on axioms:' "$m.log" >> audit
  echo "import $m" >> AllStudies.lean
done
lean -j2 -DwarningAsError=true AllStudies.lean
cat audit
if grep -E 'sorryAx|warning:|error:' audit; then exit 1; fi
n=$(sort -u audit | wc -l)
test "$n" = 77
echo "PASS $n distinct checks in ${#studies[@]} study modules, plus ${#deps[@]} dependencies"
