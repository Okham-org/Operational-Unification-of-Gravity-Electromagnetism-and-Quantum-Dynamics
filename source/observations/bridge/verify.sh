#!/usr/bin/env bash
# Build the joint result using only the two published source groups.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
cp "$here"/../gravity/{base/*.lean,exchange/*.lean,uniqueness/{Shell,Rigidity}.lean,resolution/Sky.lean} .
cp "$here"/../clocks/{TidalBlocks,TidalSurvey,TidalPairs,ContactRates,WorkRates}.lean .
cp "$here"/../clocks/base/{TransportRates,RadiativeBalance,EntropyLink}.lean .
cp "$here"/{SkyClock,SurfaceClock}.lean .
export LEAN_PATH="$tmp:${LEAN_PATH:?Provide absolute paths to compiled Mathlib and its packages}"
lean --version
for m in Modelos ResponseLaw ResponseNetwork RadialGravity ClockSimilarity Shell Rigidity Exchange Matter Beam Flux ExteriorField Komar Cases Tests Active Layers Resolution Sky TransportRates RadiativeBalance EntropyLink WorkRates ContactRates TidalBlocks TidalSurvey TidalPairs SkyClock SurfaceClock; do
  sha256sum "$m.lean"
  lean -j2 -DwarningAsError=true -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || { cat "$m.log"; exit 1; }
done
cat SkyClock.log SurfaceClock.log | tee audit
if grep -E 'sorryAx|warning:|error:' audit; then exit 1; fi
test "$(grep -F 'depends on axioms: [propext, Classical.choice, Quot.sound]' audit | sort -u | wc -l)" = 12
echo "PASS 12 bridge results in two modules"
