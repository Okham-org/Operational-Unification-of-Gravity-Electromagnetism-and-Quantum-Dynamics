#!/usr/bin/env bash
# Run with Lean 4.38.0-rc2 and prebuilt Mathlib. Olean paths must be absolute.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ -n "${1:-}" ]]; then
  root=$(realpath "$1")
  export PATH="$root/lean-4.38.0-rc2-linux/bin:$PATH"
  paths=$(printf '%s:' "$root"/pkgs/*/.lake/build/lib/lean)
  export LEAN_PATH="${paths%:}"
fi
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
export LEAN_PATH="$tmp:${LEAN_PATH:?Supply the absolute Mathlib dependency paths}"
lean --version
cp "$here"/base/*.lean "$here"/*.lean .
base=(Modelos TransportRates RadiativeBalance EntropyLink LinearFluidInvariant PowerClock ClockInvariant)
new=(AccountFreedom FiniteFreedom ClockChange WorkRates ContactRates WorkWitness PressureGauge ResponseLaw Calibration
  TidalBlocks TidalSurvey TidalCalibration TidalPairs TidalVacuum TidalTensor TidalPlanes Pulse ExchangeRate Joint ClockPressure VacuumWindow SameRecords ExternalScale)
for m in "${base[@]}" "${new[@]}"; do
  sha256sum "$m.lean"
  if grep -nE '\b(sorry|admit|axiom|unsafe|native_decide)\b' "$m.lean"; then exit 1; fi
  lean -j2 -o "$m.olean" "$m.lean" 2>&1 | tee "$m.log"
  if grep -E 'sorryAx|warning:|error:' "$m.log"; then exit 1; fi
done
for m in "${new[@]}"; do
  n=$(grep -c '^#print axioms ' "$m.lean")
  test "$(grep -cF 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$m.log")" = "$n"
  grep -F 'depends on axioms:' "$m.log" >> results
done
n=$(sort -u results | wc -l)
test "$n" = 155
echo "PASS $n distinct new checks in ${#new[@]} modules, plus ${#base[@]} dependencies"
