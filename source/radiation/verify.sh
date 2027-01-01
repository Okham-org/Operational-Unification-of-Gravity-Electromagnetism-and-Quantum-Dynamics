#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
lean --version
modules=(RadiationScale Tetra ThermalBridge Complementary WindowBridge TorqueBeam Compensation Tides PhotonForce Rocket)
for m in "${modules[@]}"; do
  lean -DwarningAsError=true -j2 -o "$work/$m.olean" "$m.lean" > "$work/log" || { cat "$work/log"; exit 1; }
  cat "$work/log"
  grep -c '^#print axioms ' "$m.lean" > "$work/n"
  n=$(grep -Ec "^'.*' depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]$|^'.*' does not depend on any axioms$" "$work/log")
  test "$n" = "$(cat "$work/n")"
  echo "import $m" >> "$work/Combined.lean"
  echo "PASS $m $n"
done
lean -DwarningAsError=true -j2 "$work/Combined.lean"
echo 'PASS combined import'
