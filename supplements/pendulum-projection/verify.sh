#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep 'version 4.38.0-rc2,'
echo 'ead862cca1f8a7fc710099cc944ef93b96d6d5637884213977a7a7784557e68f  base/Eta.lean' | sha256sum --quiet -c -
out=$(mktemp -d)
trap 'rm -f -- "$out"/*.olean "$out"/*.log; rmdir -- "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
(cd base; lean -j2 -DwarningAsError=true -o "$out/Eta.olean" Eta.lean > "$out/Eta.log")
for m in Circuits Projection Sampling Fringe FeedbackCircuit Controller Analog \
         Composition Word AnalogWide Delay AffineLimit Calibration Noise \
         Identifiability Selection; do
  lean -j2 -DwarningAsError=true -o "$out/$m.olean" "$m.lean" | tee "$out/$m.log"
  n=$(grep -c '^#print axioms' "$m.lean")
  checked=$(grep -Ec "^'.*' (does not depend on any axioms|depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\])$" "$out/$m.log")
  test "$n" = "$checked"
done
for test_file in controls feedback limits analog calibration blind; do
  python3 -B "$test_file.py"
done
