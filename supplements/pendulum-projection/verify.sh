#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep 'version 4.38.0-rc2,'
base=./base
test -f "$base/Eta.lean"
echo "ead862cca1f8a7fc710099cc944ef93b96d6d5637884213977a7a7784557e68f  $base/Eta.lean" | sha256sum --quiet -c -
out=$(mktemp -d)
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
(cd "$base"; lean -j2 -DwarningAsError=true -o "$out/Eta.olean" Eta.lean > "$out/original.log")
for m in Circuits Projection Sampling Fringe; do
  lean -j2 -DwarningAsError=true -o "$out/$m.olean" "$m.lean" | tee "$out/$m.log"
  test "$(grep -c '^#print axioms' "$m.lean")" = "$(grep -Ec "^'.*' depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]$" "$out/$m.log")"
done
python3 -B controls.py
