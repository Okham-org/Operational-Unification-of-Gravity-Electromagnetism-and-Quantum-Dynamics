#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=${ARM_BASE:-../../source/arm}
base=$(cd "$base" && pwd)
lean --version | grep 'version 4.38.0-rc2,'
(cd "$base" && sha256sum --quiet -c SHA256SUMS)
(cd "$base/projection" && sha256sum --quiet -c SHA256SUMS)
out=$(mktemp -d)
trap 'rm -f -- "$out"/*.olean "$out"/*.log; rmdir -- "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
compile() {
  local where="$1" m="$2"
  echo "Checking $m"
  if ! (cd "$where" && lean -j2 -DwarningAsError=true -o "$out/$m.olean" "$m.lean") > "$out/$m.log" 2>&1; then
    cat "$out/$m.log"
    return 1
  fi
}
compile "$base/projection/base" Eta
for m in Circuits Projection FeedbackCircuit Controller Analog Composition; do
  compile "$base/projection" "$m"
done
for m in Square Multiples SquareMultiples CubeScale CubeProduct TailBound Calculator Nested; do
  compile "$base" "$m"
done
echo 'Rebuilt all 15 public dependencies'
modules=(Grid Scale Sensor Alias Blind ResolutionJoin Plan ClosedLoop Probe Ratio Limits FinitePilot Termination Screen Selector)
total=0
for m in "${modules[@]}"; do
  compile . "$m"
  cat "$out/$m.log"
  n=$(grep -c '^#print axioms' "$m.lean")
  checked=$(grep -Ec "^'.*' (does not depend on any axioms|depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\])$" "$out/$m.log")
  test "$n" = "$checked"
  test "$n" = "$(grep -c '^theorem ' "$m.lean")"
  diff <(awk '/^theorem /{print $2}' "$m.lean" | sort) <(awk '/^#print axioms/{print $3}' "$m.lean" | sort)
  total=$((total + checked))
done
echo "$total checked statements in ${#modules[@]} new Lean modules"
compile . Demo
test "$(grep -c "^#guard " Demo.lean)" = 8
echo "8 executable Lean checks passed"
python3 -I -S -B controller.py
