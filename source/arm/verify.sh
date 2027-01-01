#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=${PENDULUM_BASE:-projection}
base=$(cd "$base" && pwd)
lean --version | grep 'version 4.38.0-rc2,'
(cd "$base" && sha256sum --quiet -c SHA256SUMS)
echo 'Public pendulum dependencies verified'
out=$(mktemp -d)
trap 'rm -f -- "$out"/*.olean "$out"/*.log; rmdir -- "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
compile() {
  local where="$1" m="$2"
  if ! (cd "$where" && lean -j2 -DwarningAsError=true -o "$out/$m.olean" "$m.lean") > "$out/$m.log" 2>&1; then
    cat "$out/$m.log"
    return 1
  fi
}
compile "$base/base" Eta
for m in Circuits Projection FeedbackCircuit Controller Analog Composition; do
  compile "$base" "$m"
done
echo 'Rebuilt Eta and six public dependencies'
modules=(Discovery Intervention Joint Counterexample PairExchange KernelChecks
         Continuations FiniteDiscovery Symmetry ArmEcho Revision ArmRevision
         Square Multiples SquareMultiples CubeScale CubeProduct TailBound Calculator Nested)
total=0
for m in "${modules[@]}"; do
  echo "Checking $m"
  compile . "$m"
  cat "$out/$m.log"
  n=$(grep -c '^#print axioms' "$m.lean")
  checked=$(grep -Ec "^'.*' (does not depend on any axioms|depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\])$" "$out/$m.log")
  test "$n" = "$checked"
  test "$n" = "$(grep -Ec '^(theorem |def boundaries )' "$m.lean")"
  total=$((total + checked))
done
echo "$total checked declarations in ${#modules[@]} new Lean modules"
python3 -B identify.py
python3 -B revision.py
python3 -B square.py
python3 -I -S -B cube.py
