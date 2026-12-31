# A charged two-level clock on two paths

Sections 17.4–17.8 of the manuscript use the instrument of Section 6.1 for both the clock delay and the calibrated readout. The clock rates are identified with proper time by assumption. The paths, charge, classical fields, phase couplings and analyser are inputs.

## Formal evidence

The 22 entries in `roots.tsv` belong to `JointProbe.lean`. The historical Lean kernel replay log in `proofs.txt` identifies the source by SHA-256. The module imports Unified and ProbeTests from the unchanged base package. Replaying only the base verifier does not include this module.

| Question | Statements in JointProbe |
| --- | --- |
| Which delay and detector reading follow? | clock_delay, joint_readout, classified_interferometer |
| How do endpoint shifts cancel? | common_endpoints |
| When is the flux invisible? | visibility, blind_iff, flux_only, zero_contrast |
| What does the pulse recover? | recover, unique_tick, internal_pulse, pulse_identifies |
| What does a mixed setting test? | rectangle, anchored_iff, cross_test |
| What is the bound for mixtures of products? | bell_product, separable, correlations, witness |

For a separate replay, start in the extracted archive root with the prebuilt dependencies, absolute LEAN_PATH, PATH and stack limit described in the main README. These Bash instructions use the recorded order of compilation to build the base into a new temporary directory. The original verification built only the required dependencies. Allow space for the temporary compiled modules and proof export.

```bash
set -euo pipefail
ulimit -s 400000
base="$PWD"
out="$(mktemp -d)"
export LEAN_PATH="$out:$LEAN_PATH"
cd "$base/lean"
while read -r tag name rest; do
  if [[ "$tag" == Compiled && -z "$rest" ]]; then
    stem="$(printf '%s' "$name" | tr . /)"
    mkdir -p "$out/$(dirname "$stem")"
    lean -j2 -o "$out/$stem.olean" "$stem.lean"
  fi
done < "$base/checks/verification.txt"
cd "$base/interference"
lean -j2 -DwarningAsError=true -o "$out/JointProbe.olean" JointProbe.lean
mapfile -t roots < <(tail -n +2 roots.tsv | cut -f1)
test "${#roots[@]}" -eq 22
cd "$out"
leanexport JointProbe -- "${roots[@]}" > terms.ndjson
leanchecker --from-export terms.ndjson
printf 'Temporary output in %s\n' "$out"
```

## Finite predictions

Run the following command from the source directory with Python 3 and assertions enabled. It needs only the standard library.

```sh
python3 -B interference/checks.py
```

[The calculation](checks.py) builds eight comparisons from the assumptions of Sections 17.5–17.8. The [reference table](cases.json) retains the predicted class counts and the single observations that resolve a remaining ambiguity. The script compares the independent calculation with that table and reports the [expected output](checks.txt).

- **Mixed setting.** The two synthetic operators and two phase choices give four rows. The mixed reading alone conflates two. Adding the flux measurement separates all four.
- **Complementary pulse.** Enumerate the four roots of unity for the clock and field phases. With the base phase equal to the clock phase, the first reading gives nine classes for sixteen preparations. A half turn on the upper level distinguishes all sixteen. Allowing the base phase to vary independently gives 64 preparations. The calibrated base phase resolves the remaining ambiguity.
- **Coherence.** Compute the joint projective probabilities on the pure and energy-dephased states. Their XZ distributions coincide. Their ZX distributions distinguish the states.

The continuous inverse and the product bound are formal results. These finite predictions, the physical interpretation, the derivation of the electromagnetic phase from potentials and the error estimates in the text are outside the Lean replay.
