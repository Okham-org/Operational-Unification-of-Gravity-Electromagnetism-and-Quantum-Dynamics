# Which readings admit one explanation?

This supplement to *On the Relational Foundations of Physical Reality* 0.27 accompanies §§16.40–16.45, 19.3.7 and 21.3.10. All examples are synthetic. The error bars describe allowed corrections. They are not confidence intervals.

The two reserved light directions use the same nine inputs. In a common frame with known directions, suppose each reading can be corrected by at most 0.01. Opposite residuals of +0.03 and −0.03 pass separately. Their best common fit requires exactly 297/24400 per reading. The upper bound comes from an explicit correction to all eleven readings. A linear combination of the two residuals proves that no smaller budget suffices.

## Repeat the controls

Run these commands in this directory with Python 3.12 and Bash. They require only the standard library. In the compact archive this directory is `finite/`. Keep its sibling `observations/` for the formal check.

```bash
set -eo pipefail
for study in controls heterogeneous crosschecks pulses
do
  python3 -IB "$study.py" | diff -u "$study.txt" -
done
```

* [Main control](controls.py) derives both prediction rows by rational elimination. It checks all 2,048 error vertices for the two reserved readings, constructs a common fit on the threshold, and evaluates the finite clock example.
* [Heterogeneous errors](heterogeneous.py) changes the error allowed on the positive z axis. For one fifth of the usual allowance, the common radius becomes 162/133 times the unit discrepancy parameter. A fixed contrast need not remain optimal when budgets change.
* [Shared errors, radiation and optics](crosschecks.py) checks 196 calibration cases, a prediction made without the surface measurement and the screen rotation example. The six wave checks use floating point with absolute tolerance 1e-14.
* [Delivery efficiency](pulses.py) checks 144 cases independently by intersecting boundary lines in the plane of the two products. Changing from a full error rectangle to a single additive offset can reverse a decision.

## Formal verification

Use Lean 4.38.0-rc2 with prebuilt Mathlib at commit `3b556f815b813d7d43e156c4ffc2c07abb413ce0`. Put Lean on PATH and set LEAN_PATH to the colon-separated absolute paths of the compiled Mathlib and dependency libraries. Do not include other project modules. The verifier builds in a temporary directory, stops on warnings and checks all ten study modules together.

```bash
lean --version
bash verify.sh
```

The [reference transcript](verification.txt) reports 77 declarations including intermediate lemmas, excluding 19 supporting modules from the earlier gravity study. The allowed Lean axioms are `propext`, `Classical.choice` and `Quot.sound`. The physical assumptions are explicit premises of the models.

| Paper | Formal sources | Checked statements |
| --- | --- | ---: |
| §16.40 | [Separation](JointBox.lean) and [shared calibration](CorrelatedBox.lean) | 11 |
| §§16.41–42 | [Single fit](SkyBound.lean), [opposite rays](SharedSky.lean) and [common offset](SharedBias.lean) | 23 |
| §§16.43–44 | [Finite spacing](FinitePairs.lean) and [radiation intervals](RadiationIntervals.lean) | 31 |
| §16.45 | [Optical checks](OpticalChecks.lean) | 5 |
| §19.3.7 | [Scalar anchors](Receiver.lean) and [pulse losses](PulseLoss.lean) | 7 |

## Interpret the results

A successful angular fit leaves a multiple of the metric undetermined. Identification with the Ricci tensor requires independent physical input. The radiation prediction assumes the comoving isotropic model with zero cosmological constant. It uses exact radius and the stated common normalization. If the null and temporal measurements have correlated errors, apply the shared constraints before comparing the withheld reading.

The two pulse bounds assume exact sent energies, a common response and an independent bound on changes of delivery efficiency. These controls give conditions for compatibility. They do not measure Newton's constant.
