# Updating weights and testing a three-port response

Read Sections 6.9, 17.3.4 and 18.13–18.13.5 in the general manuscript. Its final proof guide points to particular theorems. Keep this directory beside [exchange](../exchange/README.md) and [lean](../lean/).

## Reproduce the checks

From the extracted source directory use Python 3.11 or later.

```sh
python3 -B optical/verify.py
python3 -B optical/verify.py --lean
```

The first command reruns both numerical scripts and solves all 29 [rational systems](matrices.json) with [exact arithmetic](../exchange/balance.py). It requires only the Python standard library. The second command adds the formal checks.

Set LEAN_ROOT to the directory containing lean-4.38.0-rc2-linux/bin/lean and built Mathlib dependencies under pkgs/*/.lake/build/lib/lean. The [Lean verifier](../exchange/verify-lean.py) checks the source hash of Modelos.lean. Neither command downloads dependencies.

The combined Lean check compiles 22 modules with warnings treated as errors, compares the 123 prior axiom reports, enumerates all 47 new declarations and checks dependencies against propext, Classical.choice and Quot.sound. The [reference reports](verified.txt) list the new declarations and their dependencies. The proof files and the arithmetic checks have distinct scopes.

| Source | Result and inputs |
| --- | --- |
| [AxiomWeights](AxiomWeights.lean) | The operational account admits any second split in the open unit interval after the same first split. Composition, continuity and translation equivariance in log odds characterize the extra update rule. |
| [OpticalResponse](OpticalResponse.lean) | Steady response formulas, an optional pump closure, three directional signs and the difference between unknown and calibrated minima. |
| [WeightTest](WeightTest.lean) | Pair contrast bound, the normalized response coordinate, contrasts under heating, inverse line, and the envelope for a partially heated reference. |
| [JointRings](JointRings.lean) | The ideal model with common hot detunings within each row and fixed cold minima across levels gives a cap on any third ratio from the first two rows. The conservative input bounds are hypotheses. |
| [liu_power.py](liu_power.py) | Table values, three extrapolations and sensitivity of the single-ring model. Integer power comparisons enclose fractional powers of ten at the bounds. |
| [joint.py](joint.py) | Checks the premises for the joint cap and the dB conversion. The central fits use floating point. The pair 31 value at 15 dBm enters the comparison and the independent inverse constraint only. |
| [infer.py](infer.py) | Constructs exact systems in tenths of a dB or dimensionless rational coefficients. Elimination gives an affine relation between the two nonnegative slacks and the inverse floor parameter. The sign of a slack is imposed externally. |

## Physical inputs and limits

[Liu et al.](https://www.nature.com/articles/srep10190.pdf#page=6) report pairwise blocking extinction ratios in Table 1. In the order 12, 23, 31 the rows in dB are (10.5, 23, 15), (12.5, 27, 19), (17.3, 33, 23) at 11, 13 and 15 dBm. Pair orientations come from the preferred route in Fig. 1. We do not digitize Fig. 6. The 15 dBm values and Fig. 5 are counted together. No published uncertainty is inferred from decimal precision. A half-dB perturbation is an illustrative sensitivity test.

Use [Bogaerts et al., Eqs. (5)–(6)](https://www.photonics.intec.ugent.be/download/pub_3105.pdf#page=4) for the ring lines. Comparing different launch levels as if all pairs shared a common spectral setting is an explicit assumption. Table 1 accompanies a sweep. Independent minima, branch drives and matched spectral scans would be needed for a prospective physical test.

The normalized through fraction, the ratio of raw intensities in opposite launches and the sum of pair contrasts are different observables. The retrospective equal-increment extrapolation assumes a specific law for the second of them and a log-power coordinate. Incident power, steady thermal load, log detuning step and cumulative exchanged energy cannot be interchanged without calibration. The full response is coupled to a pump and to loss channels.

These calculations use the physical hypotheses and observations identified above. The proof files establish conditional claims.
