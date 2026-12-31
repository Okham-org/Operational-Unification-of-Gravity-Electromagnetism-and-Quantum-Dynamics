# Six absolute probe transmissions

Sections 17.3.5 and 18.13.6–18.13.10 of the manuscript define the input boundary and the forward equations. The first index denotes the input. Each launch prepares its own stationary ring state. All six outputs are linear power fractions on the selected probe band. An incident probe energy can be multiplied by the corresponding fraction during a stationary exposure.

## Independent inputs

The cited [device description](https://www.nature.com/articles/srep10190#Fig1) and [microring intensity equations](https://www.photonics.intec.ugent.be/download/pub_3105.pdf#page=4) motivate this model. The specified widths and gaps are not splitter efficiencies or coupling amplitudes. Both wavelengths must be specified. Characterizing an actual chip from its design would require a full optical and thermal calculation or additional independent information. A direct path model omits backscatter, returns through the junction and heating of one ring by the other. The stationary branch uses aligned cold resonances, a local response and constant linewidths.

Run the following from the extracted source directory with Python 3.11 or later. Supply a JSON object with all 19 keys from an independent characterization to evaluate a particular device. No key is estimated from the measured outputs. There are deliberately no default values for the experimental chip.

```sh
python3 -B forward/predict.py independent.json
```

| Keys | Physical meaning |
| --- | --- |
| P, g1, g2 | Positive launched pump power at the input reference plane and two positive conversion factors to direct drives F and G. Use consistent units. |
| A, B | Positive pump coefficients α₁ and α₂ in the stationary loading law. |
| U, V | Positive probe coefficients β₁ and β₂ in the detuning coordinates. |
| L, m | Upper weak-feed factor λ for ring 1 and effective minority pump ratio for ring 2. Require 0 < L < 1 and 0 < m ≤ 1/2. |
| r, s, h | Positive factors in the cascades. r includes weak loading of ring 2 and propagation. s includes the pump drop peak of ring 2 and propagation. h is the pump through floor of ring 1. Require r < 1 and s,h ≤ 1. |
| a, b, k | Positive reciprocal probe branch and inter-ring power transfers. Require a ≥ b, a+b ≤ 1 and k ≤ 1. The simplified cubic inequality additionally requires b ≤ m. |
| e, f, d, c | Positive through minima of rings 1,2 followed by their absolute drop peaks, all at the probe band. Require e+d ≤ 1 and f+c ≤ 1. |

The script uses floating-point bisection and checks its residual. It covers the interior case. The symbolic results also address some boundary cases. A parameter supplied at one wavelength is not automatically transferred to another. The input list provides sufficient effective quantities rather than a count of the minimal number of independent material parameters.

## Verification

```sh
python3 -B forward/verify.py
python3 -B forward/verify.py --lean
```

The first command tests 57 [rational systems](matrices.json) using exact arithmetic, 64 synthetic parameter combinations and a negative control for the cross-wavelength hypothesis. No synthetic case represents a measurement. The numerical forward path reads no optical data table. The negative control has b > m, satisfies the scaled inequality and violates the simplified one.

See [the toolchain instructions](../optical/README.md) for the optional Lean audit. The second command checks 27 modules and 213 declarations, retaining all prior 170 reports. See the 43 additional [dependency reports](verified.txt).

The first six tests concern three separate budgets with three residuals. The next 48 consider all subsets of the three known reciprocal probe links with fixed line responses, across all six targets. The last three check recombination. Log changes concern positive transmissions. The linear solver checks equalities only. The inequalities and operational witnesses are proved separately.

| Lean module | Purpose |
| --- | --- |
| [SixLaws](SixLaws.lean) | Operational account with residuals, pair scales and conditional inversion. |
| [SixPaths](SixPaths.lean) | Optical component algebra, losses, path products, ordering and mixed bounds. |
| [ForwardLimits](ForwardLimits.lean) | Elimination of the cold minimum, cubic envelope and constructed wavelength control. |
| [DriveMap](DriveMap.lean) | Stationary preparation from independent effective inputs. |
| [SixBridge](SixBridge.lean) | Embedding into the operational account, probe-link changes, countermodel and absolute bound. |

The three-port example is retrospective. Output data from Sections 18.13–18.13.5 were already known to the investigators and have no role as inputs to the forward solver. The numbers of the inequalities follow from the stated restrictions, not a fit. The case with a zero through minimum and equal feeds attains the inclusive algebraic envelope only.
