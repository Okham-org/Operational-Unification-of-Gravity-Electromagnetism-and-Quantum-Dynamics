# The Planck scale and the cost of distinguishing two preparations

Sections 18.9.2–7 and 21.3.6 ask whether conservation and a record of change entail a minimum observable length. The ideal account permits arbitrarily small steps at fixed energy. A positive detection threshold, a phase experiment and a bound on localized energy have distinct implications. The readout law and the identification of energy as a gravitational source are supplied separately.

## Reproduction

From the extracted source tree, run the first command with Python 3.11 or later to recalculate the equations and controls. The second command adds formal proof checking.

~~~sh
python3 -B planck/verify.py
python3 -B planck/verify.py --lean
~~~

See [the toolchain instructions](../optical/README.md) for the optional Lean audit. The joint audit imports 61 modules and checks 539 named declarations, including all 462 earlier reports and 77 additional results and intermediate lemmas. The [reference reports](verified.txt) list the 77 additions. The checker treats warnings as errors and permits only propext, Classical.choice and Quot.sound.

## What was proved

| Module | Scope |
| --- | --- |
| [ResolutionAccount](ResolutionAccount.lean) | The three operational laws hold along a sequence of positive, conserving transfers at one fixed calibration. Exact readings and a fixed positive threshold give different outcomes. |
| [DetectorLimit](DetectorLimit.lean) | The maximum received fraction is 3−2√2. Optimizing over positive references gives different cutoffs for a fixed energy threshold and an inverse-length requirement. |
| [PhaseResolution](PhaseResolution.lean) | A balanced interference signal implies a lower energy cost at a given click probability. The first successful phase attains it. Repetition can overcome any positive separation in the idealized decision problem. |
| [CompactProbe](CompactProbe.lean) | The window for a lower energy requirement and strict spherical compactness. Includes a fixed background and separate algebraic examples of additive resource constraints. The latter model an assumed total cost, separate from the independent detection probabilities. |
| [PlanckWindow](PlanckWindow.lean) | Exact feasibility for the specified phase test with compactness. A common positive floor across designs requires a uniform coefficient bound. |
| [Exposure](Exposure.lean) | For any finite list of independent positive-energy probes, detection probability at least p and a per-probe cap give a necessary cubic exposure inequality. |
| [ShotBudget](ShotBudget.lean) | An explicit sufficient integer trial count gives matching asymptotic orders at fixed calibration for the ideal decision rule. |
| [FalseClicks](FalseClicks.lean) | The same rule with independent background events and a false-alarm constraint has a necessary apparatus-dependent bound. |

## Equations and controls

[identify.py](identify.py) constructs 89 rational systems. Ten check dimensional exponents. Seven recover how the single-shot boundary scales with each log input. Three remove one or both boundary equations. Sixty-four test subsets of six possible calibrations with the three physical constants held fixed. One tests a single calibration of the composite factor. Four check the scaling exponents of the small-angle envelope. The program checks ranks and verifies the solutions by substitution. See [matrix records](matrices.json) and [output](identification.txt).

In the logarithmic systems, x and E refer to changes in the length and energy at the boundary. The columns h,g,c refer to reduced Planck constant, gravitational coupling and light speed. The letters a,k,t,z refer to the threshold angle, path multiplier, localized fraction and radius multiplier. A measures a−k and B measures t−z. Twenty-five of the 64 subsets determine the boundary, with minimal sets AB, akB, tzA and aktz. These are calibration statements about the specified equations. A dynamical collapse law remains an additional assumption.

[control.py](control.py) checks 400 rational gain examples. The remaining [numerical controls](control.txt) use dimensionless inputs and floating-point elementary functions. They test both sides of the endpoint, the first successful trial count and the false-alarm rates at the same counts. These are synthetic data. There is no claim of a physical sub-Planckian measurement, a minimum distance in nature or validation of a model of quantum gravity.
