# Operational Unification of Gravity, Electromagnetism and Quantum Dynamics

**[On the Relational Foundations of Physical Reality](On_the_Relational_Foundations_of_Physical_Reality_v0.30_Draft.pdf)**

[Alejandro Teixeira Muñoz](https://orcid.org/0009-0004-0151-035X) · Draft 0.30 · 1 January 2027 · 377 pages · Not peer reviewed

[Read the paper](On_the_Relational_Foundations_of_Physical_Reality_v0.30_Draft.pdf) · [Cover and abstract](Cover_v0.30.pdf) · [Main source ZIP](On_the_Relational_Foundations_of_Physical_Reality_v0.30_Draft_Sources.zip) · [Reproduction guide](source/README.md) · [Equation plate](supplements/equations/README.md) · [When must the three estimates agree?](supplements/gravity-necessity/README.md) · [Conductor 389](supplements/bsd-independent/README.md) · [Exactness and Sha](supplements/bsd-exactness/README.md)

[Energy received by the source](supplements/source-exchange/README.md) · [Weighted balance and the conductor-389 coefficient](supplements/bsd-balance/README.md) · [Pendulum projection and adaptive control](supplements/pendulum-projection/README.md) · [Adaptive resolution](supplements/pendulum-resolution/README.md)

How does a source’s energy distribution shape the interference pattern of a charged quantum clock? In a static, spherically symmetric model of Einstein gravity, energy density, pressure and boundary conditions determine relative clock rates. When the clock travels along two paths, magnetic flux shifts the fringes. The difference in proper time and the splitting between two equally populated levels determine their visibility.

The paper follows this prediction from the source to the detector. It also examines feedback in a coupled model, where the quantum state contributes to the current and stress that generate the fields governing its evolution. Gravity remains classical in that model. The three starting postulates leave the physical action and coupling constants open.

## Read by topic

The [twelve thematic PDFs](readings/v0.30/README.md) reproduce all 377 article pages with a short guide for each volume. [Download the collection](Readings_v0.30.zip). For a quick assessment, begin with [the 26 results selected for review](readings/v0.30/11-review.pdf) and [the proof guides](readings/v0.30/12-evidence.pdf).

| Foundations and gravity | Quantum dynamics and measurement | Predictions and review |
| --- | --- | --- |
| [1. What can a measurement preserve?](readings/v0.30/01-foundations.pdf) | [5. When the state acts on its source](readings/v0.30/05-dynamics.pdf) | [9. What would challenge the model?](readings/v0.30/09-predictions.pdf) |
| [2. Geometry from relative clock rates](readings/v0.30/02-clock-geometry.pdf) | [6. Recovering a gravitational coupling](readings/v0.30/06-gravitational-scale.pdf) | [10. The arm as a calculator](readings/v0.30/10-arm.pdf) |
| [3. Gravity, pressure and curvature](readings/v0.30/03-gravity.pdf) | [7. From mechanics to the Planck scale](readings/v0.30/07-observations.pdf) | [11. Which claims survive a new test?](readings/v0.30/11-review.pdf) |
| [4. Energy exchange and interference](readings/v0.30/04-interference.pdf) | [8. Optical paths and thermal response](readings/v0.30/08-optics.pdf) | [12. How to check the results](readings/v0.30/12-evidence.pdf) |

## When can one calculation become the input to another?

[Sections 20.6–20.20](readings/v0.30/10-arm.pdf) begin with the two settings of an interference measurement. A pair of projections can supply its next command. A change of coordinates puts the direction on a square boundary. Weighted arms then evaluate finite sums and products, including a nested test with 130 arms. For the alternating series the paper separates the error of the representation from the error of omitting the remaining terms.

The same chapters ask which rules a new exchange invalidates. Under a fixed linear response on the plane, three complete readings can determine a conserved quantity. The points (4,0), (3,2) and (5/2,3) identify a reading proportional to **2x+y**. Another law fits the entire orbit but disagrees on a new preparation. For two linear responses with the contraction and identification hypotheses of Section 20.19, a common nonconstant continuous invariant exists exactly when the two directions of change are parallel.

[Proofs and examples](source/arm/README.md) · [Guía en español](source/arm/README.es.md) · [158 audited declarations](source/arm/verification.txt) · [Download the arm study](Arm_Calculations_v0.30.zip)

### How much resolution does a calculation need?

A [supplement to draft 0.30](supplements/pendulum-resolution/README.md) asks how an arm can choose both the term count and the measurement grid without knowing the answer. For ζ(2) at a requested absolute error of 0.005, a selector limited to 15 fractional bits takes 32 terms. Given up to 24 bits, it chooses **16 terms at 17 bits** under the same cost rule. The certificate accounts for truncation, coordinate rounding and uncertainty in the divisor. It requires a repeatable signal and a record of the second arm’s completed turns.

[94 Lean declarations and eight executable checks](supplements/pendulum-resolution/verification.txt) · [Guía en español](supplements/pendulum-resolution/README.es.md) · [Download with public dependencies](Pendulum_Resolution.zip)

## What can two receivers tell us without a known zero?

[Section 19.3.9.1, page 282](On_the_Relational_Foundations_of_Physical_Reality_v0.30_Draft.pdf#page=282) asks whether two detectors with fixed gains and unknown offsets can explain three pairs of readings. For the synthetic pairs (2, 6), (6, 2) and (3, 4), the smallest feasible error per coordinate is **1/4**. At that threshold the gains must agree. Their common scale remains free at one delivered energy.

A second, independently calibrated delivered energy can identify both gains if the first two splits differ and the offsets and gains stay fixed. These are conditional calibration results. The experiment to measure a shared gravitational coupling remains open.

[Assumptions and reproduction](source/receivers/Chapter.md) · [Ten Lean checks](source/receivers/Robust.lean) · [Exact rational example](source/receivers/check.py)

## Can a measurement with matter predict the response to light?

Four light directions arranged as a tetrahedron suffice to recover an angular mean. Combining this mean with clock readings separates energy density from the pressure contribution under Einstein's equation. A change of known energy density can then calibrate the coupling. Pages 117–120 identify the assumptions and show how unresolved shear could imitate a signal.

Pages 280–283 compare a split energy transfer, a field and spin measurement and a local radiation experiment. Eight estimates reconstructed from published torsion data use matter as the source. The light-source response is a forecast. Pages 288–291 apply the same accounting of energy and momentum to local tidal compensation, radiation pressure and braking a relativistic sail. The four-mass example cancels the Newtonian gradient at one point while leaving the central acceleration unchanged.

[Reproduce these calculations](source/radiation/README.md) · [Gravity, radiation and propulsion ZIP](Radiation_and_Gravity_v0.28_Public.zip) · [122 Lean declarations](source/radiation/verification.txt)

## What do light and clocks each measure?

At one event, light travelling in any direction gives the same reading for two symmetric tensors that differ by a multiple of the metric. Nine specified directions recover the remaining components. Three pairs of clocks can supply the missing one if they probe the same tensor, in the same frame and at the same scale. The quadratic model can fit any nine readings at the chosen directions. It has to predict a **different direction** to face a test.

Sections 16.30–16.39 (pp. 101–110) follow the comparison from thermal contact to pressure, curvature, exterior geometry and optical resolution. Section 19.3.6 (p. 278) distinguishes the energy sent from the energy received. Section 21.3.9 (p. 326) explains what independent readings could challenge these results.

[Lean sources and verification guide](source/observations/README.md) · [Clocks and curvature ZIP](Clocks_and_Curvature_v0.26_Public.zip) · [Synthetic controls](source/observations/bridge/controls.py)

## When can two successful tests disagree?

For a pair of opposite light directions, one set of nine shared readings predicts two further values. In the synthetic example on **page 113**, deviations of +0.03 and −0.03 fit separately at tolerance 0.01. No common tensor fits all eleven readings at this tolerance. The smallest possible uniform error is 297/24400, about 0.01217. A shared calibration error has a different effect from two freely adjustable offsets.

Pages 111–116 apply a common error model to the sky, clock spacing, radiation and optical resolution. Page 279 tests two pulses under a bound on changing losses. Page 327 collects the proposed checks and their limitations.

[Reproduce these tests](source/finite/README.md) · [Finite precision ZIP](Finite_Precision_v0.27_Public.zip) · [Lean transcript](source/finite/verification.txt)

## A prediction to check

For the radiation profile studied in §16.27, the clock rate is proportional to the square root of the radius. Compare paths at radii *r* and 4*r* with paths at *r* and 9*r*. The differences in clock rate are in the ratio 1 to 2. With the same balanced clock, the predicted spacing between successive zeros of fringe visibility is therefore **twice as large for the first pair** as the dwell time varies. The test assumes the specified profile over the radii sampled. The joint experiment remains a proposal.

For a smaller download, the [field and clock tests](Joint_Field_and_Clock_Test_v0.24_Public.zip) and [source response and comparisons](Source_Response_and_Comparisons_v0.25_Public.zip) can each be replayed separately.

## Three estimates of one coupling

The [equation plate](supplements/equations/equations-v5.png) follows the field and the stationary clocks to a common comparison. A third route uses the change in the cost of loading a source at fixed radius. Under the source and exterior matching assumptions of §19.3.4, the source and clock expressions agree. Their agreement with the field estimate remains an experimental question.

$$
\frac{G_\Phi}{c^4}
\overset{?}{=}-R_s\frac{C_0(a_1,a_2)}{a_1 a_2}
\overset{?}{=}\frac{r_A(\zeta_2-\zeta_1)}{\Delta E_\infty}.
$$

[Vector PDF](supplements/equations/equations-v5.pdf) · [Assumptions and Lean proofs](supplements/equations/README.md) · [Link to the withheld clock reading](supplements/equations/PlateLink.lean)

### When must the three estimates agree?

The [supplement on gravitational coupling](supplements/gravity-necessity/README.md) constructs two cases with the same field solution, net transfer and first clock reading. Only one admits a common coupling. The second clock reading distinguishes them. The three operational requirements alone therefore leave the field and source responses free to differ.

For any finite number of sectors, an [exact criterion](supplements/gravity-necessity/ExchangeSpan.lean#L143) characterizes when an additional weighted balance forces equal couplings. The [field calculation](supplements/gravity-necessity/FieldTransfer.lean#L42) identifies an initial exchange between field and spin and derives the correction for expansion. Applying this criterion requires a second exchange involving the receiver and a physical reason for the weighted balance.

[Download the standalone ZIP](Gravity_Three_Routes_Necessity.zip) · [Two synthetic trials](supplements/gravity-necessity/controls.txt) · [Lean audit of 88 new theorems](supplements/gravity-necessity/verification.txt) · [31 related questions and comparisons](supplements/gravity-necessity/README.md#5-comparisons-and-open-questions)

### What reaches the source?

The [source and radiation study](supplements/source-exchange/README.md) derives a weighted balance from the propagation of geometric constraints. A second argument uses a common local radiation rule and an absorbing shell. If the shell receives positive net energy under those hypotheses, the [field and shell coefficients must agree](supplements/source-exchange/Joined.lean#L19). Their absolute scale remains free. In a synthetic control two different source responses produce the same clock readings when only half the emitted energy reaches one receiver. The proposed comparison needs a separate record of the energy received.

[Download the exchange ZIP](Source_Exchange_and_Weighted_Balance.zip) · [Pulse and loss controls](supplements/source-exchange/controls.txt) · [Lean audit of 135 new theorems](supplements/source-exchange/verification.txt)

## Find a result

Pages 1–5 map the argument. Sections 21.3–21.3.13 (starting on p. 317) collect twenty-six conditional results and their proposed tests.

| Question | Paper | Code and evidence |
| --- | --- | --- |
| How do light and clocks constrain pressure? | §§16.30–16.35 | [Tensor recovery](source/observations/bridge/SkyClock.lean) · [Surface derivative](source/observations/bridge/SurfaceClock.lean) |
| What selects a spherical exterior? | §16.36 | [Shell average](source/observations/gravity/uniqueness/PowerSelection.lean) · [Conserved charge](source/observations/gravity/exchange/Komar.lean) |
| Can resolution change the inferred curvature? | §§16.37–16.39 | [Optical windows](source/observations/gravity/resolution/Window.lean) · [Duration freedom](source/observations/clocks/SameRecords.lean) |
| Can two passing tests exclude a shared tensor? | §§16.40–16.42 | [Common fit](source/finite/SharedSky.lean) · [Shared zero](source/finite/SharedBias.lean) |
| What can we predict from imperfect clocks? | §§16.43–16.45 | [Intervals](source/finite/RadiationIntervals.lean) · [Optical controls](source/finite/OpticalChecks.lean) |
| Can calibration reverse a pulse test? | §19.3.7 | [Two pulses](source/finite/PulseLoss.lean) |
| What fixes the power of the clock rate? | §§16.10.3–16.10.10 | [Response theorem and counterexamples](source/response/README.md) |
| Could a field and spin experiment predict a clock reading? | §§17.36–17.36.3, 19.3.2–19.3.6, F.1–F.2 | [Field and clock comparison](source/joint/README.md) |
| What would force the three gravitational estimates to agree? | Supplement to §§2, 17.10.2, 17.36 and 19.3.4 | [Counterexample](supplements/gravity-necessity/ThreeRoutes.lean#L145) · [Conditional criterion](supplements/gravity-necessity/ExchangeSpan.lean#L143) |
| What changes if the source receives only part of the energy? | §19.3.6 | [Losses](supplements/source-exchange/Leakage.lean) · [Pulse calculation](supplements/source-exchange/Joined.lean#L114) |
| Can a mixed phase identify a gravitational mediator? | F.3 | [Pure state criterion](source/response/BranchTest.lean) |
| How do arithmetic comparisons constrain a scale? | B.1.1–B.1.3 | [Regulator](source/response/MathComparison.lean) · [Finite reflection test](source/response/ReflectionCheck.lean) |
| Can weighted balance fix the coefficient for 389a1? | Extension of Appendix B.1 | [Joint test](supplements/bsd-balance/Cross389.lean#L30) · [Working precision](supplements/bsd-balance/Full389.lean#L74) |
| How do curvature and relative clock rates constrain the interference signal? | §§16.27, 17.4–17.8 | [Curvature](source/extension/CurvatureFamily.md) · [Interference](source/interference/README.md) |
| What would a measurement of Newton’s constant require? | §§17.32.1, 17.35 | [Calibration](source/normalization/README.md) · [Precision](source/precision/README.md) |
| When does energy conservation determine how a transfer is shared? | §§6.6–6.8, 17.3 | [Rational systems and controls](source/exchange/README.md) |
| Which optical and thermal measurements distinguish competing models? | §18.13 | [Transmission](source/optical/README.md) · [Thermal scales](source/thermal/README.md) |
| When do trial counts and incident energy scale as ℓ⁻⁴ and ℓ⁻³? | §18.9 | [Resolution assumptions and limits](source/planck/README.md) |

## Independent check of the conductor-389 example

The [first mathematical supplement](supplements/bsd-independent/README.md) extends Appendix B.1. It accompanies the PDF and has its own [ZIP](BSD_389_Independent_Checks.zip). It asks which parts of the Birch–Swinnerton-Dyer formula one can recover from the same operational laws.

The [Lean certificate](supplements/bsd-independent/Manin389.lean) eliminates the central symbol using 370 Manin and Hecke relations. The standard modular interpretation gives the central zero without using the arithmetic rank or the period. A reflected Mellin integral and a separate height and period calculation for 389.a1 give

$$
\left|\frac{L''(E,1)}{2\Omega_E\operatorname{Reg}(E)}-1\right| < 3\times10^{-132}.
$$

The [computed intervals](supplements/bsd-independent/comparison.txt) enter Lean as explicit hypotheses. This test omits the order of the Tate–Shafarevich group. The exact equality, the group order and the general conjecture remain outside the result. See the [earlier study](support/389/OKHAM_Conductor_389_v0.3.pdf) and its [ten certificates](support/389/source/README.md) for the descent and the numerical methods.

### Exact comparison and the Tate–Shafarevich group

The [follow-up supplement](supplements/bsd-exactness/README.md) separates two remaining tasks. The exact coefficient requires control of an infinite sequence of Green approximations in the proposed test. The vanishing argument requires uniform bounds for Selmer groups. The [joint Lean theorem](supplements/bsd-exactness/JointCriterion.lean) gives conditional equivalences, leaving both universal conditions to be proved. The [torsion calculation](supplements/bsd-exactness/TorsionProbes.lean) also explains why a real reading with background-independent mixed differences cannot distinguish a torsion shift.

[Download the reproducible ZIP](BSD_389_Exactness_and_Sha.zip) · [Audit of 86 new theorems and 52 prerequisites](supplements/bsd-exactness/verification.txt)

### Does the same balance fix the arithmetic scale?

The [weighted balance study](supplements/bsd-balance/README.md) asks whether internal exchanges determine the ratio $D=L''(E,1)/(2\Omega_E\operatorname{Reg}(E))$. The normalized weights agree, yet all internal transfers are insensitive to their common factor. [Two different positive scalars](supplements/bsd-balance/Full389.lean#L74) satisfy the model and the numerical bounds even before display rounding. They are alternatives for the stated constraints. They do not assign two values to the actual curve.

The [denominator criterion](supplements/bsd-balance/Full389.lean#L54) gives a precise arithmetic target that would imply $D=1$. The required integrality has yet to be established independently. This argument proves neither the exact coefficient nor the triviality of the Tate–Shafarevich group.

[Download the balance ZIP](BSD_389_Weighted_Balance.zip) · [Numerical controls](supplements/bsd-balance/controls.txt) · [Lean audit of 63 new theorems](supplements/bsd-balance/verification.txt)

## Can a pendulum learn how to correct its next command?

Two readings a quarter turn apart determine the response to every sequence of holds and quarter turns. The invariant of a fixed step also transfers to the balanced analyzer in Section 17.5. Four equally spaced probabilities predict a fifth under a stable amplitude and a nondegenerate step. The same arm can feed a forecast back into its next rotation. The appendix separates the assumptions needed for computation, regulation and learning.

A single horizontal detector can support alignment even when two opposite orientations remain indistinguishable. With an independent oriented sensor, two probe commands identify a fixed offset and a possible reversal. The correction then transfers to a new target. For those probes, a worst-case angular error below 22.5 degrees per reading is necessary and sufficient for guaranteed sign identification. The experiments are synthetic. The controller receives the goal and the rule for revising a missed command.

[Six-page appendix](supplements/pendulum-projection/Pendulum_Projection.pdf) · [115 Lean checks and reproduction guide](supplements/pendulum-projection/README.md) · [Guía en español](supplements/pendulum-projection/README.es.md) · [Download the complete appendix](Pendulum_Projection.zip)

## Run a first check

The [source directory](source/) matches the main 0.30 source archive. Each supplement has its own manifest. The quick checks below need Git and Python 3.10 or later with its standard library. The numerical and formal tests run without OKHAM services.

```sh
git clone --branch main --single-branch https://github.com/Okham-org/Operational-Unification-of-Gravity-Electromagnetism-and-Quantum-Dynamics.git foundations
cd foundations
sha256sum --quiet -c SHA256SUMS
(cd readings/v0.30 && sha256sum --quiet -c SHA256SUMS)
(cd source/arm && sha256sum --quiet -c SHA256SUMS && python3 -B identify.py && python3 -B revision.py && python3 -B square.py && python3 -I -S -B cube.py)
(cd supplements/bsd-independent && sha256sum --quiet -c SHA256SUMS && python3 -E -B manin.py && python3 -E -B compare.py)
(cd supplements/bsd-exactness && sha256sum --quiet -c SHA256SUMS)
(cd supplements/equations && sha256sum --quiet -c SHA256SUMS)
(cd supplements/gravity-necessity && sha256sum --quiet -c SHA256SUMS && python3 -I -B check.py)
(cd supplements/source-exchange && sha256sum --quiet -c SHA256SUMS && python3 -I -B check.py)
(cd supplements/bsd-balance && sha256sum --quiet -c SHA256SUMS && python3 -I -B checks.py)
(cd supplements/pendulum-projection && sha256sum --quiet -c SHA256SUMS && python3 -I -B calibration.py)
cd source
sha256sum --quiet -c SHA256SUMS
python3 -B receivers/check.py
python3 -B interference/checks.py
```

The last line should read `PASS 8 independent synthetic comparisons`. See the [expected output](source/interference/checks.txt). These comparisons test the calculations on prepared inputs. They do not measure a gravitational signal.

## Reproduce the numerical results

Stay in `source/`. If you downloaded the main 0.30 ZIP instead, extract it into an empty directory and start there. Use Python 3.12 and the pinned dependencies. Installation requires access to the packages. The checks then run offline.

```sh
python3.12 -m venv ../foundations-env
. ../foundations-env/bin/activate
python3 -m pip install -r requirements.txt
python3 -B reproduce.py
```

Expect **62 successful commands**. The four arm controls cover exact transfer, rule revision, square coordinates and a numerical series comparison. See the [run report](source/controls-0.30.txt). The rational solver checks 711 systems across eight studies. Of these, 304 have a fixed value for the quantity tested, 398 leave it free and 9 have inconsistent constraints. The driver also checks numerical examples and selected proof records. It reports any use of its floating-point tolerance.

For a fresh build of the [Lean proofs](source/README.md#check-the-formal-results) or the [paper](source/README.md#build-the-paper), follow the separate instructions. The particle study supplies aggregate results only. Its original trajectories and simulator are outside this supplement.

The [finite precision study](source/finite/README.md) adds 77 checked declarations in ten modules. The [three builds](source/observations/README.md#formal-checks) for §§16.30–16.39 check 447 Lean declarations including intermediate lemmas. They use separate module environments. The finite precision controls use synthetic data. The [torque calculation](source/radiation/torque.py) uses published measurements. The physical identifications and the joint experiment require independent tests.

## Cite and review

The [0.29 snapshot](https://github.com/Okham-org/Operational-Unification-of-Gravity-Electromagnetism-and-Quantum-Dynamics/tree/a3f70b14e8b319b7012460fb1ec754f8162f6d48) preserves the preceding article and its six-page arm appendix. The [0.28 snapshot](https://github.com/Okham-org/Operational-Unification-of-Gravity-Electromagnetism-and-Quantum-Dynamics/tree/ed01883e42cf3d058f954f82da30ba03c0ac040c) preserves the radiation and propulsion edition. The [0.27 snapshot](https://github.com/Okham-org/Operational-Unification-of-Gravity-Electromagnetism-and-Quantum-Dynamics/tree/ea2cfa6724ddd7cadaee1749195d9f33694c8524) preserves the finite precision edition. The [0.26 snapshot](https://github.com/Okham-org/Operational-Unification-of-Gravity-Electromagnetism-and-Quantum-Dynamics/tree/01871474e44c5e8b7520084b285727a36ccaba12) includes the original clock and curvature archive. The [0.25 snapshot](https://github.com/Okham-org/Operational-Unification-of-Gravity-Electromagnetism-and-Quantum-Dynamics/tree/5a8e8e3486d8bb0aa4f0bbb5fe9b75c15b1515fc) retains the earlier sources and supplements. Cite draft 0.30 with this commit and [CITATION.cff](CITATION.cff). The [Zenodo deposit of 0.23](https://doi.org/10.5281/zenodo.25843931) corresponds to the [earlier snapshot](https://github.com/Okham-org/Operational-Unification-of-Gravity-Electromagnetism-and-Quantum-Dynamics/tree/701cac3067d43693da63e156c287d686852d0671). The companion [conductor-389 paper](https://doi.org/10.5281/zenodo.25727719) has its own DOI. To report a discrepancy, please include the section, input, command, software versions and observed output in a [GitHub issue](https://github.com/Okham-org/Operational-Unification-of-Gravity-Electromagnetism-and-Quantum-Dynamics/issues).

OKHAM contributed symbolic calculations and model comparisons. OpenAI Codex assisted with analysis, literature review, formalization, numerical checks and preparation. The author retains responsibility for the content.

© 2026–2027 Alejandro Teixeira Muñoz. The article is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original code uses the [MIT License](LICENSE). The [provenance notes](source/README.md#provenance) identify eleven supporting modules covered by their [original license](source/LICENSE-v0.5).
