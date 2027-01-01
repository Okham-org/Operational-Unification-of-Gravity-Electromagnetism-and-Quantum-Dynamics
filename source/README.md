# On the Relational Foundations of Physical Reality

**Operational Unification of Gravity, Electromagnetism and Quantum Dynamics**  
Alejandro Teixeira Muñoz · [ORCID 0009-0004-0151-035X](https://orcid.org/0009-0004-0151-035X) · Draft research supplement 0.30 · 1 January 2027

This supplement contains the manuscript, mathematical proofs, experimental comparisons and independent reference calculations. OKHAM contributed to the original research. The public checks use only the equations, physical inputs and mathematical statements. They do not require access to any private system.

## Reproduce the results

Use Linux with Bash, Python 3.12, NumPy 2.2.6 and SymPy 1.13.1. The tested package versions are listed in [requirements.txt](requirements.txt). If you need a fresh environment, run the following from the extracted directory. Installation requires access to the packages.

```sh
python3.12 -m venv ../foundations-env
. ../foundations-env/bin/activate
python3 -m pip install -r requirements.txt
```

With dependencies installed, the following checks run offline.

```sh
sha256sum --quiet -c SHA256SUMS
python3 -B reproduce.py
```

Expect `PASS 62 commands`. This counts top-level invocations. Four run the [arm and exchange controls](arm/README.md). See the [run report](controls-0.30.txt). Three check [radiation, torque and propulsion](radiation/README.md). Four cover [finite resolution and shared errors](finite/README.md). Three cover [clock and curvature comparisons](observations/README.md). One checks the clock table exactly, one runs six gravity controls and one compares the clock, light and surface calculations using rational inputs. The driver runs the numerical and finite checks in a temporary working copy. It compares selected outputs with the supplied reference data. Some floating-point results vary in their final digits. The driver reports any use of its relative tolerance of 10⁻¹², with no absolute allowance. Exact rational outcomes are checked separately. To verify the standalone integer statements with Lean and a compiled Mathlib, use `lean identities/Arithmetic.lean`. The [formal verification instructions](#check-the-formal-results) describe the separate builds for the physical models. The driver checks their inventories and selected historical records. A successful numerical run does not establish a formal proof.

**What can be reproduced.** The exchange studies use exact rational elimination. The finite studies compare observations and continuations. The [integer calculations](identities/README.md) include direct Lean proofs of 257 statements and a counterexample to one proposed equality. Empirical checks use published data or the summaries specified for each study. Timing tests are optional. The distribution includes neither the original research software nor the raw trajectories of the separate particle simulation. Its aggregate data support consistency checks only. Physical interpretation and generalization require evidence beyond these tests.

## Where to start

**The arm as a calculator.** Sections 20.6–20.20 and 21.3.13 link the interference measurement to arithmetic, finite resolution, rule revision and a test with a new preparation. The [English guide](arm/README.md) and [Spanish guide](arm/README.es.md) explain the assumptions. The [158-declaration transcript](arm/verification.txt) includes the four controls. For a fresh build, run `cd arm` followed by `bash verify.sh` with the specified Lean environment.

**Receiver calibration.** Section 19.3.9.1 studies two positive gains with unknown stable zeros. The [receiver guide](receivers/Chapter.md) gives the analytic threshold, the equality case and reproduction instructions. The ten statements in [Robust.lean](receivers/Robust.lean) and the [rational check](receivers/check.py) are independent additions to the original inventories. Run them separately from the 62 commands above.

**Finite precision.** Sections 16.40–16.45 ask whether light and clock measurements admit a common correction. Section 19.3.7 compares a pair of pulses at fixed and changing efficiency. The [formal guide](finite/README.md) identifies 77 checked declarations in ten additional modules. Section 21.3.10 summarizes the three proposed tests.

**From clocks and light to curvature.** Sections 16.30–16.31 state the equilibrium and calibration assumptions. Sections 16.32–16.35 combine opposite clock pairs with nine light directions, identify a remaining tidal freedom and check a spherical surface law inside matter. Sections 16.36–16.39 examine the exterior, optical resolution and the need for an independent scale. The [observation guide](observations/README.md) connects each calculation to its inputs and formal checks.

**A common gravitational coupling.** The equation on the cover compares two dimensionless strengths. Sections 17.36–17.36.3 derive the forecast, Sections 19.3.2–19.3.3 examine sensitivity and bias, and Section 21.3.7 lists the evidence still needed. The [joint study guide](joint/README.md) explains how to reproduce the five numerical controls and the independent Lean audit of 147 declarations. The compact response package contains the earlier interaction and comparison studies. Use the full source package for the original joint experiment. Its two-state scan uses synthetic data.

**From the interaction to the clock.** Sections 16.10.3–16.10.10 ask when two sources retain their interaction after a third is added. Sections 19.3.4–5 connect a third estimate to the field and clock forecast. Section 21.3.8 compares two predictions for a reserved reading.

**Comparison supplements.** Appendices B.1.1–3 examine which arithmetic conclusions survive relative calibration or reflection. Appendices F.1–3 contrast two clock channels and a coherent phase with existing physical tests. The [response guide](response/README.md) includes the reproduction commands. Reference calculations use synthetic inputs or identified published data. The arithmetic comparisons are limited to the explicit algebra and conditional bounds.

**Independent review.** Section 21.3 groups conditional results, their physical inputs and ways to challenge them. Section 21.3.3 defines the port directions, the role of 243/64 and the rejection criterion for a new experiment.

Pages 1–5 give the abstract and a linked map of the predictions. Section 1.1 uses the spherical radiation profile on an interval to predict a setting of a charged-clock experiment. This is a composition of conditional models. Sections 1.2–1.3 distinguish the joint reading from the feedback problem.

**From the axioms to a prediction without a duration.** Sections 6.6–6.8 classify response laws compatible with grouping and distinguish the allocation of a budget from its size. Sections 17.3.1–17.3.3 recover relative weights and test directed transfers. The [exchange guide](exchange/README.md) locates the 123 named results, the common Lean import and the reproducible numerical controls. Sections 18.1.1–18.1.2 and 18.3.1–18.3.2 ask how much can be inferred from mechanical work and thermal readings. The test in Section 18.13 fails for a directional device. Section 20.2.1 explains how orientation and coherence can be lost when projecting onto energy.

**How an exchange changes a weight.** Sections 6.9, 17.3.4 and 18.13.1–18.13.5 connect a conditional response law with a ring experiment. The [optical guide](optical/README.md) provides the data protocol, a check of the 29 additional rational matrices and the joint Lean audit of 47 new declarations with the prior 123. A retrospective match on one pair coexists with a failure of a common two-ring model under stated measurement assumptions.

**Six paths without output calibration.** Sections 17.3.5 and 18.13.6–18.13.10 separate an inverse reconstruction from forward bounds. The [forward guide](forward/README.md) lists the independent inputs, formulas and limits. It includes a solver for specified inputs, 57 rational systems and the joint Lean audit of 43 new results with the preceding 170. The comparison in Sections 18.13–18.13.5 uses data excluded from this calculation.

**Composition and optimal bounds.** Sections 18.13.11–18.13.19 close the fields in each ring, derive effective thermal coefficients and distinguish a free temperature scale from an observable constraint. The [composition guide](composition/README.md) provides the new proofs, limitations and the verification command for the combined 300 declarations. The pointwise test conditions on the direct fraction. The last test uses all five other routes to constrain one withheld reverse fraction.

**Two thermal scales and a population prediction.** Sections 18.13.20–18.13.26 and 21.3.4 distinguish what optical composition can recover from what needs a new thermal channel. The [thermal guide](thermal/README.md) contains instructions for reproducing the 167 rational systems, the synthetic controls and the combined Lean audit of 369 named results. The contact, radiation and isolated optical balances describe different calibration experiments. The joint prediction assumes that the same optical sensitivities transfer between preparations.

**Thermal reciprocity and observability.** Sections 18.13.27–33 and 21.3.5 distinguish a conserved transfer, reversal and symmetry of the differential response. The [reciprocity guide](reciprocity/README.md) explains the 90 rational systems, the two fits and the reserved comparison. The joint audit covers 462 named results. The switch experiment assumes independent control of each deposit and fixed readout laws.

**Resolution and the Planck scale.** Sections 18.9.2–7 and 21.3.6 distinguish a reference length, single-probe discrimination and the cumulative exposure of repeated trials. The [resolution guide](planck/README.md) explains the 89 rational systems and the joint Lean audit of 539 named results. The optical and gravitational inputs are explicit. The examples are synthetic.

**Precision and conclusions.** Sections 18.9.1–18.15 follow a calibration between instruments and compare errors on the same recorded targets. The [precision guide](precision/README.md) gives the recoil inputs and error propagation for the two proposals in Section 19.3.1. Sections 21–21.2 summarize what follows, which physical inputs remain necessary and what to reserve for a new experiment.

**Two routes to Newton's constant.** Sections 17.31.1 and 17.32.1 separate a replicated source from the measured work and the signed curvature slope. Sections 17.33–17.35.1 derive the conditional integer weight, address capacity and phase sampling, and combine a counted interval with an absolute magnetic energy. Sections 19.2.1–19.2.2 give the signed inverse and the synthetic counterchecks. See the [normalization guide](normalization/README.md) for 137 Lean declarations, independent integer checks and the numerical tests. The 47 prerequisite sources in normalization/prior are identical to the earlier files listed in [prior.tsv](normalization/prior.tsv). They are kept as a self-contained verification fixture and contribute no new claims.

**What else could the slope measure?** Sections 19.4–19.4.3 compare a constant cosmological term, a Jordan-frame scalar and metric f(R). The [gravity guide](gravity/README.md) identifies 23 mathematical statements. The experiment with opposite signs of expansion tests the quadratic correction. The local interval result uses distinct squared expansion rates at a common regular crossing of zero curvature with the same nonzero curvature velocity, the same stresses for each history under both theories and an evolution equation. It constrains the functional form on a curvature interval and leaves an overall normalization free.

**Common records, clocks and scale.** Section 1.4 tracks assumptions and consequences. The [compatibility guide](compatibility/README.md) connects Sections 6.4–6.5, 8.1–8.2, 16.22.1, 17.6.9 and 17.18.1 with the internal clock and the inverse problem in Sections 17.24–17.34. Read Sections 18.8–18.9 for existing data, 19.2–19.3 for independent tests and 20.4–20.5 for the conditional charge bounds. The proof guides in the PDF point to the declarations, including the assumptions that enter the source normalization.

**Independent checks of the matter scale.** [JointScale.lean](compatibility/JointScale.lean) connects the field, count, charge and curvature formulas. Run `python3 -B compatibility/jointcheck.py` for the synthetic controls. The energy of a resolved mode, a work measurement and a certified unit step in occupation are alternative inputs. The three axioms alone supply none of these measurements. The torsion example uses a separate apparatus and law.

**Shared clocks and joint predictions.** The [extension guide](extension/README.md) connects the common clock criterion in Sections 16.19.1–16.19.3 to unique and ambiguous fits. Sections 16.27.6–16.27.7 examine pressure and curvature. Sections 17.6.4–17.6.8 cover lattice translations, response, calibrated scans and a sharp three-cycle test. Sections 17.22.8–17.22.15 examine order, precession, the detector protocol and a joint test of expansion. The inconsistent triple is a synthetic control.

**Composition and order.** The [geometry supplement](geometry/README.md) connects two calibrated clock scans to a torus, its response metric and a unitary rank-one calculation on marked cycles (Sections 17.6.1–17.6.3). Sections 17.22.4–17.22.7 derive a sixth-order probability from two consecutive operations and compare it with a signed state measurement. Section 17.22.5 explains the factor 20 and the ratio 1/64 for halved intervals with a positive leading coefficient.

**Curvature and clocks.** The [measurements supplement](measures/README.md) connects the inverse pressure test with a prediction for two dwell-time scans. Sections 16.27.1–16.27.5 discuss curvature, clock readings, radial convergence and the boundary of a different fluid. Section 17.22.3 treats the local shape of the Bloch trajectory. The [index](measures/roots.tsv) covers 40 Lean declarations in five modules.

The reduced fluid equations are inputs to the curvature theorem. The metric contraction is a separate symbolic calculation. The clock proof starts with the integrated rate law and an ideal visibility function. A static radial limit does not establish temporal stability. The numerical simulations and the comparisons with data serve different purposes.

**Other formal results.** Sections 16.23.1–2 and 16.28 use [static clocks and spatial returns](reconstruction/relational-gravity/README.md). Sections 17.9.3, 17.10.2–3 and 17.22.1–2 use [compatibility and the internal field reference](reconstruction/relational-compatibility/README.md). Section 19.1 tests the finite-window estimator on the same dynamical model. The geometric comparison uses a second difference of the scale. Both signals come from simulated histories.

**Technical appendices.** Appendix A develops finite realizations, hidden state and measurement channels. Appendix B tests identification in arithmetic examples. Appendix C records finite diagnostics and the role of OKHAM. Appendix D collects timings. Appendix E distinguishes formal statements from their physical interpretation.

For the energy unification question read Sections 6.1–6.8, 16.11–16.12.1 and 17.1–17.3.3 together. The reference increment is a measured contrast. The identification with the normalized profile in an action is an extra physical assumption. The energy of the account at a single site is its baseline. The three roles must remain distinct. Sections 20.1–20.3 give tests of calibration, sign, phase and orientation. Section 18.6.1 is an exploratory reanalysis of the same sixteen published counts as Section 18.6.

**Gravity, electromagnetism and quantum interference.** Section 1.2 introduces the joint observable. Sections 17.4–17.8 give the calibrated delay, the conditional theorem, the pulse, the mixed test and the coherence bound. Section 20.1 distinguishes this result from a common force law. Start with [the interferometer supplement](interference/README.md) for the 22 additional proof statements and the finite diagnostic records.

**Backreaction and parameter identification.** Section 1.3 introduces the two controlled comparisons. Sections 2.5–2.6 distinguish a common language from a unique law. Sections 17.9–17.14 connect the action to the spatial field construction. Sections 17.15–17.21 derive the source, propagate the constraint and compare two pairs of local solutions. The final section of that sequence explains when a circular wave selects the coefficients 2 and 7 and what remains true for other coefficients.

The [dynamics guide](dynamics/README.md) lists the four dynamics batches, their dependencies and their replay procedure. The two-level action and the symmetry of the metric are physical inputs. The trace identity is a consequence of those inputs, not an additional postulate. The case with equal initial energy gives opposite spacetime Ricci scalars. The comparison of two expansion rates uses a comoving current at equal conformal times. The text also checks the conversion to proper time. Neither construction is an experimental measurement.

**Static gravity.** Sections 16.19–16.22 turn clock comparisons into a tidal test. Section 16.23 states how stress enters. Section 16.24 reconstructs the relative rate on a regular spherical interval from the density, pressure and mass at the inner boundary. The vacuum counterexample shows why the latter matters. Sections 16.25–16.27 address equilibrium radiation and separately check the supplied angular equation. Sections 16.28–16.29 compare finite response laws.

**Reconstruction.** The [seven-batch guide](reconstruction/README.md) maps the arguments to Lean declarations. The proof of insufficiency concerns the energy shares and reference record. The thermal calculation adds matched modes. The spherical calculation takes the reduced Einstein equations as inputs. The singular solution does not describe an entire finite body. Sections 17.9.1–17.10.1 treat the inverse action and local variations. Sections 17.22–17.23 examine independent calibration and access to a joint quantum state.

Section 16.12.2 gives the four-clock example. Sections 16.13–16.16 distinguish the response of the full operator from three specified observations. The latter obey a counting law for every nonnegative load precisely under full permutation symmetry of the interaction. The rate-only test uses one equal-load equilibrium and one positive single-site pulse at each site. Known amplitudes and absolute clock rates also give the inverse operator. Section 16.17 shows how exact rank changes even with continuous measurements. Section 16.18 exhibits an ambiguity between a passive interval and a discrete edge. These are conditional statements about a finite equilibrium model and the allowed interventions. They imply no decision between a continuous and a discrete physical space.

The primary result for the physical postulates is `FoundationStudy.three_operational_forms` in `lean/Foundations.lean`. The inputs are a mechanical construction with a nonnegative potential, an ideal detector channel and a signed interval on complete readings satisfying composition. The output is the operational record `DimensionModels.Laws`. This construction proves conditional realizability. It cannot establish the three universal physical assertions by itself. A spring supplies a concrete tick with a change of energy shares.

The companion results separate the conclusions from extra hypotheses. In particular `FoundationStudy.energy_from_force` starts with a continuous force of position on a line and constructs the first integral without assuming a potential. `FoundationStudy.no_global_elapsed` and `FoundationStudy.hidden_rate_unreadable` distinguish measurable elapsed progress from a choice of temporal direction and an unobservable coordinate. The simple mechanical dynamics do not model an observer's microscopic measurement mechanism.

The gravity analysis begins with a lift of the same body in two internal states. Sections 16.2–16.4 characterize how a mechanical calibration can fix a differential weight. Sections 16.5–16.6 separate radar and proper distance. Sections 16.7–16.10 develop a source model and distinguish active load, passive work and clock rate. Sections 16.11–16.12 relate these to a local release experiment under a specified action. The proposed reciprocal test appears in Section 20.1. The three operational axioms alone determine neither a gravitational field nor its universal coupling to matter.

## Check the archive

From a clean extraction on Linux, before generating other files, run

```sh
sha256sum --quiet -c SHA256SUMS
bash exchange/verify.sh --audit
python3 -B precision/precision.py | cmp - precision/results.txt
python3 -B compatibility/verify.py --index | cmp compatibility/roots.tsv -
python3 -B compatibility/jointcheck.py
python3 -B normalization/verify.py --index | cmp normalization/roots.tsv -
python3 -B normalization/crosscheck.py
python3 -B normalization/phasecheck.py
python3 -B dynamics/verify.py --records-only
python3 -B reconstruction/verify.py --records-only
python3 -B reconstruction/relational-gravity/verify.py --records-only
python3 -B reconstruction/relational-compatibility/verify.py --records-only
python3 -B measures/verify.py --records-only
python3 -B examples/hidden_cycle.py
python3 -B observations/clocks/controls.py | cmp observations/clocks/controls.tsv -
python3 -B observations/gravity/verify.py --controls
python3 -B observations/bridge/controls.py
```

The manifest covers all supplied source files except itself. The [exchange guide](exchange/README.md) explains the independent rational solver. See the [combined formal audit](planck/README.md) for the corresponding Lean build.

## Reproduce the additional examples

Run `python3 -B examples/comparisons.py` and `python3 -B interference/checks.py`. The former includes the exhaustive comparison in Appendix C.1. The latter covers eight finite controls for a two-path instrument. The [simulation summary](checks/p14.txt) is an aggregate record. The original simulation cannot be rerun from this supplement.

## Reproduce the empirical comparisons

The original empirical runs used Python 3.14.4 and NumPy 2.3.5. The numerical driver also passed with Python 3.12.16 and the versions in [requirements.txt](requirements.txt). The required numerical inputs and source locations are in the scripts. No network access is required to evaluate them. Run the following in the extraction directory.

~~~sh
python3 -B examples/observable_tests.py
python3 -B examples/thermo.py
python3 -B examples/em.py
python3 -B examples/rel.py
python3 -B examples/clocks.py
python3 -B examples/experiment.py
python3 -B examples/network.py
python3 -B examples/geometry.py
python3 -B benchmark/dimension.py --resolution
python3 -B examples/quant.py
python3 -B examples/cos.py
python3 -B examples/figures.py
~~~

Compare each example with the file of the same stem in `checks`. The resolution check is in `checks/resolution.txt`. The figures script recomputes both empirical plots and checks their coordinates in the TeX source. Last digits in numerical output can depend on the platform and the linear algebra library. A successful numerical agreement check at fixed parameters establishes that two expressions agree on the inputs. The measured errors describe the separate comparisons with observations.

| Section | Script | Scope |
| --- | --- | --- |
| 16.7–16.10 | `network.py` | A rational triangle, work with the empty-network run subtracted and the exact discrepancy of 3/32. A separate decimal computation checks marginal work and the source-clock interchange test at fixed nonzero loads. These are mathematical checks without empirical data. |
| 16.17 | `geometry.py` | A numerical Newton solve of the nonlinear equilibrium with 86 decimal digits, two directional finite differences and a change of operator. Volumes depend on channel calibration. The rank threshold in this independent check is 1e-49. |
| 16.17, D.2 | `benchmark/dimension.py --resolution` | Double precision and a fixed 1e-10 singular value threshold. At gaps 0.01 and 0.001 the numerical test returns two, although the exact theorem gives three. |
| 18.1.1–2 and 18.3.1–2 | [Exchange guide](exchange/README.md) | Galileo, Joule and water mixing. A rotation speed is redundant at fixed radius under pure rolling. |
| 18.1 | `observable_tests.py` | Eleven Tracker rows. Equal test inputs for both regressions. Earlier and later splits overlap. |
| 18.2 | `observable_tests.py` | The cooler series calibrates a linear interpolant. The hotter series tests yield at measured conversion. |
| 18.3 | `thermo.py` | A teaching experiment with 41 rounds. Each target has ten later observations for the main split. |
| 18.4 | `em.py` | Five aluminium rows calibrate the slope. Two platinum rows test extrapolation in Thomson's units. |
| 18.5 | `rel.py` | Two redshift summaries. High decimal precision checks cancellation, without implying experimental precision. |
| 18.5.1 | `clocks.py` | Proper and radar distances at two decimal precisions. The spherical comparison fixes basal acceleration. The tower calculation uses separately reported gravimetry. Residuals are observation minus model, scaled by the quoted clock uncertainty. |
| 18.5.2 | `experiment.py` | The state-resolved rubidium Eötvös ratio and annual modulation of the rubidium-to-caesium clock ratio. The conversion to a coefficient sensitivity is conditional on the specified two-mass model. |
| 18.6 | `quant.py` | Sixteen coincidence counts. Independent Poisson noise is used for the reported uncertainty. |
| 18.7 | `cos.py` | Six radial distance summaries and a separate CMB calibration. Marginal residuals omit parameter uncertainty and covariance. |
| 18.8–9 | [Compatibility](compatibility/README.md) | Optical ratios and a torsion balance with an independent period and mass calibration. |
| 18.9.1, 18.12, 19.3.1 | [Precision](precision/README.md) | Reconstructed scales, recoil, transfer to two reserved nuclear lines and hypothetical log errors. |
| 18.10–15 | [Exchange guide](exchange/README.md) | Photon and nuclear inputs, optical cycle, matched controls and uncertainty assumptions. The 36 calculations reuse 19 targets including the Tokyo reading in 18.5.1. |

For the synthetic test in Section 19.1 use `python3 -B reconstruction/relational-compatibility/experiment.py` from the archive root. The companion verifier checks the result against `synthetic.json` in the same folder.

To repeat the timing comparison in Appendix D.1, run `python3 -B benchmark/check.py`. The two recorded runs and protocol are in `benchmark/refs.txt`. This optional process requests one logical CPU when available. Timings depend on the host. The benchmark uses the same fixed fit for all three routes. Standard algebraic elimination is the direct route. Repeated inputs are used only for timing.

### Dimension benchmark

Run `python3 -B benchmark/dimension.py`. The two recorded runs in `benchmark/dimension.txt` concern one dimension query after the operator class is known. Each run uses NumPy arrays for the Newton solve and Python tuples for both counts. Data preparation, operator certification, dense cross-checks and input/output are excluded. The profile calculation uses a diagonal plus rank-one system, two response directions and the singular values of a three-column difference matrix. A separate dense linear solve checks the responses. Each input has three or four distinct integer loads. In the latter case the fourth arrives last. Jobs rotate through three warm-up blocks and eighteen measured blocks each, with 24 profile calculations or 256 counts in each block. Garbage collection is disabled during timing. Reported ranges span two medians, with no confidence-level interpretation. The certificate is a theorem for exact data and does not specify a tolerance or a performance ratio.

## Build the paper

With Tectonic, Liberation Serif, Liberation Sans and DejaVu Sans Mono installed, run

```sh
SOURCE_DATE_EPOCH=1798761600 tectonic On_the_Relational_Foundations_of_Physical_Reality.tex
```

Section 17.33.4 uses the supplied vector figure [sampling.pdf](normalization/sampling.pdf). Its regeneration is optional. The supplied PDF was built with Tectonic 0.17.0, using its cached TeX resources and the system fonts. A first run may download TeX resources. Use `--only-cached` for an offline build with an already populated cache. Font and bundle versions can affect line breaks. The distributed filename appends `_v0.30_Draft` to the generated PDF name.

The [reading guide sources](readings/README.md) describe how to extract the twelve thematic PDFs and the cover from the complete manuscript.

## Check the formal results

Run `bash radiation/verify.sh` to check the [122 declarations on absolute calibration and propulsion](radiation/README.md#check-the-proofs). The torsion data and forecasts are distinguished in the accompanying reproduction guide.

Run `bash finite/verify.sh` for the [additional formal checks](finite/README.md#formal-verification) with the absolute Lean library paths described there.

For Sections 16.30–16.39, follow the [three isolated verification procedures](observations/README.md#formal-checks). The audit covers 155 clock declarations, 280 gravity declarations and 12 linking the two groups. These 447 checks include intermediate lemmas. The transcripts list the declared logical dependencies. The interpretation of the measurements and the physical laws used as hypotheses require separate justification.

For the interaction, necessity and comparison studies, use the [response verification guide](response/README.md). Run `python3 -B response/verify.py` with Lean and Mathlib as specified. The verifier compiles 27 study modules together with 81 prerequisites. The 295 public results include auxiliary steps. They form one audited group, without a claim about the number of independent physical laws.

For the proposed common-coupling test, run `python3 -B joint/verify.py --lean-only` in the [specified Lean environment](joint/README.md). The [joint forecast](joint/Periods.lean) and [controlled delay protocol](joint/ShortScan.lean) use the measured ratios without a numerical Newton constant. The test assumes a calibrated field preparation, idealized stationary sources and a measured energy transfer.

For the [compatibility studies](compatibility/README.md), use Lean 4.38.0-rc2 with matching compiled libraries as described below. Run `python3 -B compatibility/verify.py` from the extracted source tree. It rebuilds 40 prerequisites and 29 study modules, checks joint imports, audits the [366 indexed declarations](compatibility/roots.tsv), and runs seven numerical scripts. See [the integrated log](compatibility/verified.txt). The numerical inputs and the physical interpretation lie outside the theorem audit.

For the extension studies, run `python3 -B extension/verify.py` with the prebuilt Lean dependencies and SymPy 1.13.1. The [extension index](extension/roots.tsv) covers 157 public theorems including intermediate results. Four earlier dependencies are rebuilt for this check. See [the recorded log](extension/verified.txt). The other batches have distinct verification instructions below.

Run `python3 -B geometry/verify.py` with the same prebuilt dependencies for the 147 indexed declarations in twelve geometry and order modules and its numerical checks. The recorded audit covers this batch and its operational dependency. Earlier batches retain their archived verification records.

The fourteen inherited inventories contain 3,335 named declarations across 303 Lean source files. Counts include auxiliary lemmas and exclude imported dependencies. The unchanged base has 1,448 entries and the [interferometer](interference/README.md) has 22. Their archived logs are retained. The [four dynamics batches](dynamics/README.md) add 90, 148, 254 and 227 entries. [Reconstruction](reconstruction/README.md) adds 138, 134, 181, 153, 229, 107 and 164 entries, or 1,106 in total. The first five use the common verifier. Run the last two verifiers separately without `--records-only` for Lean compilation and replay. Build each batch with its verifier because some module names recur. Do not copy all files into a single Lean search directory. To compile and replay the 40 additional proofs and run the numerical and symbolic calculations use `python3 -B measures/verify.py --symbolic` with the Lean toolchain below and SymPy 1.13.1. See the [supplement guide](measures/README.md) for options that do not require SymPy. The following instructions cover the unchanged 0.8.0 Lean base package.

The reference build used Linux, Python 3, Lean 4.38.0-rc2 and prebuilt Mathlib at commit `3b556f815b813d7d43e156c4ffc2c07abb413ce0`. The toolchain and Mathlib revision are pinned in `lean/lean-toolchain` and `lean/lakefile.toml`. The dependency revisions of the reference environment are in `lean/dependencies.json`.

With the matching prebuilt libraries and their dependencies on an absolute `LEAN_PATH`, and `lean`, `leanexport` and `leanchecker` from the indicated toolchain on `PATH`, run from the extraction directory

```sh
python3 -B lean/verify.py --jobs 4 --replay
```

For a new environment with Elan, Git, network access and the corresponding published toolchain and packages available, the Lake setup is

```sh
cd lean
lake update
lake exe cache get
lake env python3 -B verify.py --jobs 4 --replay
```

The prebuilt route was used for verification. A fresh network installation was not tested. If the Mathlib cache is unavailable, the matching dependencies must first be built. The verifier runs Lean in a temporary build directory. Use `--jobs 1` on a memory-constrained machine. Allow space for compiled modules and a temporary export of about 541 MB. The replay needs a stack hard limit of at least 400000 KiB or an unlimited one.

The script checks the source locations of 1,448 named declarations in `lean/roots.tsv`, compiles 141 local modules, and queries the logical dependencies of every listed declaration. With `--replay` it also exports the proof bodies with their dependencies, checks the presence of all 1,448 roots and passes the export to the default Lean kernel via `leanchecker --from-export`. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The final success line is `PASS Lean default kernel replay`. Omitting `--replay` skips the export and kernel replay.

The recorded run is in `checks/verification.txt`. Compilation order can vary with parallelism. The export is regenerated on demand and is removed with the temporary directory. The inventory includes auxiliary lemmas and counterexamples. Its size does not measure novelty.

## Earlier formal results in the base package

The base index retains all 1,328 entries from 0.7. Of the 120 additions, 20 are the general contract criteria and 70 come from the earlier local diagnosis, recoding, calibration, impact and dissipative studies. The remaining 30 were formalized for the base package. Their modules are Unification (8), Dissipation (10) and ProbeTests (12). The count includes intermediate steps and counterexamples. The pre-existing energy comparison file is included as Recoding to avoid a name collision with Energy. Four support modules provide the earlier account, composition and language results.

| Section | Selected declarations | Scope |
| --- | --- | --- |
| 6.2–6.3 | `BoundaryAudit.joint_iff`, `BoundaryAudit.Diagnosis.repair_minimal`, `BoundaryAudit.Diagnosis.bounded_split`, `RelationalUnification.same_repair`, `RelationalUnification.joint_site` | Deterministic actions, exact records, chosen relations. |
| 16.12.1 | `EnergyComparison.independent_iff`, `RelationalUnification.local_iff_release`, `RelationalUnification.classified_release`, `RelationalUnification.flat_probe`, `InventoryComparison.deficit` | Full positive range for the global converse. The inventory result assumes freely selectable scalable standards. |
| 17.1–17.3 | `Thermal.conservation`, `Thermal.Pair.no_reader`, `TwoStore.same_loss_iff`, `TwoStore.repeated_loss`, `TwoStore.half_step_identifies`, `TwoStore.order_identifies` | The midpoint rule is specified. Temperature feedback and physical volume conservation remain open. |
| 20.1–20.3 | `ProbeTests.one_gain`, `ProbeTests.reversal_iff`, `EnergyComparison.Oscillator.equivalent_iff`, `ProbeTests.boost_needs_momentum`, `ProbeTests.angular_step`, `ProbeTests.volume_iff`, `ProbeTests.short_traces`, `ProbeTests.common_frame` | Algebraic tests and witnesses. No microscopic source dynamics or unified field equation is assumed established. |

## Guide to the formal statements

Each name below can be looked up in `lean/roots.tsv` for the file and line of its statement. The names identify selected formal results in each section.

| Sections | Content | Selected declarations |
| --- | --- | --- |
| 2–6, A.1–3 | Operational assumptions, changes of parameter, readout and minimal prediction | `Ritmo.comun`, `Principios.rangeReadout_iff`, `Principios.representedAnswers_iff`, `Principios.factorizacion_minima` |
| 7–8 | Internal time, indistinguishable histories, successive gains, dimensional analysis and separation | `RelojInterno.diferencia`, `Principios.sin_salto_minimo`, `PuenteVII.una_no_basta`, `PuenteVII.dos_ganancias`, `PuenteVII.maximo`, `EscalaVII.modelos_indistinguibles`, `PlanckVII.exponentes`, `PlanckVII.separacion_y_continuidad` |
| 9–10 | Gram rank, phase quotient and the restricted meridian | `Distancias.rango`, `Hopf.observable_iff`, `BlochVII.meridiano`, `BlochVII.obstruccion`, `BlochVII.condicionada` |
| A.4, 12 | Delay coordinates, hidden tangent and the additional vector-response condition | `CanalesVII.dimension`, `ToroVII.fase_oculta`, `SalidaVII.minimo`, `CiclosVII.historia_continua`, `DimensionVII.espectro`, `AxialVII.criterio`, `DimensionVII.plano_no_nulo` |
| 13 | Symmetry records and their limitations | `Enlace.factor`, `Conjunto.prediccion`, `Conjunto.limite` |
| 14, B | Abstract tests and algebraic recovery under the count identities | `ObservableTests.evolution`, `ObservableTests.separates_iff`, `ObservableTests.least_record`, `Principios.recuentos_recuperan_par` |
| A.5 | A one-bit extension of an exact planar observation | `BitVII.suficiente`, `BitVII.necesario` |

The 650 inherited entries consist of 536 results selected from the author's version 0.16 notebook, three general results from preprint 0.3 and 111 declarations from preprint 0.4. All supporting local files are included. Version 0.5 added 147 declarations about joint invariance and geometry, 28 about event clocks and relative phase, and eight about the scope of physical predictions. Version 0.6 retains all 833 earlier entries and adds 97 indexed results across four modules. ClockGradient contributes 22, Weight 17, Source 43 and Release 15.

Version 0.7 preserves all 930 declarations from version 0.6. The energy and clock supplement contributes 117, the operator geometry supplement 246, and the 0.7 integration 35. The latter include the test using equilibrium rates, continuity of the entire measured profile, the example with a jump in dimension, passive edge minimization and an exact comparison budget. The 41 added modules are compiled with warnings treated as errors. To preserve the older Geometry module the new one is named ClockGeometry. Only the import in Reading was adjusted.

| Section | Key results | Additional input or limit |
| --- | --- | --- |
| 2.1 | `FoundationStudy.classify_invariants`, `FoundationStudy.informative_iff`, `FoundationStudy.flip_has_no_informative_anchor` | A given transition relation. A label can exist without being informative or observable. |
| 2.2 | `FoundationStudy.energy_from_force`, `FoundationStudy.balance_iff`, `FoundationStudy.motion_cost`, `FoundationStudy.zero_offset_witness` | Unit mass on a line, a common rate and a continuous force of position. Positivity needs motion and a lower normalization. |
| 2.3 | `FoundationStudy.three_operational_forms`, `FoundationStudy.spring_witness`, `FoundationStudy.difference_iff`, `FoundationStudy.reversible_step`, `FoundationStudy.no_global_elapsed`, `FoundationStudy.same_laws`, `FoundationStudy.hidden_rate_unreadable` | Signed composition across all triples of records. A decoupled degree of freedom leaves visible trajectories unchanged. |
| 10.1 | `QuantumStudy.pairs_iff_readout`, `QuantumStudy.pairs_iff_affine`, `QuantumStudy.born_iff`, `QuantumStudy.cubic_witness`, `QuantumStudy.operational_alternatives` | Full pure qubit sphere and fixed axis. The mean-vector sufficiency premise is independent of the operational balance rules. The pointers encode probabilities, without simulating frequencies. |
| B.3 | `LocalStudy.separation_iff`, `LocalStudy.least_for_prediction`, `LocalStudy.finite_orbit_collision` | Smooth characters of the multiplicative group of the p-adic field and the reciprocal local factor as defined in the paper. No Galois correspondence is used. |
| 15.2 | `ExcursionStudy.character_iff`, `ExcursionStudy.minimal_record`, `ExcursionStudy.bounded_tick`, `ExcursionStudy.clock_rigidity`, `ExcursionStudy.calibrated_clock` | Algebraic identities for relative comparisons and invariance under simultaneous translation. The clock also uses the transfer path and continuity. |
| 16.1 | `RedshiftStudy.site_laws`, `RedshiftStudy.genuine_ticks`, `RedshiftStudy.arbitrary_ratio`, `RedshiftStudy.no_calibration_readout`, `RedshiftStudy.exponential_of_homogeneous` | The site comparison is a free schedule unless further restricted. The exponential form requires translation symmetry. No spacetime metric is derived. |
| 2.4 | `StepStudy.account_iff`, `StepStudy.pair_laws`, `BalanceStudy.contrast_bound`, `PhysicalTests.arbitrary_share`, `PhysicalTests.no_common_response` | A preserved contrast gives a scalar budget. Balance alone leaves a free function. |
| 5.1 | `PhysicalTests.flux_iff`, `PhysicalTests.reduced_field_iff`, `PhysicalTests.branching` | Fixed linear observation of rates and positive progress derivative. A closed instantaneous field alone does not ensure uniqueness of trajectories. |
| 6.1 | `ComparisonStudy.principle_iff`, `TransportStudy.matches_iff`, `UnifiedStudy.classification`, `UnifiedStudy.site_laws`, `UnifiedStudy.normalized`, `UnifiedStudy.realization` | Independent controls, mixed contrasts, bounds and calibrations. Site scale and adjustment slope are free. |
| 10.2 | `SphereStudy.magnitude_iff_signed`, `HigherStudy.signed_threshold`, `HigherStudy.angular_threshold` | Labels are full vector displacements. The angular calibration requires a bounded response. |
| 12.1 | `PhaseStudy.dense_of_no_threshold`, `PhaseStudy.threshold_selection`, `PhaseStudy.separation` | Transverse isometries commute. Absence of a separating threshold is an extra premise. |
| 16.2–16.4 | `ClockGradient.same_local`, `ClockGradient.cycle_gradient`, `WeightStudy.cycle_balance`, `WeightStudy.arbitrary_force`, `WeightStudy.identification_iff`, `WeightStudy.universal_iff`, `WeightStudy.weight_iff`, `WeightStudy.gradient_iff` | Signed divisible inventories. Reversible substitutions, first-order auxiliary neutrality and inertial calibration need independent evidence. |
| 16.5–16.6 | `ClockGradient.geometric_mean`, `ClockGradient.local_gradient`, `ClockGradient.two_distance_prediction`, `ClockGradient.one_echo_blind`, `ClockGradient.rindler`, `ClockGradient.schwarzschild_second` | Kinematics supplies null factors. Exact all-time stationarity differs from a noisy finite sample. The spherical calculation takes the radial derivative law as input. |
| 16.7–16.8 | `SourceStudy.Network.solve_iff`, `SourceStudy.Network.reconstruction`, `SourceStudy.Network.inverse_iff`, `SourceStudy.Network.visible_bound`, `SourceStudy.Triangle.freedom`, `SourceStudy.Triangle.transverse` | Connected symmetric network, linear constitutive law, specified loads and compensating source. The metric is a resistance distance. Its spatial interpretation is open. |
| 16.9 | `SourceStudy.Network.insertion`, `SourceStudy.Network.transfer_eq`, `SourceStudy.Network.coupling_iff`, `SourceStudy.Network.excitation_iff` | One common quadratic interaction and the same background couplings across runs. Its relation to reversible physical work is an extra premise. |
| 16.10 | `ExchangeStudy.identified_iff`, `ExchangeStudy.base_energy`, `LinkStudy.unit_source`, `ConjugateStudy.source_iff_translation` | Reversible conversion, independent calibration and the choice of field coordinate. |
| 16.10.1–16.10.2 | `LoopStudy.exact_gap`, `SynthesisStudy.half_rate_separation`, `EnvelopeStudy.gap`, `SynthesisStudy.independent`, `SynthesisStudy.compare_orders`, `SynthesisStudy.interchange` | The two-site discrepancy and a conditional nonlinear law with endpoint work and reciprocal response. |
| 16.11–16.12 | `ReleaseStudy.channel_action`, `ReleaseStudy.release_iff`, `ReleaseStudy.universal_iff`, `ReleaseStudy.differential_iff`, `ReleaseStudy.primitive`, `ReleaseStudy.arbitrary_release`, `ReleaseStudy.rising` | Positive profiles and a specified variation law at release. The velocity is the trajectory derivative in the physical interpretation. The relation between radar and proper length and the common clock profile are additional inputs. |
| 16.13 | `GeometryStudy.measured`, `GeometryStudy.network_distance`, `GeometryStudy.anchored`, `GeometryStudy.between_sites`, `GeometryStudy.reconstruct` | An operational Gram matrix. At an orthant boundary measurements use admissible increments. |
| 16.14–16.16 | `ClassificationStudy.classification`, `ClassificationStudy.finite_test`, `RateTestStudy.rate_test`, `RateTestStudy.reconstruct_column`, `ChebyshevStudy.four_sites`, `ScaleStudy.scaled_law` | The classification, both versions of the finite test, and the reconstruction formula use the specified exponential coupling. |
| 16.12.2, 16.17 | `CasesStudy.redistribution`, `CasesStudy.same_total`, `ContinuityStudy.signal_continuous`, `ContinuityStudy.jump`, `ContinuityStudy.arbitrarily_close`, `BoundaryStudy.exact_rank` | Equal total imposed load. There is no assumption of a conserved minimized action across the examples. |
| 16.18 | `TraceStudy.discrete`, `TraceStudy.identity`, `TraceStudy.continuum`, `TraceStudy.same_minimizers` | Passive interior and fixed endpoint functions. The interval field has a continuous derivative on the closed interval. |
| D.2 | `ScanStudy.specification`, `ScanStudy.dimension` | A linear membership search is charged the current set size. The theorem covers the answer and an upper bound on this comparison budget. It is not a timing guarantee. |
| A.5 | `EventStudy.unique_clock_iff`, `EventStudy.persistent_clock`, `EventStudy.reusable_bits` | Counting transitions requires path independence. No duration in seconds follows. |
| 18 | `PhysicalTests.trajectory`, `PhysicalTests.reversal_bound`, `PhysicalTests.exposure` | Symbolic identities and a deterministic inequality. The data, uncertainty estimates and timings are outside Lean. |
| 20 | `ProtocolStudy.interaction_test`, `ProtocolStudy.separate_tests_insufficient` | A mixed term escapes all individual calibrations and fails the joint criterion. |

The general mixed-partial obstruction in Section 16.10.1 is derived in the text. Lean covers the exact rectangle and nonlinear replacement. The loop requires two independent loads. The spatial integral of Section 16.12 follows on paper from the primitive and the discrete bound. The lower bound of n equilibria for full operator identification by rates alone at the end of Section 16.15 is a paper argument. The single-pulse reconstruction formula is in Lean. In Section 16.18 the field on the interval is parameterized on the real line with the differentiability hypotheses confined to [0,1]. Equality of the rates and of their admissible derivatives follows in the text from equality of the visible minimizers at every load. All timing measurements and numerical data are outside the kernel proof.

The Langlands correspondences, the geometric construction of excursion operators, a unique physical selection of the gravitational action and the empirical status of the proposed postulates remain outside the formalization. Appendix B.3 uses the rank-one factor formula as a definition. Section 15.2 reconstructs an abstract character of a group. All numerical checks run separately from Lean.

## Provenance

The self-contained edition of `PuenteVII.lean` supplies the required reflection and energy definitions with two local supporting proofs. It omits two separate corollaries about zeta zeros. The supporting modules Geometry, Radial, Arms, Abel, Eta, Path, Reflection, Closure, Energy, Windows and Flex are reproduced from [the author's version 0.5 preprint](https://doi.org/10.5281/zenodo.25757383). The accompanying `LICENSE-v0.5` is the license for those eleven files. The original code in this release is also distributed under the MIT License. The article is distributed under CC BY 4.0. Copyright © 2026 Alejandro Teixeira Muñoz.

OKHAM contributed to the original finite and algebraic investigations. OpenAI Codex assisted with analysis, literature review, drafting, formalization, numerical checking and preparation. The author retains responsibility for the content. The preprint has not been peer reviewed.
