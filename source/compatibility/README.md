# Joint fits, internal clocks and physical scale

This directory contains the proofs and numerical checks for the compatibility studies in draft 0.23. Keep it inside the extracted source tree. The verifier builds earlier modules from the parent directory and two numerical checks reuse its [geometry simulator](../geometry/check.py).

## Find a result

Use [roots.tsv](roots.tsv) to look up each Lean declaration by name, file and line. The section numbers below refer to the manuscript.

| Sections | Question | Starting points |
|---|---|---|
| 6.4–6.5, 8.1–8.2 | When do common records and clock comparisons admit a joint description? | [AnchorCore](AnchorCore.lean), [Crossings](Crossings.lean), [EventTime](EventTime.lean), [ClockNetwork](ClockNetwork.lean) |
| 16.22.1, 17.6.9 | What do exterior rates and calibrated cycles determine? | [NewtonClock](NewtonClock.lean), [Monodromy](Monodromy.lean) |
| 17.18.1, 17.24–17.26 | Which exchanges preserve the charge and sustain a clock? | [Exchange](Exchange.lean), [CoupledAnchor](CoupledAnchor.lean), [ScaleBalance](ScaleBalance.lean) |
| 17.27–17.30 | What survives a change of time scale? | [LocalScale](LocalScale.lean), [ScaleData](ScaleData.lean), [ScaleOrbit](ScaleOrbit.lean), [ScaleNetwork](ScaleNetwork.lean) |
| 17.31–17.34 | What additional calibration could separate Newton's constant from the matter coefficient? | [NewtonBridge](NewtonBridge.lean), [field calibration](FieldCalibration.md), [counted action](ActionDensity.md), [JointScale](JointScale.lean) |
| 18.8–18.9, 19.2–19.3 | Which measurements can be withheld from a fit? | [ClockSpectra](ClockSpectra.lean), [NewtonBridge](NewtonBridge.lean), [CurvatureScale](CurvatureScale.lean), [ScaleDegree](ScaleDegree.lean) |
| 20.4–20.5 | What bounds follow from the proposed charge spectrum? | [GravityConjectures](GravityConjectures.lean), [JointBounds](JointBounds.lean) |

The internal reading $\chi=\kappa T$ determines the product $GI$ under the stated gravitational and unit conventions. A value of $G$ requires independent information. The counted intervention assumes a certified change of occupancy per sector. The charge bounds are conditional tests of hypotheses.

## Reproduce the checks

Use Python 3.10 or later with assertions enabled. The full check requires Lean 4.38.0-rc2 and prebuilt Mathlib with the revisions in [dependencies.json](../lean/dependencies.json). Put the matching Lean executable on PATH or set LEAN to its absolute path. Set LEAN_PATH to the absolute compiled library directories for Mathlib and its dependencies. Run these commands from this directory on Linux.

~~~sh
python3 -B verify.py --index | cmp roots.tsv -
python3 -B verify.py
~~~

The first command checks the index alone. The second builds the [40 prerequisites](prior.tsv) and the 29 modules here in a temporary directory, tests joint imports and audits 366 theorem declarations including auxiliary lemmas. It rejects Lean warnings and allows only propext, Classical.choice and Quot.sound as axiomatic dependencies. Compare the summary and numerical results with [verified.txt](verified.txt). Last digits of floating-point results can vary.

The [Integer checks](../identities/Arithmetic.lean) give separate proofs of all 54 distinct compatibility identities. The real-valued proofs use the hypotheses of each study.

## Run the numerical controls alone

The seven scripts use the Python standard library. The full verifier also runs them.

~~~sh
python3 -B trajectories.py
python3 -B phasecheck.py
python3 -B scancheck.py
python3 -B rational.py
python3 -B newton.py
python3 -B benchmark.py
python3 -B jointcheck.py
~~~

- **trajectories.py** checks 31 withheld curvature contrasts on simulated trajectories. **phasecheck.py** tests the fixed-mode inversion. **rational.py** tests the free mode, rescaling and rounding.
- **scancheck.py** combines a calculation from the printed BACON frequency ratios with a separate simulation under three time parametrizations.
- **newton.py** inserts a synthetic value of $G$ to test an inverse. **benchmark.py** uses the teaching data and torsion law in Section 18.9. Neither experiment measures $\chi$ in the evolving source.
- **jointcheck.py** replays the synthetic calibration of Sections 17.34 and 19.2.2 with exact rational numbers. It checks three corrupted readings and three dilations. The coefficient hypothesis for the order experiment in Section 19.2 is explicit in [JointScale.order_curvature](JointScale.lean).

The figures are supplied. To regenerate them in a working copy with ReportLab installed, run **python3 -B clock_figure.py** and **python3 -B precision_plot.py** from this directory. They overwrite phase.pdf and precision.pdf.
