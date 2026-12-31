# Composition of optical coefficients

Sections 18.13.11–18.13.19 and 21.3.3 of the manuscript explain which parameters enter as assumptions, which combinations follow from them and what would exclude a preparation. Start with the [six path definitions and independent inputs](../forward/README.md). Every transmission is an absolute probe power fraction, with launch index first.

## Reproduce the checks

Run these commands from the root of the extracted sources with Python 3.11 or later.

~~~sh
python3 -B composition/verify.py
python3 -B composition/control.py
python3 -B composition/verify.py --lean
~~~

The first command solves 48 [rational systems](matrices.json), checks the results and reruns the [synthetic control](control.py). The second displays the control results. Its [output](control.txt) records five retained fractions, one compatible reverse fraction and one rejected alternative. The two cold probe minima are zero in this control. It reuses the stationary solver in [the earlier calculation](../forward/predict.py), whose input validator requires strictly positive minima. The six target measurements of an actual chip are absent from both calculations.

The third command adds a Lean audit using [these toolchain instructions](../optical/README.md). The [reference results](verified.txt) list the 87 additional dependency reports. The audit covers 37 modules and 300 named results. The 213 prior reports are compared with the archived groups. The 87 additions below include auxiliary lemmas. Each module compiles with warnings treated as errors. The dependency check allows only propext, Classical.choice and Quot.sound. It covers this group of modules, not every mathematical statement of the manuscript.

## What to check in each proof

| Section | Source | Main question |
| --- | --- | --- |
| 18.13.11 | [CouplerComposition](CouplerComposition.lean) | Do continuous additive eigenphases determine the splitting law? Which rates remain free? |
| 18.13.12 | [RingClosure](RingClosure.lean) | Do the field recurrence and the coupler budgets give the two power lines? |
| 18.13.13–14 | [ThermalComposition](ThermalComposition.lean) | Which coefficients follow from the heat balance? Which two scale changes preserve all six outputs? How large is the local approximation error? |
| 18.13.15 | [SharpFeed](SharpFeed.lean) | What is the greatest cubic coefficient when the effective pump feed is capped and the probe feed is no larger? |
| 18.13.15 | [FeedComposition](FeedComposition.lean) | How do component bounds on pump feeds and probe-to-pump ratios combine along a single path? |
| 18.13.16 | [FixedPower](FixedPower.lean) | What is the least algebraic reverse reading at fixed direct power? Where does the uniform cubic bound touch it? |
| 18.13.17 | [ThermalLimit](ThermalLimit.lean) | Can positive cubic drives attain this lower edge? Can they approach it with variable parameters? |
| 21.3.3 | [ReviewTests](ReviewTests.lean) | How do simultaneous intervals propagate in the two-reading test? |
| 18.13.18–19 | [ClippedPower](ClippedPower.lean) | What if both endpoints of the allowed branch range are known? |
| 18.13.18–19 | [FiveReadings](FiveReadings.lean) | Does the actual six-path preparation obey the five-reading test? Can it exclude a table passing the earlier constraints? |

## Scope of inference

The calculation in [identify.py](identify.py) receives the log differences of the two positive products per ring. Eight choices of independent information on the two conversions and their ratio give six queries each. The tests check ranks and residuals. The [results](identification.txt) address identifiability given these products. The nonlinear invariances are proved separately in Lean. The equations specify the physical law in advance.

The cancellation identity (a+b)−b=a follows directly from `FeedComposition.cancel`.

The computed limits assume a specified line shape and a comparison between the two preparations. In the thermal model, ordering of the feed fractions across wavelengths suffices. Passive probe splitting alone does not establish that ordering. The separate [optical study](../optical/README.md) discusses spectral contrasts. Keep the two-reading and five-reading criteria separate from these retrospective comparisons.

## Repeating the optical test

1. Fix the two wavelengths, reference planes, preparation, power, scan direction and uncertainty procedure. Determine the cross-wavelength comparison independently. Confirm stationary operation or report hysteresis.
2. With absolute power fractions use the two-reading bound in Section 21.3.3. The 243/64 coefficient applies when the effective feed is capped at one half and dominates the probe fraction. An ordered passive probe splitter supplies another route under the detuning comparison in Section 18.13.18.
3. For the five-reading test reserve T13. Calculate the interval and the constrained minimum from the other five fractions. Keep input powers distinct from output powers. The lower bound is necessary and may be conservative for a specific chip. Division by a dark denominator is outside this test.
4. Use simultaneous uncertainties, including shared calibrations, to test exclusion. The endpoint rule of ReviewTests concerns the two-reading case. For the five-reading case, minimize the threshold over the joint uncertainty region before claiming exclusion. No empirical rejection or superiority follows from a constructed control.
