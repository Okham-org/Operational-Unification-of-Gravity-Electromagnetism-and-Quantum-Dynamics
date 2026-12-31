# Two thermal scales

Sections 18.13.20–26 and 21.3.4 of the manuscript consider four questions. What can be identified in the isolated optical model? What changes with reciprocal heat exchange? What fixes both scales relative to the bath? Which additional measurement can supply an absolute unit?

## Reproducible checks

From the extracted source tree with Python 3.11 or later run the following.

~~~sh
python3 -B thermal/verify.py
python3 -B thermal/verify.py --lean
~~~

The first command solves the [167 systems](matrices.json) with rational arithmetic and repeats [the synthetic control](control.py). The second adds proof checking. See [the toolchain instructions](../optical/README.md) for the optional Lean audit. 

The [reference reports](verified.txt) list logical dependencies of the 69 additional named results including intermediate lemmas. The formal audit compiles 44 modules, imports them together and compares the previous 300 proof reports. Warnings are treated as errors. The permitted dependencies are propext, Classical.choice and Quot.sound. This audit covers the exchange and optical group through the thermal analysis.

| Source | Scope |
| --- | --- |
| [ThermalRecords](ThermalRecords.lean) | Two free positive rescalings preserve the full scan and allow identical records satisfying the existing operational laws. |
| [DirectScan](DirectScan.lean) | Conditional inversion of two direct routes at two powers. The paired products exhaust the identifiable combinations up to the rescaling action at fixed layout. |
| [ReciprocalHeat](ReciprocalHeat.lean) | Rigidity up to common scaling with a reciprocal heat link, known deposits and independent drives. Includes two failure cases. |
| [ThermalRadiation](ThermalRadiation.lean) | Inversion of the positive fourth-power term, a two-point counterexample, free bath scaling and the prediction of a fourth reading. |
| [PassiveGaps](PassiveGaps.lean) | Two selected product configurations. The ordering across all copy counts forces a common log-odds slope. Every finite depth can miss different slopes. |
| [ThermalBridge](ThermalBridge.lean) | Calibrations transfer between runs only if optical sensitivities and the bath are shared. The joint theorem checks a withheld logarithmic population ratio. |
| [ScaleCatalogue](ScaleCatalogue.lean) | Three logical equivalences classify which of the five scale comparisons suffice. |

## Identifiability tests

The [input generator](identify.py) and [results](identification.txt) examine 32 subsets of R, U, V, L and E. They stand for the reciprocal ratio, first and second bath products, baseline log odds and a calibrated gap. The columns a,b,d,e of the matrices are *log changes* of the positive factors of Section 18.13.25. For each subset the program tests the two individual scale changes, their difference and both changes relative to the bath. A fixed value is zero change between descriptions. It does not imply a temperature of zero.

There are 160 such queries, three additional heat-network checks, two controls with unconstrained cubic polynomials and two predictions of a reserved contact response. Independent checks verify ranks and residuals. The unrestricted polynomial controls illustrate why the constitutive constraints matter. The nonlinear inversion is proved separately in Lean. The equations are assumptions of the calculation.

## Physical interpretation and negative controls

The direct optical, contact and radiative runs are different preparations. Matching a common bath and probe sensitivity across them is an experimental requirement. A relative calibration of deposited powers matters. Ratios in the contact and radiative inversions are unchanged under a common gain in each respective experiment. Unknown separate gains need not cancel. A degenerate heating pattern, zero thermal link or vanishing radiative term invalidates the corresponding inversion. Small denominators require uncertainty analysis.

The energy in the equilibrium relation is expressed in the same units as the thermal variable. With temperatures in kelvin the formal gap is the physical gap divided by the Boltzmann constant. Equality of the inferred slopes uses the specified probability ordering and product preparations. Equilibration of the auxiliary probe with the driven system is additional physical input. The population prediction is conditional.

The [example output](control.txt) uses constructed readings. It includes a test of four dilations and counterchecks for unknown absorption and finite-copy inspection. The numerical odds conversion is cross-checked by an integer power identity. The synthetic preparation supplies no evidence about the temperature of the chip in the published optical experiment.
