# Does compatibility force thermal reciprocity?

Sections 18.13.27–33 and 21.3.5 distinguish equal and opposite shares in one exchange, reversal with a fixed device and equality of cross derivatives at one equilibrium. They also propose a calibration based on switching the contact at fixed individual deposits. The inputs and the two competing fits in the examples are constructed.

## Reproduce the checks

From the extracted source tree, run the first command with Python 3.11 or later to recalculate the equations and controls. The second command adds formal proof checking.

~~~sh
python3 -B reciprocity/verify.py
python3 -B reciprocity/verify.py --lean
~~~

See [the toolchain instructions](../optical/README.md) for the optional Lean audit. The verification command treats compiler warnings as errors, imports 53 modules and inspects 462 named results in the exchange and optical series. It compares all 369 earlier reports and checks that every logical dependency is among propext, Classical.choice and Quot.sound. The [reference output](verified.txt) lists the 93 additional reports including intermediate lemmas.

## Proof map

| Module | Inputs and conclusions |
| --- | --- |
| [RectifyingAccount](RectifyingAccount.lean) | The existing operational laws, a complete record and a passive exchange allow unequal magnitudes on reversal. |
| [GroupingHeat](GroupingHeat.lean) | The earlier refinement theorem and a constant capacity identification imply a common coefficient at fixed totals. Swapping unequal capacities' temperature readings can change the total. |
| [AdditiveContact](AdditiveContact.lean) | Exact addition of signed preparations and a sign constraint imply a unique nonnegative slope for each response. |
| [LocalResponse](LocalResponse.lean) | Diagonal equilibrium and a differential force a common first-order coefficient. Differentiating two stationary balances connects it to the earlier ratio. Finite rectification and a vanishing slope remain possible. |
| [NullContact](NullContact.lean) | Exact finite error, competing fits, a reserved preparation, nonlinear leak laws, the switching test and a bound for an approximate match. |
| [ThermalCycle](ThermalCycle.lean) | Three-terminal classification, maximum principle, hidden circulation, fixed versus floating third temperature and preservation of the cross identity for any two realizable composite states. |
| [CycleAudit](CycleAudit.lean) | Given a leaf order, symmetry follows. Given an untested cycle permutation, there is a directed counterexample with nonnegative reservoir entropy sum. The graph equivalence and minimum count are elementary arguments in the paper. |
| [PermutationAccount](PermutationAccount.lean) | Implements the cycle as a closed operation satisfying the three axioms. Identifies the external replacement needed for repeated fixed reservoir readings. |
| [SwitchBridge](SwitchBridge.lean) | At a common positive rise, relates optical derivatives, the ratio at a null and the differential ratio. Under the separate radiative and equilibrium laws, a null replaces the linear contact in the previous population prediction. |

## Dimension and reciprocity checks

[identify.py](identify.py) constructs ten rank checks for balanced and symmetric response matrices with two through six terminals. It asks 74 further questions, one per subset of pair comparisons with two, three and four terminals. The independent graph check counts components of the untested graph. The remaining dimension above the symmetric family must equal its edge count minus the vertex count plus the component count. The last six systems test a switching null, permitting independent input shifts at zero, one or both terminals. The program compares rational elimination against independent checks of ranks and residuals. See [the full matrices](matrices.json) and [the summary](identification.txt). This linear calculation supplies no constitutive law.

[control.py](control.py) reconstructs the competing fits, the reserved response, 800 synthetic settings and a false null with unchanged total power. See [control output](control.txt). The tolerance bound concerns true optical coordinates. Instrument errors, switch-induced changes in absorption, the availability of an independently controlled thermal link and the feasibility of reserving a probe population need experimental study. No data from the published optical device are fitted here.
