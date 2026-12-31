# Can several measurements share one explanation?

This supplement accompanies Sections 16.19.1–3, 16.27.6–7, 17.6.4–8 and 17.22.8–15 of the manuscript. The proof guide “Common clocks and joint tests” and [the theorem index](roots.tsv) identify the formal results. For a first example compare the shared clock in Section 16.19.3 with the three readings in Section 17.22.15. The hypotheses differ in one important way. A full nonzero reference fixes the clock derivatives uniquely. A single squared amplitude can leave several slopes.

## Reproduce the checks

Work in the root of the extracted source tree. Use Lean 4.38.0-rc2 with matching prebuilt Mathlib and dependencies on an absolute LEAN_PATH as described in the [source instructions](../README.md). Set LEAN to the binary path if it is outside PATH. The verification run used Python 3.12.16 with SymPy 1.13.1. No GPU or network is required with those prerequisites.

~~~sh
sha256sum --quiet -c SHA256SUMS
python3 -B extension/verify.py --index | diff -u extension/roots.tsv -
python3 -B extension/verify.py
python3 -B extension/infer.py extension/conflict.json
~~~

[The reference log](verified.txt) covers 157 public theorem declarations in 14 modules, including intermediate steps. The script compiles LinearFluidInvariant from measures and OrderTest, OrderLimit and Propagator from geometry. It builds the extension in a temporary directory, imports all 14 modules together and queries the axioms of every indexed theorem. It rejects warnings and dependencies beyond propext, Classical.choice and Quot.sound. A proof of an implication leaves its hypotheses to be established for the physical system. Earlier batches retain their own verification reports.

The auxiliary additive identities belong to the [Integer checks](../identities/Arithmetic.lean). Real and complex calculations and the passage to the physical model require separate arguments.

## Inputs, consequences and limits

| Question and files | What is supplied | What is checked |
| --- | --- | --- |
| [Comparing clocks](ClockGenerator.lean) | Calibrated vector data at the same event in two time coordinates | Clock triangles through second order, the oriented cross-product criterion and a shared reference for an arbitrary family. The interval proof in Section 16.19.2 uses full continuous records and is given in the text. |
| [Curvature inverse](CurvatureFamily.md) | Static spherical Einstein equations with isotropic stress and zero cosmological constant | Inverting a constant contraction ratio on an interval with constant positive pressure fraction, and a separate local test without an equation of state. [SymPy](CurvatureFamily.py) checks the contractions using the reduced equations. |
| [Cycles](CycleFamily.md) and [basis choice](MarkedPairing.lean) | A marked integer lattice and uniform elementary recurrences. The second test adds an integral bilinear pairing invariant under two shears | Extension, calibration freedom, quotient relations and the signed area up to an integer. The identification with a complex curve and the geometric Hecke operation is additional mathematical input. |
| [Closure](CycleClosure.md) | Two free cycles and an independently observed sum | Every pair admits a character. A triple may fail. Exact chord tolerance for the example is one. |
| [Detector response](JointResponse.lean), [two baselines](PairedScans.lean), [combined test](CurvatureScan.lean) | Finite phase mixture or common quadratic response, calibrated axes, static interval delay law | The determinant identifies two independent response directions. Its normalized ratio removes independent gains and linear shifts. A changing flux unit breaks the inference. The integrated delays enter the formal scan formula as inputs. |
| [Order and precession](OrderFamily.md) | Local Pauli evolution on one history with calibrated phases and a fixed projection | The order probability has coefficient C²S² for interval factor C and signed projection S. A different leading power remains possible when S vanishes. The signed state area also includes precession. |
| [Readout](ReadoutProtocol.lean) and [gate control](GateControl.lean) | Matched transfer to a calibrated reference, or deliberately prescribed rotations | Quadrature recovery, an error condition and the finite probability ratio. The gate control supplies the closing angle by design. |
| [Electric calibration](ElectricPair.lean) and [paired dynamics](JointDynamics.md) | Equatorial data, field derivatives, initial constraint and trace in a reduced action | Opposite radial field velocities can recover the sign of expansion. The scalar converse admits a nonnegative coupling. The additional sign test enforces strict positivity. These are local equations, with no existence claim for arbitrary global histories. |
| [Joint conflict](JointConflict.lean) | Equal normalization, a common branch, exact calibration and synthetic coefficients | A minimal contradiction, a bounded-error exclusion and a repair by allowing opposite branches at a common coupling. |

## Separating the diagnostics

The five Python checks run independently of the Lean proof terms. [Scans](scans.py) includes the response, phase recovery and counting controls. [Order simulations](order_family.py) compare products and state areas. [Electric pairs](electric_pair.py) use the simulator in the preceding geometry supplement. They compare two routes to a curvature slope on the same simulated histories. The reference outputs have the corresponding .txt names. Differences in floating-point libraries may affect the final digits.

[The scalar search](infer.py) accepts rational JSON numbers or fraction strings. Use the [supplied example](conflict.json) as a template. Fix a nonzero product P and a common W greater than one. Give 1 to 16 observations with unique labels, a kind and a value. J (order coefficient) and M (signed area in the u,z orientation) also require p with W greater than 1+p². The other kinds are R (Ricci slope), L (initial scale slope) and kappa (coupling). The unknown common L must be real and nonzero. The coupling is L²/(2W).

The program intersects linear and monic quadratic equations in L by exact rational arithmetic and radical roots. It lists all inclusion-minimal inconsistent sets and the surviving slopes when one reading is omitted. Run without arguments for the negative and positive controls. It assumes exact inputs. The separate Lean proof of an error margin applies to the specific synthetic example. This Python program is a diagnostic written for the stated scalar model. Its code is outside the formal proof.

No hardware experiment, observation of a new joint effect, derivation of a universal clock or proof of the geometric Langlands correspondence is claimed.
