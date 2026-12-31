# From two readings to a torus, and from two intervals to an order test

These results first appeared in draft 0.13 and accompany §§17.6.1–3 and 17.22.4–7 of the current paper. The two calculations have different physical inputs. The charged clock travels on prescribed paths. The order test compares propagators sampled on one solution of the reduced dynamics, with the background held fixed during the comparison. The auxiliary curve enters only in interpreting the cycle data.

## Which parts follow?

| Input | Consequence checked in Lean | Boundary |
|---|---|---|
| Operational account of §2, with no labelling of the controls | [Operational](Operational.lean) gives an identical account with two different reversible realizations. Only one commutes. | The objection persists with a real tick. It concerns what the account can identify. |
| Two-level phase law, independent signed delay and flux, nonzero charge and frequency, two phase-sensitive scans | [PhaseTorus](PhaseTorus.lean) identifies continuation equivalence with equality of the two phases. All pairs occur. The image of the scans is homeomorphic to two circles. [FromReadings](FromReadings.lean) gives the measured composition rule. | The input includes the physical phase law and access to coherent continuations. The topology is that of the measured image. |
| Real plane with marked turns, then a metric from the in-phase quadrature | [Modulus](Modulus.lean) separates the complex lattices with parameters i and 2i. [Response](Response.lean) differentiates the loss and selects the unique upper half-plane parameter for every lower-level weight strictly between zero and one. | The metric is a convention based on a measurable response. The marked orientation selects the sign. [Why the cycle data do not suffice](Modulus.md). |
| Ordered cycle basis, assigned multipliers and normalized degree recurrence | [Duality](Duality.lean) classifies the solutions. [FromReadings](FromReadings.lean) proves uniqueness, accessibility and observational equivalence, including a joint reconstruction with the square metric. | The recurrence and assignment of phases to cycles are inputs. Monodromy is treated at rank one with unitary values. The proof does not implement sheaves or a categorical correspondence. |
| Two prescribed elements in the image of a representation of the closed oriented surface group | [Surface](Surface.lean) classifies the admissible genera. Noncommutation requires genus at least two. | [The presentation is an input](Surface.md). No unique surface follows, and a curved connection need not factor through the fundamental group. |
| A common frame, local Pauli evolution and initial generator data | [Propagator](Propagator.lean) derives the local expansions and constructs the second interval from one evolution. [OrderLimit](OrderLimit.lean) gives the sixth-order limits. [ScaleCheck](ScaleCheck.lean) proves the ratio for any positive rescaling and for halving when the leading coefficient is nonzero. | Existence of the local evolution, the coordinate product rule and physical implementation are inputs here. The coefficient with factor 20 also requires the specified preparation and initial Einstein constraint. |
| Bloch equation with the same generator, initial state along positive Y | [BlochOrder](BlochOrder.lean) derives the signed determinant and agreement before and after squaring. [OrderTest](OrderTest.lean) includes the two couplings giving 784 and the signed reconstruction. | The signed determinant measures the oriented area of a parallelogram. Inferring the scale slope needs both nonzero initial state slopes and an independent initial electric direction. |

For the underlying mathematical identifications see [MIT on complex lattices](https://math.mit.edu/classes/18.783/2023/LectureNotes15.pdf#page=5), [MIT on Abel–Jacobi](https://math.mit.edu/classes/18.783/2022/LectureNotes23.pdf#page=7), [Frenkel on the rank-one Hecke relation](https://math.berkeley.edu/~frenkel/houches.pdf#page=49) and the [UCL surface presentation](https://www.homepages.ucl.ac.uk/~ucahsgh/curves/lecture2.pdf#page=7). These are external results.

## Reproduce the checks

Use the prebuilt Mathlib dependencies in the parent guide, Lean 4.38.0-rc2 and Python 3.10 or later. Set LEAN_PATH to absolute compiled library directories and put lean on PATH or set LEAN to its absolute path. From this directory run

~~~sh
python3 -B verify.py
~~~

The verifier uses one Lean thread, writes temporary compiled files, checks the source locations in [the index](roots.tsv), compiles the original Modelos.lean and all twelve modules, then checks logical dependencies for the 145 public theorem declarations and two equivalences. These include supporting lemmas and 22 previously separate order results. They are not 147 independent physical findings. See [the recorded audit](verified.txt). The other batches from 0.12 retain their own prior evidence. This supplement does not replay those batches.

The auxiliary additive identities belong to the [Integer checks](../identities/Arithmetic.lean). Real and complex calculations and the passage to the physical model require separate arguments.

## Synthetic checks and their limits

Run [check.py](check.py) for the original [numerical comparisons](numerical.txt). The initial character calculation there uses level-specific characters on two control increments. Its 2,401 checks are distinct from the marked phase-cycle identification in §17.6.3. The propagator tests use 60 primary interval pairs and 24 further pairs on the same simulated fields, including limiting controls and signed recovery. Extrapolation uses the weights (64, −20, 1)/45 at steps h, 4h and 16h. Field data for the electric reference come from the initialization. The zero-coupling control keeps the matter evolution equations fixed.

Run [predictions.py](predictions.py) for [the new comparisons](predictions.txt). It reconstructs both quadratures from synthetic port probabilities, compares 2,401 composed settings, estimates two marked shapes by centered differences and computes five ratios from unscaled joint probabilities. The small probabilities illustrate the experimental difficulty. Both scripts use the standard library with assertions enabled. These are consistency checks of the ideal response and the reduced equations. No experimental data have been added.
