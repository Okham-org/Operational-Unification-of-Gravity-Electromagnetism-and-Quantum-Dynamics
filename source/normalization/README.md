# Matter normalization, action weights and the gravitational coupling

[Lean declaration index](roots.tsv) · [Verification output](verified.txt)

This is a mathematical supplement to *On the Relational Foundations of Physical Reality*, preprint 0.23, §§17.31–17.35.1 and 19.2–19.2.2. It uses the classical flat FLRW preparation with twelve equivalent sectors, a two-level matter variable and a transverse field. The positive kinetic coefficient $I=\varepsilon T$ has units of mass per length. Each sector has the same physical normalization. The Einstein–Friedmann identification $c^2\chi=8\pi G I$, the field identification $2u_B=I c^2k^2$ and the physical action coefficient $A=\varepsilon V$ are additional physical inputs.

## What selects the normalization?

* [One geometry for a whole family](OccupationOrbit.md). For each integer $N>0$ the same normalized trajectory solves the coupled equations on one common local interval with $I_N=\hbar NT/V$ and $G_N=c^2\kappa V/(8\pi\hbar N)$. The proof covers all tensor components and conservation. Absolute energy densities differ. A measured wave number and energy density would already determine $I$.
* [Periodic cells](ModeCell.md). Even with absolute magnetic energy, relative geometry and unresolved count can leave a discrete scaling freedom. In the calibration equations, replacing the length by $b$ times the length, the count by $b^4 N$ and the coupling by $G/b^2$ preserves the mode winding, shape, $ckT$, $\chi$ and $u_B$ for positive integral $b$. This is a different ambiguity from replication at fixed wave number.
* [Independent capacity bounds](PrimitiveCount.md). Relative counts determine a primitive vector when they admit a fit. The physical vector can be any admissible common multiple. A sufficiently restrictive independent capacity can determine the multiple even with finite interval data.
* [SpinPhase](SpinPhase.lean) and [ProjectiveWeight](ProjectiveWeight.lean). A closed change of representative changes the integrated action by $-2\pi w A$. Requiring a single-valued scalar action phase on projective histories, including an independent unit winding, is equivalent to an integer positive weight $A/\hbar$. Diagonal rephasing alone tests the sum. The integer weight has no automatic interpretation as a particle count.
* [Latitude](Latitude.lean), [Horizontal](Horizontal.lean) and [Transverse](Transverse.lean). An external Hermitian traceless control realizes an ideal cyclic ray with overlap $\exp(-2\pi i s)$ for one spinor. The total spin Lagrangian cancels on the driven solution. The measured phase requires a reference. These controls have not been derived as a self-consistent intervention in the autonomous cosmological solution.
* [PhaseCalibration](PhaseCalibration.lean) and [PhaseSampling](PhaseSampling.lean). If the interferometer returns the product of $N$ overlaps with the same $N$ as in the action, the first return in the population scan is $s_*=1/N$. Equal grid spacing leaves counts separated by the grid size indistinguishable. A bound on the count and on phase errors suffices to unwrap the scan. A common shift of both interferometer arms cancels.
* [CalibratedAction](CalibratedAction.lean), [PhysicalSlope](PhysicalSlope.lean) and [JointInverse](JointInverse.lean). The quantity called area in the code is $a_*=[k^3 V/(ckT)]s_*$, a dimensionless product. A certified single increment at common $I,k$ gives the same quantity from the cell difference. With an absolute per-sector $u_B$, the positive solution is $I=\sqrt{2\hbar u_B/(c^3a_*)}$. The measured dimensionless response $\chi$ then fixes $G$ under the assumed gravitational identification.

The physical slope $C$ of the Ricci scalar can be withheld. The test is $C/S>0$ and $2u_Ba_*S^2=\hbar c C^2$, with $S=24\chi DU/X\ne0$. JointInverse.unique_iff proves existence and uniqueness for the four scalar matching equations. JointInverse.count_test checks the integer baseline separately. A complementary determination $G=c^4 C/(192\pi U W_y)$ requires independent work per unit normalized field amplitude. Computing $W_y$ from $XW_y=2u_BD$ would make agreement with the field expression automatic. The manuscript's local ratios and units are summarized in Sections 17.27, 17.31 and 17.32.1.

No experiment has validated the collective readout or the mapping of action weight to the gravitating source. The calculations select no numerical value of Newton's constant in nature. The mathematical counterexamples only address the stated reduced assumptions.

## Verification

The 47 Lean sources in prior/ are unchanged from the main source tree. [prior.tsv](prior.tsv) maps each import to its original location under the draft's source directory. The main source license accompanies those files. [dependencies.json](dependencies.json) gives the mathlib and dependency revisions. Lean 4.38.0-rc2 and prebuilt dependencies are required for verification. Use an environment in which LEAN points to the Lean executable (or lean is on PATH) and LEAN_PATH contains the compiled mathlib and package library paths, without prebuilt article modules. The verifier builds into a temporary directory, probes the combined imports at both stages, and audits 137 declarations against the allowed set propext, Classical.choice and Quot.sound. Run from this directory with Python 3.10 or later and assertions enabled.

~~~sh
(cd .. && sha256sum --quiet -c SHA256SUMS)
python3 -B verify.py --index | cmp roots.tsv -
python3 -B verify.py
~~~

For independent subsets the following commands replay just the integer obligations or run the numerical examples. The numerical scripts require only the Python standard library.

~~~sh
lean ../identities/Arithmetic.lean
python3 -B crosscheck.py
python3 -B phasecheck.py
~~~

The 53 different integer statements for normalization are in the [Integer checks](../identities/Arithmetic.lean). They test cancellations under changes of scale. The models over real numbers, complex vectors and tensors require separate arguments.

For example, if $i$ and $s$ are the degrees of $I$ and $k^2$, respectively, then $(i+s)-s=i$. Checking this cancellation leaves the underlying physical equations open.

The exact rational fixtures recover the synthetic inputs and detect six inconsistent records. The phase script tests 168 bounded-error histories and integrates a two-level control with fourth-order Runge–Kutta on 21 latitudes. It takes the fourth power of the resulting one-spinor overlap by construction. The empirical transfer law remains open.

## Sampling figure

Section 17.33.4 includes [sampling.pdf](sampling.pdf). To regenerate the vector figure in a scratch copy run `python3 -B figure.py` with ReportLab and DejaVu Sans. Font versions may affect the PDF. For checksums use the parent archive before regenerating files. See [the gravity guide](../gravity/README.md) for the comparison of gravitational identifications.
