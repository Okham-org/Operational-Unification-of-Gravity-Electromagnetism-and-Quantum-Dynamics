# Which constants does compatibility determine?

The [index](roots.tsv) lists 164 named theorems, including auxiliary lemmas, in twelve modules. The proofs distinguish compatibility of laws from calibration of their free coefficients.

## One evolving solution

[JointDynamics.coupled](JointDynamics.lean) starts with the [specified local preparation](../relational-selection/PhysicalPairs.lean). It uses the spatially flat metric, conformal lapse, twelve matched electromagnetic sectors, wave number 3 and a two-level state. It establishes the field equations, state normalization, stress conservation, the curvature trace identity and stationarity of the reduced action under the stated variations. The lapse constraint is a separate input.

The comoving cell exchanges pressure work. [CellAccount.conservation](CellAccount.lean) integrates its local balance, giving

$$
E_{\rm cell}(t)+R(t)=60+R_0,\qquad
R(t)=R_0+\int_0^t p_{\rm phys}(s)\frac{d}{ds}r(s)^3\,ds.
$$

For any positive initial reserve, both shares stay positive on a short open interval. The increasing field variable $b$ records each clock tick. [CellAccount.laws](CellAccount.lean) verifies the [operational postulates](../../lean/Modelos.lean). The reserve records exchanged work. It contributes no extra matter to the field equations.

Fix the initial scale derivative $\ell>0$, longitudinal splitting $m>0$ and positive initial reserve. The constraint gives $\kappa=\ell^2/20$. [JointCalibration.realize](JointCalibration.lean) realizes **every positive** limiting ratio $z/(-u)$ by varying the transverse coupling $g$. Here $u,z$ are components of the two-level state's Bloch vector. [JointDynamics.distinguish](JointDynamics.lean) compares different laws at matched field-clock readings. The initial current can vary with the coupling. The operational postulates allow measurable differences even in this restricted family.

## Calibration with curvature withheld

[FieldReference.ambiguity](FieldReference.lean) shows the ambiguity in a specified list of slopes when the clock gain is unknown. [SectorClock.recover](SectorClock.lean) instead uses the signed tangent $\beta$ of the change in transverse magnetic direction in a resolved sector. Each reading can have its own common nonzero gain on the two axes. The orientation and the preparation are fixed. Write $A,Z,L$ for the initial right limits of $u/\beta,z/\beta,(r-1)/\beta$. Then

$$
m=-A/2,\qquad g=Z/2,\qquad \kappa=L^2/20,\qquad
\lim_{t\downarrow 0}\frac{\mathcal R(t)}{\beta(t)}=-\frac{3}{10}AZL^2.
$$

These parameters determine the action density throughout the given family. With slopes relative to $b$, [WholeTrajectory.predict](WholeTrajectory.lean) gives $r^3\mathcal R=-(3/10)AL^2z$ throughout the local solution. The slopes agree because $\beta/b$ tends to one. The second test needs later readings of $r,z$. The factor $3/10$ depends on the preparation and the supplied equations.

## Separate compatibility tests

| Modules | Conditions and scope |
| --- | --- |
| [CommonCone](CommonCone.lean) | Reciprocal linear boosts and a composition test impose a common coefficient. An invariant finite speed fixes its form. The free segment action also uses continuity, additivity at rest and exact invariance. |
| [QuantumScale](QuantumScale.lean) | In diagonal quantum evolution with shared time and energy units, equality of the mixed energy changes on all rectangles with at least one nonzero change forces a common inverse action scale when the phase differences fit one joint evolution near time zero. All common positive scales remain possible. |
| [RadialAction](RadialAction.lean), [GaussAnnulus](GaussAnnulus.lean), [ElectricFreedom](ElectricFreedom.lean) | For the specified radial responses on a spherical annulus, one action requires equal source and test charges. The normalized work reading still ranges over all positive values. |
| [UniversalGravity](UniversalGravity.lean) | With constant coefficients in the given Ricci and scalar family, independent scalar gradient and intersector transfer select the trace coefficient and force equal matter couplings. The common strength can vary in the pointwise derivative data. |

The independence test on gravitational data and the annulus experiment impose separate hypotheses. They provide no automatic identification of their parameters with those of the evolving solution.

## Reproduction

Run from the extracted source root on Linux with Python 3.9 or later and assertions enabled. Keep the directory structure in the [build plan](batch.json), which selects 39 existing modules including [Radiation from the field study](../../dynamics/relational-field/Radiation.lean).

~~~sh
python3 -B reconstruction/relational-compatibility/verify.py --records-only
python3 -B reconstruction/relational-compatibility/verify.py
~~~

The first command checks the inputs, the index and the [archived proof reports](proofs.txt). It reruns [experiment.py](experiment.py) and compares the output to [synthetic.json](synthetic.json). This noise-free fourth-order Runge–Kutta test uses three preparations, six early windows per preparation and a later curvature estimate from centered differences of the scale. Both the estimate and the prediction use data generated from the same equations. Increasing the second magnetic component's gain by 25% before rotation gives about 48.8% relative curvature error in the shortest window. The numerical test carries no experimental uncertainty estimate.

The second command also rebuilds in a fresh directory, checks the exported proof bodies and invokes the default Lean kernel. Follow the [main toolchain instructions](../../README.md) with Lean 4.38.0-rc2, leanexport and leanchecker on PATH and absolute Mathlib and dependency build paths in LEAN_PATH. Supply a stack hard limit of at least 400000 KiB or unlimited. See the [release replay](replay.txt).
