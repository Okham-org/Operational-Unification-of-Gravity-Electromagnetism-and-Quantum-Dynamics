# Gravity from clock comparisons, source exchange and optical resolution

This companion to *On the Relational Foundations of Physical Reality* 0.26 asks which measurements can distinguish gravitational models that conserve the same energy. It contains 30 study modules and five supporting modules from [the 0.25 source tree](https://github.com/Okham-org/Operational-Unification-of-Gravity-Electromagnetism-and-Quantum-Dynamics/tree/2d38031e12a363ba346dd772a94bf8d7c36c32b1/source). The Python controls use constructed examples. No experimental measurements enter the checks.

## Reproduce the results

Use Python 3.10 or later. The controls need only the standard library. Run the first command for the numerical checks alone. The second runs the same checks, compiles all Lean sources in a fresh temporary directory, imports all 35 modules together and inspects the axiom dependencies of the 280 study statements.

```sh
python3 -B verify.py --controls
python3 -B verify.py
```

For the full check, use Lean 4.38.0-rc2 with a built Mathlib at commit `3b556f815b813d7d43e156c4ffc2c07abb413ce0`. Place the Lean binary on `PATH` and set `LEAN_PATH` to the compiled libraries of Mathlib and its dependencies. For example, from a built Lake project pinned to those versions, run `lake env python3 -B /path/to/this/directory/verify.py`. The verifier resolves relative library paths before changing directory. It only needs the package and this Lean environment. Keep the module names isolated from other study directories.

[Input hashes](inputs.sha256) cover the Lean and numerical inputs. The [example transcript](verification.txt) reports the build and audit. The allowed Lean axioms are `propext`, `Quot.sound` and `Classical.choice`. The physical assumptions appear in the definitions and theorem hypotheses. The 83, 103 and 94 statements below exclude all results in the five supporting modules.

## 1. Which clock response composes over shells? · 83 statements

The static spherical model uses areal radius $r$, squared lapse $W=N^2$ and radial metric coefficient $1/B$. Suppose $U=W^s$ for some $s>0$ satisfies the three-dimensional shell average

$$
\int_{r-h}^{r+h}tU(t)\,dt=2hrU(r).
$$

[Shell](uniqueness/Shell.lean) gives $U=A+C/r$. [PowerSelection](uniqueness/PowerSelection.lean) combines a circular light orbit at $a$ with the hypothetical static clock measurement $2W(a)=W(2a)$. The resulting equation $2^s=1+s$ forces $s=1$ among positive powers. The chosen power family, shell weight, orbit and measurement are inputs.

[Rigidity](uniqueness/Rigidity.lean) also fixes $B$ under regularity, normalization and specified radial and angular null inequalities on the relevant domain. A counterexample on a restricted exterior shows why reaching the orbit matters. [PhysicalLink](uniqueness/PhysicalLink.lean) exhibits a continuum of compatible strengths. The checks leave the absolute coupling free.

## 2. When does exchange fix the exterior? · 103 statements

[Cases](exchange/Cases.lean) separates shell composition from null convergence in the operational account. [Komar](exchange/Komar.lean) adds a condition on an entire family of source loads $0<E\leq 1$. The surface quantity

$$
Q_E(r)=\sqrt{B_E/W_E}\,r^2 W'_E(r)
$$

must be independent of exterior radius at each load. With bounded redistribution of $W_E$, an empty reference, a nonzero response, differentiability and the indicated empty-load and far-field limits, the theorem gives $B_E=W_E=1-JE/r$ and $Q_E=JE$ for one nonzero $J$. Here $Q_E$ is a surface charge. In [Rigidity](uniqueness/Rigidity.lean) the auxiliary variable $L$ denotes $B/W$, whereas [Komar](exchange/Komar.lean) uses $L=\sqrt{B/W}$.

[The metric control](controls/metric.py) evaluates Christoffel symbols and Ricci components with rational arithmetic at the equator. It compares 320 cases with the reduced expressions and adds a single-load example. These finite checks cannot establish the surface condition for a continuum of loads.

## 3. Which part of the shear does a measurement miss? · 94 statements

For signed components in a common screen, let $S(x,y)=x^2/2+2y^2$. The unresolved power is $D=\langle S\rangle-S(\langle x\rangle,\langle y\rangle)$. [Hierarchy](resolution/Hierarchy.lean) proves that a consistent refinement increases the registered variance by the weighted within-cell variances. [FrameCheck](resolution/FrameCheck.lean) shows why the choice of screen matters. A common normalized quarter turn preserves the gap. Rotating only one of two equal samples can turn zero into one.

[Window](resolution/Window.lean) assumes the vacuum optical equations, shrinking affine intervals, uniform control of the Jacobi matrix, limits of specific secant slopes, initial expansion and expansion drop rate. With a matching macroscopic area response and the stated second derivatives, the limiting excess is minus the trace of the macroscopic screen's second derivative at the identity. Interpreting this as a Ricci contraction requires the geometric Jacobi equation in a common parallel screen.

[RosenTrace](resolution/RosenTrace.lean) and [Band](resolution/Band.lean) study a circular wave with envelope $\cos(\alpha u)$ away from its zeros. For amplitude $p=2\alpha/\omega$ and $\omega>0$, the supplied Rosen curvature expression vanishes. The component frequency is $\nu=\omega\sqrt{1+p^2}$. The rectangular-window law is

$$
D(h)=2\alpha^2\left[1-\mathrm{sinc}^2(\nu h/2)\right],\qquad \mathrm{sinc}(z)=\sin(z)/z.
$$

The formal frame calculation checks the matrix identities. Its identification with Levi-Civita parallel transport remains a geometric input.

[Sky](resolution/Sky.lean) reconstructs the quadratic directional response from nine readings up to a metric multiple. A positive quartic response interpolates those readings too, yet violates a rotated-axis identity. Its uniform error against any quadratic response is at least $144/625$.

## Independent controls

| File | Test |
|---|---|
| [uniqueness.py](controls/uniqueness.py) | Exact clock, exterior and cosmology examples |
| [metric.py](controls/metric.py) | Exact local curvature and shell contrasts |
| [sky.py](controls/sky.py) | Rational reconstruction and quartic obstruction |
| [frame.py](controls/frame.py) | 625 rational pairs and the single-sample rotation test |
| [waves.py](controls/waves.py) | Five finite differences for the Rosen trace, absolute tolerance $2\times10^{-6}$ |
| [windows.py](controls/windows.py) | Midpoint integration for nine cycle counts at five phases, absolute tolerance $4\times10^{-10}$ |

