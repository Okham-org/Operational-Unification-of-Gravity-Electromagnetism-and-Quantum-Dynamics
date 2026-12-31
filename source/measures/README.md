# Inferring fluid profiles, clock periods and coupling ratios

This folder is self-contained apart from the dependencies below. It contains five Lean modules with **40 named theorems**, including auxiliary steps. All simulations are synthetic. The results are conditional on specified field equations and preparations. They do not determine the laws or numerical constants of our universe from the three operational axioms.

## Which files answer each question?

| Question | Lean module | Count | Main declarations |
|---|---|---:|---|
| Can a curvature ratio select an equation of state? | [LinearFluidInvariant.lean](LinearFluidInvariant.lean) | 4 | `fixedShape`, `identifyRadiation` |
| What if the fluid is known to be radiation? | [RadiationInvariant.lean](RadiationInvariant.lean) | 4 | `forced`, `dissipation` |
| What can a single local measurement reconstruct? | [Radial.lean](Radial.lean) | 20 | `clock`, `branch`, `recover`, `twoRadii`, `decay`, `barrier` |
| How far apart are consecutive visibility zeros? | [ClockSpacing.lean](ClockSpacing.lean) | 6 | `zeros_after`, `next_zero`, `measured_gap`, `ratio` |
| What can be inferred from the shape of the quantum state trajectory? | [StateShape.lean](StateShape.lean) | 6 | `measured`, `forecast`, `dimensionless`, `reconstruction` |

[roots.tsv](roots.tsv) lists qualified names, files and one-based source lines. [proofs.txt](proofs.txt) adds source hashes, the axiom reports and the kernel verdict. [replay.txt](replay.txt) records the simulations, symbolic calculations and formal replay. [clock.log](clock.log) records the earlier separate check of two declarations in the spacing module.

## Reproduce the checks

Run these commands in this folder with assertions enabled. Use a clean extraction. The manifest covers every regular file at this level except itself. The verifier builds in a temporary directory.

| Command | Checks |
|---|---|
| `python3 -B verify.py --records-only` | SHA-256 manifest, source index, archived proof reports and both numerical programs using the Python standard library |
| `python3 -B verify.py --records-only --symbolic` | The same checks plus both symbolic metric calculations |
| `python3 -B verify.py` | Standard-library checks, Lean compilation, dependency reports, proof export and default kernel replay |
| `python3 -B verify.py --symbolic` | All checks |

The reference symbolic runs used Python 3.12 and SymPy 1.13.1. The archived outputs are compared verbatim. Version-dependent expression printing or floating-point formatting can therefore cause a discrepancy. The two numerical programs also run with Python 3.14. For a separate direct run, use `python3 -B` followed by the script name in the sections below.

The formal check uses Linux and Lean 4.38.0-rc2 with matching prebuilt Mathlib at commit `3b556f815b813d7d43e156c4ffc2c07abb413ce0`. Supply absolute library paths in `LEAN_PATH` for Mathlib and its dependencies. The executables `lean`, `leanexport` and `leanchecker` must be from this toolchain and on `PATH`. Allow a stack hard limit of at least 400000 KiB or unlimited. No other modules from this article are needed. The scripts do not install dependencies.

[verify.py](verify.py) compiles the five files with warnings treated as errors and checks each named declaration using `#print axioms`. It exports the 40 proof bodies and dependencies, checks every named body is present, and submits the export to `leanchecker --from-export`. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The last success line begins with `PASS measures default Lean kernel replay of 40 bodies`.

## From curvature to a clock comparison

Write $K=R_{abcd}R^{abcd}$, $J=R_{ab}R^{ab}$ and $I=K/J$. Here $u=2m/r$ and $v=8\pi r^2\rho$. The input is static spherical Einstein gravity with zero cosmological constant, areal radius $r>0$, $G=c=1$, positive lapse, $u<1$ and a perfect fluid in equilibrium with $p=w\rho$, $w>0$ constant and $\rho>0$. The radial variable in the formal flow is $\log(r/r_0)$.

1. [linear_metric.py](linear_metric.py) computes the connection, 256 Riemann components and contractions in a spherical chart away from the polar axis. It supplies the mass, lapse and equilibrium equations to reduce derivatives. It checks the reduced density equation and
   $I=[3+3w^2+2w-8u/v+12(u/v)^2]/(1+3w^2)$.
   See [linear_metric.log](linear_metric.log).
2. In `LinearFluidInvariant` the reduced equations and the formula for $I$ are inputs. Constancy in a neighbourhood forces $u=v=4w/(1+6w+w^2)$. If $I=6$ there, the equations force $w=1/3$, $u=v=3/7$ and $d\log N/d\log r=1/2$. This identifies a pressure law within the chosen family. The microscopic composition remains undetermined.
3. [curvature.py](curvature.py) repeats the contraction for radiation, checks $I=2+(3u/v-1)^2$, the fixed point, a Lyapunov derivative and the radial linearization. [curvature.txt](curvature.txt) includes the one-point control $u=v=1/4$. It has $I=6$ but $dv/d\log r=5/18$. A single measurement is insufficient. `RadiationInvariant.Q` denotes the ratio $I$, whereas the physical quantities $Q_1,Q_2$ in `Radial.clock` denote the individual Ricci contractions $J_1,J_2$.
4. Integration on an interval gives $N(br)/N(r)=\sqrt b$ when both radii lie inside it. The ideal balanced two-level experiment then has visibility $|\cos((aT+\delta)/2)|$ with $a=\omega(\sqrt b-1)>0$. `ClockSpacing` takes this form as input. For each fixed phase offset, the gap between consecutive zeros is $2\pi/a$. With the same $\omega>0$, the gap at $b=4$ is twice the gap at $b=9$. Neither finite experimental sampling nor the full chain from geometry to preparation is formalized.

## What changes with the boundary data?

For radiation, $J$ is proportional to $\rho^2$ and $\rho N^4$ is constant. Thus $(N_B/N_A)^8=J_A/J_B$. To test this prediction, estimate curvature independently of the clock comparison.

A local inverse problem uses squared proper acceleration $A$, $B=\sqrt{3J}/2$ and $D=3u/v$. For a regular centre and density nonincreasing outwards, the enclosed mean density is at least the local density, so $D\ge1$ and $D=1+\sqrt{I-2}$. The radial equation gives $r^2=36A/[12ADB+(D+1)^2B^2]$. With unknown interior data, the sign branch matters. `Radial.twoRadii` gives two distinct solutions for $r^2$ at the same $A,J,K$.

[check_radial.py](check_radial.py) repeats the nine outward integrations and five surface calculations in [radial.txt](radial.txt), comparing two step sizes. The first runs use three initial data sets for each $w$ in $\{1/3,1/2,1\}$. The finite surfaces use a different fluid with $N(3p-\rho)=C<0$, positive surface density $\rho_s$ and $p=(\rho-\rho_s^{3/4}\rho^{1/4})/3$. They start close to a regular centre using a series expansion. They do not describe pure radiation. The Lean results establish a derivative for the radial Lyapunov function, its sign and a differential bound for the surface problem. Global convergence, existence of a regular centre, matching to an exterior and stability in physical time are outside the formal check.

## Coupling measurement from state and field curves

Use the normalized reduced model with the equatorial Bloch state $(u,v,z)=(0,1,0)$ and homogeneous scale $r=1$ initially. In this calculation $r$ denotes a scale factor and $p=x'(0)$ is a mode velocity. With $x(0)=a$, $y(0)=0$, $y'(0)=a\Omega$, and $mga\Omega\ne0$, let $u=U(z)$ locally and $D=U''(0)/U'(0)$. For $p=0$, the local Bloch equations predict $D=(dr/dz)_0$. The field directions are $\beta=y/x$ and $\epsilon=x'/y'$. With $A=(du/d\beta)_0$ and $C=-(d\epsilon/d\beta)_0$, the prepared Maxwell derivatives and Einstein constraint give

$$
\frac{\kappa m^2}{g^2}=\frac{(AD)^2}{2(1+C)}.
$$

`StateShape.reconstruction` assumes differentiable local charts and the specified initial data. This formula infers a combination within the reduced action. It leaves the individual constants free.

[check_state.py](check_state.py) integrates synthetic trajectories with fourth-order Runge–Kutta and 64-digit decimal arithmetic. It fits local quadratics to the initial sample and samples at $h$ and $2h$, for five windows from $2^{-10}/\Omega$ to $2^{-34}/\Omega$. The estimator uses $u,z,\beta,\epsilon$. The separate scale output tests the prediction. [state.json](state.json) contains three $p=0$ preparations, including both signs of the initial scale velocity, and a $p=0.7$ control. At the smallest window the three relative errors in the coupling ratio are below $5.7\times10^{-9}$. The control gives a slope difference near $-0.05$, as predicted by $-p/(2ga^2)$. The first run also checks a change of scale by a factor of four. These noise-free calculations do not estimate experimental precision.
