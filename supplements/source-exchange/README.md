# Can energy exchange force a common gravitational response?

**Local research supplement** to *On the Relational Foundations of Physical Reality*, [study 0.25](https://github.com/Okham-org/Operational-Unification-of-Gravity-Electromagnetism-and-Quantum-Dynamics/tree/33197a844e3ac3b5396402f28a14b8fa36b780a7) and the [three-route analysis](https://github.com/Okham-org/Operational-Unification-of-Gravity-Electromagnetism-and-Quantum-Dynamics/commit/a7a1aac888575363de96b0d420c0099e66c175d8). The conclusions below concern the mathematical models. All numerical inputs are synthetic.

## Abstract

Can the interferometric field reading predict the response of a separate gravitating source? We show why ordinary composition leaves two choices open. It permits an isolated receiver and it permits energy transfers that violate a proposed weighted balance. We obtain a weighted conservation equation from the propagation of cosmological constraints. We then construct an independent route through local radiation and absorption. An isotropic calibration fixes the response to a directed beam under a common positive, symmetric, additive rule for mixtures. For an incoming spherical pulse a free mass history must then follow the field coefficient. A supported shell that absorbs the same pulse must follow its own coefficient. Any positive net input forces equality. A differentiable example connects two static measurements. The transfer of expansion work into incident radiation, the local response law and the junction physics are additional inputs. The absolute scale remains free.

**Reading guide** — [what ordinary composition allows](#1-the-two-missing-statements), [the general proof](Joined.lean#L19), [an explicit realization](Joined.lean#L114), [losses](Leakage.lean#L46), [reproduction](#7-reproduction).

## 1. The two missing statements

Write $p=G_\Phi/c^4$ for the field estimate, $b$ for a possible intermediate weight and $k$ for the receiver's response in length per energy. In the previous field solution the initial exchange per unit internal coordinate is $(-W,W,0)$ with $W>0$. A second exchange $(x,y,z)$ must have $z\ne0$ to probe the receiver. The desired constraints are

$$
\begin{aligned}
x+y+z &= 0,\\
(b-p)W &= 0,\\
p x+b y+k z &= 0.
\end{aligned}
$$

The last two equations give $b=p$ and $(k-p)z=0$. Where do these constraints come from?

[The formal operational laws](prior/Modelos.lean#L32) connect observations, conserved positive energy, its partition and the distinguishing records. [CompositionLimits](CompositionLimits.lean) preserves them under a parallel product, with rebracketing and reversible moves. Two independent unit accounts allow two assignments of their ports. The same operations can leave the receiver isolated or generate the entire zero-sum plane through $(-1,1,0)$ and $(0,-1,1)$. Positive transport plans exist. With $p=1,k=2$, the two weighted residuals are $b-1$ and $2-b$. Their absolute values sum to at least one for **every** $b$. The coefficients are also allowed in separately prepared field and shell trials. This is a countermodel to a deduction from those operational and composition rules alone. It leaves stronger physical composition rules open.

## 2. A weighted balance from evolving geometry

Let $a>0$ denote the scale factor, $v=a'$ and $g$ a fixed linear weighting of conformal densities and pressures. Suppose the temporal equation holds in a neighbourhood and the spatial equation holds at the event,

$$
3v^2=g(\rho)+B,\qquad v^2-2av'=g(P)+C .
$$

Differentiating the first equation and using the second gives

$$
g\left(\rho'-\frac{v}{a}(\rho-3P)\right)=\frac{v}{a}(B-3C)-B'.
$$

[GeometricBalance](GeometricBalance.lean#L36) proves the identity including $v=0$. The residual divided by $a^4$ gives the usual physical continuity residual in this parameter. An absent or separately conserved extra contribution makes the right side vanish. A time-dependent weighting would require another derivative term. Two endpoint fits alone can miss an interior violation. Choosing an arbitrary compatible history can also hide the desired balance inside the choice of history. This argument uses a specific cosmological evolution law. It does not place the separate spherical source in the homogeneous cosmology. For the broader constraint propagation problem see [York](https://arxiv.org/abs/gr-qc/9807062).

## 3. Where a second exchange could come from

Let $U_\gamma,U_s$ be the conformal energies in the field and spin sectors of the existing solution. Normalize the comoving factor $V>0$ consistently across preparations. The proper energy of the cell and its loss obey

$$
U_{\rm cell}=\frac{V(U_\gamma+U_s)}{a},\qquad
Z(t)=U_{\rm cell}(0)-U_{\rm cell}(t),\qquad
Z'=P_{\rm phys}(Va^3)'.
$$

At the normalized initial event $a=1$, $a'=L>0$, the field equations give $Z'(0)=VL U_\gamma(0)>0$. Hence $Z(t)>0$ for all sufficiently small positive steps. [ComovingSource](ComovingSource.lean#L60) proves this directly for the earlier field trajectory. Its [volume control](ComovingSource.lean#L230) gives three distinct initial rates. Conformal energy has rate zero, the density times the fixed factor $V$ has rate $-4Z'(0)$, and the proper cell energy has rate $-Z'(0)$. See also the [FRW continuity equation in Akbar and Cai](https://arxiv.org/pdf/hep-th/0609128#page=7).

**Physical interface.** We posit a converter that delivers this amount as incident energy $E_\infty=Z(t)$ in the receiver's distant normalization. The expansion calculation provides a work budget. It does not specify a collector, collimate radiation, or join the two space-times. A comoving coordinate $t$ and an advanced length $v$ label different preparations. Only the net energy is identified. If a fraction is lost, the source entry and the missing channel must be kept separate.

## 4. Transfer from an isotropic calibration to a directed pulse

At the initial event the twelve-sector source has density $D>0$ and pressure $D/3$. The [existing field calibration](prior/FieldBridge.lean) gives $3L^2/(8\pi c^2)=pD$. This step already uses the field equations and normalization. We ask how far one calibration can reach.

In a local orthonormal frame set $B(n,x)=x(1,n)\otimes(1,n)$ for a unit spatial covector $n$. The symmetric tensor identity

$$
\sum_{j=1}^3 \left[B(e_j,D/6)+B(-e_j,D/6)\right]
= \operatorname{diag}(D,D/3,D/3,D/3)
$$

follows by cancellation of the fluxes. [AnyDirection](AnyDirection.lean) also proves a twelve-term average for **any** starting direction using even sign changes and cyclic permutations. Repetition is allowed. Only the stress tensor is matched. Higher angular moments can distinguish the distributions. For the mathematical context see [Delsarte, Goethals and Seidel, example 5.15](https://www.math.unipd.it/~alvise/PHD_2024/LEZIONI/SPHERE/PDF_SPHERE/DELSARTE%20Spherical%20codes%20and%20designs.pdf#page=13).

The new physical assumption is a common scalar response $H(T)$ for the local reading $G_{\hat 0\hat 0}/(8\pi)$ in these preparations. It depends only on the local stress tensor in the selected frame. Assume additivity on positive radiation mixtures at a fixed event, equal readings for the six axial directions and nonnegativity on the reference ray. Calibrate $H$ only on the isotropic tensor above. Then [RadiationMix.directed](RadiationMix.lean#L75) gives

$$
H(B(e_1,x))=p x,\qquad x\ge0.
$$

The reference axis is radial at the receiver. The [oblique result](PulseBridge.lean#L14) uses the finite rotation symmetries on all directions. Neither proof superposes metrics. [BeamScale](BeamScale.lean#L84) derives proportionality even from addition on a finite interval with a lower bound. It also constructs an unrestricted additive function vanishing at $1$ and nonzero at $\sqrt2$. Regularity matters.

**Why mixing matters.** For positive energy density the alternative

$$
H_\alpha(T)=pT_{00}+\alpha\frac{T_{01}^2+T_{02}^2+T_{03}^2}{T_{00}},\qquad \alpha>0
$$

matches the isotropic calibration, respects spatial rotations and is additive along one ray. Its beam slope is $p+\alpha$. The sum of responses of opposite rays of individual density $x$ exceeds their joint response by $2\alpha x$. [The checked example](RadiationMix.lean#L103) isolates the assumption that fails. It is a scalar response example in one frame. A covariant theory with such a response would require further work.

## 5. What forces the two coefficients to agree?

### Identification with free histories

Choose the incoming Vaidya metric outside a spherical shell of fixed areal radius $R$, with flat interior. Use $M$ in length units, advanced length $v$, and $P=E'(v)\ge0$ for the incoming energy per advanced length in the distant normalization. In this section $P$ denotes an input rate. The tangential surface pressure is $\Pi$.

$$
ds^2=-\left(1-\frac{2M(v)}r\right)dv^2+2\,dv\,dr+r^2 d\Omega^2,\qquad
T_{vv}=\frac{P}{4\pi r^2}.
$$

The null dust is an idealized source. [Incoming](Incoming.lean) computes the connection and the Ricci and Einstein components on the regular chart. Only $G_{vv}=2M'/r^2$ can be nonzero. The formal calculation uses coordinate derivative contractions and explicitly computed Christoffel symbols checked against the metric. See [Bičák and Hájíček, §2](https://arxiv.org/pdf/gr-qc/0308013#page=3).

At the outside limit put $N^2=1-2M/R>0$. The shell frame has $dv(u)=dv(n)=1/N$ for its unit velocity and outward normal. There are two ways to constrain a single mass history.

| Input | Consequence |
|---|---|
| Local curvature reading equals the calibrated response to $x=P/(4\pi R^2N^2)$ | $M'=pP$ |
| Junction density $\sigma=(1-N)/(4\pi kR)$ and complete absorption $\sigma'/N=P/(4\pi R^2N^2)$ | $M'=kP$ |

[ReceivingShell](ReceivingShell.lean) specifies the mixed Israel junction equations and proves the absorption implication without the exterior field equation. The regular exterior calculation is one-sided at the layer. The surface stress is treated separately. The junction equations, fixed support, empty interior, shared flux normalization and complete absorption are physical inputs. For conventions compare [Lobo and Crawford, equations 9–10](https://arxiv.org/pdf/gr-qc/0507063#page=5).

[Joined.arbitrary_profile](Joined.lean#L19) begins with independent continuous histories $M,E$, differentiable in the interior, and $E(T)-E(0)=E_\infty>0$. The mean value theorem gives an event with positive input. Comparing the two rates there and applying the theorem again to $M-kE$ yields

$$
\boxed{p=k,\qquad M(T)-M(0)=kE_\infty.}
$$

The mass profile and equality are outputs. The metric family and both local laws are inputs. Given the earlier matched source model with surface cost contrast $C(a,b)$ and fixed clock radius $A$, this implies

$$
\boxed{
\frac{G_\Phi}{c^4}
=-\frac{R\,C(a,b)}{ab}
=\frac{A(\zeta_2-\zeta_1)}{E_\infty}
},\qquad
\zeta_{2,\mathrm{pred}}=\zeta_1+\frac{pE_\infty}{A}.
$$

The connection to the surface preparation can be seen by substitution. The proper load is $q=4\pi R^2\sigma=R(1-N)/k$. Squaring $N=1-kq/R$ in $N^2=1-2M/R$ gives $M/k=U(q)=q-kq^2/(2R)$. Hence $C(a,b)=U(a+b)-U(a)-U(b)+U(0)=-kab/R$. This uses the same fixed radius, normalization and branch throughout the load test. See [the static inverse](prior/MatchedSource.lean#L47) and [the shell energy](prior/ClockSelection.lean#L74).

The pair and clock expressions share the static matching assumptions. These are linked consequences of one model. Counting them as three independent experimental confirmations would overstate the evidence.

### Existence, support and the second exchange

To test consistency, choose the cumulative pulse $E(v)=E_\infty(3u^2-2u^3)$ with $u$ equal to $v/T$ clipped to $[0,1]$. Here we **choose** $M=\mu+kE$ and test which $k$ fits the calibrated reading. The exterior and absorber can consistently use any admissible $k$ before the common reading is imposed. The two static regions have zero flux. [StaticEnds](StaticEnds.lean) proves that the first derivative of the mass is continuous across both joins. We claim no second derivative at those joins.

For $M'\ge0$ the junction law gives

$$
4\pi k R\Pi=\frac{(1-N)^2}{4N}+\frac{M'}{2N^3},\qquad
|\Pi|\le\sigma\ \Longleftrightarrow\
M'\le \frac{N^2(1-N)(5N-1)}2 .
$$

Positive input with a strict margin is possible for $1/5<N<1$. The static limiting compactness is $M/R=12/25$, consistent with the thin-shell bound in [Cabrera Palmer and Marolf, §III](https://arxiv.org/abs/gr-qc/0211045). If $0<\mu<M(T)<12R/25$, set $N_1=N(0)$ and $N_2=N(T)$. [ShellWindow](ShellWindow.lean) gives a uniform sufficient cap $\delta_*=N_2^2(1-N_1)(5N_2-1)/2>0$. Since $\max M'=3kE_\infty/(2T)$, all $T\ge3kE_\infty/(2\delta_*)$ meet the bound. This establishes compatible surface stresses throughout the pulse. Material stability and an equation of state remain open.

[Joined.combined](Joined.lean#L94) proves equivalence between the local reading over the pulse, $p=k$, agreement of the matched estimates, a unique compatible $G$ for this trial, and existence of a positive middle weight satisfying both balances. [Joined.source](Joined.lean#L114) sets $k=p$ to exhibit such a trial for every sufficiently short positive cell release under the ideal interface. The source entry is then $z=Z(t)>0$, independent in direction from the field-spin exchange. [Joined.free_scale](Joined.lean#L134) supplies expanding examples for **every** $G>0$ at fixed $c,\hbar,\varepsilon_0$, changing the field preparation. Uniqueness for a fixed trial leaves the absolute scale between trials open.

## 6. What could distinguish the assumptions?

**Mix beams before comparing gravity.** Measure individual and combined responses of opposite rays at matched local energy. The proposed additive rule predicts zero gap. The scalar countermodel predicts $2\alpha x$. The instrument must distinguish an actual change in local flux from an effect of mixing. A feasible implementation and independent measurement of the curvature response are open.

**Quantify precision.** Suppose each required addition of two radiation tensors has defect at most $\delta$, each axial symmetry error at density $D/6$ is at most $\tau$, and the isotropic calibration error is at most $\gamma$. Let $\epsilon$ bound addition errors along a ray over a finite window containing $x$ and $D/6$, with the response bounded below there. Let $\eta_H$ bound the discrepancy between $kx$ and the local response. [Precision.diagnostic](Precision.lean#L40) gives the deterministic bound

$$
 |k-p|xD \le
 \eta_H D +12\epsilon\max(x,D/6)+(5\delta+6\tau+\gamma)x .
$$

The first term makes vanishing input uninformative. The five additions and six direction comparisons account for the last term. The bounds require experimental justification.

**Measure received energy separately.** Let $\eta\in(0,1]$ be the fraction delivered, with no other contribution from the lost channel to the clock scans. Dividing by the emitted energy gives $K_{\rm clock,sent}=\eta k$. [Leakage](Leakage.lean) proves that the scans alone identify only the product. For independent bounds $\eta\in[a,b]$ with $a>0$ and $K_{\rm clock,sent}/p\in[u,v]$, positive compatible ratios $k/p$ lie in $[u/b,v/a]$. This projection is sharp subject to geometric admissibility. A separately calibrated pair experiment can distinguish the alternatives.

Synthetic control with $p=1$, $\mu=1$, emitted energy 1, radii $(R,A,B)=(8,10,20)$ and normalized duration 128. The spacing uses the same normalized scan convention as the earlier supplement.

| True $k$ | Fraction delivered | Pair | Clock using sent energy | Clock using received energy | Final spacing |
|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 | 1 | 6.464102 |
| 2 | 1 | 2 | 2 | 2 | 3.097168 |
| 2 | 0.5 | 2 | 1 | 2 | 6.464102 |

Both clock scans coincide between the first and last rows. The pair readings and local curvature checks separate them. The last two rows satisfy the chosen receiver dynamics and violate the common field reading. These controls illustrate identifiability. They provide no measured precision for a physical apparatus.

## 7. Reproduction

The 87 modules under [prior](prior) are byte-identical to the Lean sources of the earlier public supplement (archive SHA-256 `d7b0590f2d0f6fb3f1f53f7579f871a6339b86e90e8cf03dc87e02d291c7492a`). Its two source directories have been combined without changing module paths. See the [original license](LICENSE-v0.5). The new modules are at the top level. Use Python 3.10 or later, [Lean 4.38.0-rc2](lean-toolchain), and compiled [Mathlib and dependencies](dependencies.json) at the listed revisions. Set LEAN to the Lean executable or put lean on PATH. Set LEAN_PATH to the colon-separated absolute dependency build directories. Run from this directory.

~~~sh
sha256sum --quiet -c SHA256SUMS
python3 -I -B check.py
python3 -I -B verify.py
~~~

Compare [controls](controls.txt) and the [formal certificate report](verification.txt). The clean run rebuilt 101 modules from source in a temporary directory, imported all 14 new modules together and audited all 135 new theorems. It permits propext, Classical.choice and Quot.sound. Physical assumptions appear in the definitions and hypotheses. Verification of implications does not establish empirical premises.

OKHAM provided bounded integer rearrangements for selected balances. Lean verified successful steps. Some searches reached limits, which leave those searches inconclusive. Codex and its parallel agents developed the real-valued proofs, counterexamples and model checks separately. The public mathematical inputs suffice for reproduction. No access to private services is needed.
