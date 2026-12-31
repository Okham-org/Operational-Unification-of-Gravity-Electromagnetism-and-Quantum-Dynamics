# When must three gravitational estimates agree?

Research supplement to Alejandro Teixeira Muñoz, *On the Relational Foundations of Physical Reality*, [public study 0.25](https://github.com/Okham-org/Operational-Unification-of-Gravity-Electromagnetism-and-Quantum-Dynamics/tree/33197a844e3ac3b5396402f28a14b8fa36b780a7). Public research supplement. This work has not been peer reviewed. Sections below refer to that study.

## Abstract

The three operational requirements of §2 permit both agreement and disagreement between a calibrated expanding field and a static source. We construct two preparations with the same local field solution, first scan, radii, frequencies, charge and net transfer. Only one admits a common coupling. The first data give the same field prediction in both cases. The simulated second clock spacing distinguishes the two static responses. We then extend the two-sector argument of §17.10.2 to any finite number of linearly weighted sectors and prove an exact criterion for when a family of exchanges forces agreement. The criterion requires a further, weighted conservation equation. We locate one exchange in the field dynamics, distinguish comoving energy from physical density, and isolate the missing connection to the static source. The calculations use synthetic inputs. Whether a physical system supplies this connection is open.

**Read first** — [two complete trials](ThreeRoutes.lean#L145), [the exchange criterion](ExchangeSpan.lean#L143), [the field calculation](FieldTransfer.lean#L42), [numerical controls](controls.txt), [Lean audit](verification.txt).

## 1. What the three experiments measure

Use $K=G/c^4$ throughout. All three entries have units of length per energy. Put $E=\Delta E_\infty>0$, $A=r_A$, $B=r_B$ and $R=R_s$.

$$
\begin{aligned}
p=K_\Phi &=\frac{\chi\ell^2}{8\pi\varepsilon_0 c^2}
 \frac{\|\vec\Phi_1-\vec\Phi_0\|^2}{\|\vec\Phi_0\|^4},\\
k=K_{\rm pair} &=-R\frac{U(a+b)-U(a)-U(b)+U(0)}{ab},\\
K_{\rm clock}&=\frac{A(\zeta_2-\zeta_1)}{E}.
\end{aligned}
$$

The first line uses adjacent flux strips and spin dynamics, including the source normalization in §17.36. The second measures the change in the cost of loading a second packet. The third uses two clock scans. The initial geometric length is $\mu=A\zeta_1$. Under the surface response, exterior matching and net energy identification of §19.3.4, $\Delta\mu=kE$. Consequently $K_{\rm pair}=K_{\rm clock}$ by [the matched-source calculation](prior/PlateSource.lean). These two readings share physical assumptions. Their equality alone supplies no independent evidence for $p=k$.

A common $G$ predicts $\zeta_{2,\rm pred}=\zeta_1+pE/A$ before inspecting the second scan. Under [the joint protocol](prior/JointProtocol.lean), agreement identifies a unique common $G$. A value can be unique **if** it exists while the same prior data still permit a different static response.

## 2. Two admissible outcomes with the same first scan

**Inputs.** We use the original [operational laws](prior/Modelos.lean#L29) for anchoring, conservation and recorded change. They express the stated operational implications of the three axioms. The field equations, clock response, source work, boundary conditions and energy identifications enter separately. In particular we have yet to supply a single action for both preparations.

**Construction.** [FieldExistence](FieldExistence.lean) uses local ODE existence for the nine coordinates of the homogeneous field model, then applies the twelve-sector tensor condition. For any positive $c,\hbar,\varepsilon_0,G_*$, the construction chooses $\kappa=8\pi G_*\varepsilon_0/c^2$, initial expansion $L=\sqrt{4\kappa}$ and a half-turn mode. Its field, flux and Ricci estimates all yield $G_*$. Varying $G_*$ changes the model inputs. This is an existence result, with no numerical determination of Newton's constant.

Now **fix the entire field solution**. For a proposed $k>0$, choose $\mu_2=\mu+kE$ with $25\mu_2<12R$ and $R<A<B$. The shell has

$$
U(q)=q-\frac{kq^2}{2R},\quad N(q)=1-\frac{kq}{R},\quad
q(m)=\frac{R}{k}\left(1-\sqrt{1-2m/R}\right).
$$

[MatchedSource](MatchedSource.lean) verifies $U'=N>0$, independence of the pair interaction from the background over the loading interval, both endpoints, admissible packets and the transferred energy. With the additional static junction stresses for an uncharged shell with flat interior, the bound on pressure relative to surface density gives $25m\le12R$. See [Horvat and Ilijić](https://arxiv.org/abs/0707.1636) and [the precise algebraic test](MatchedSource.lean#L159). We use strict slack. Dynamical stability and an actual path of the supported shell remain separate problems.

**Result.** [ThreeRoutes.alternative](ThreeRoutes.lean#L169) gives a different admissible $k=p/2$ whenever $k=p$ is allowed. [ThreeRoutes.witness](ThreeRoutes.lean#L179) constructs a concrete pair with $p=1$ and $k=1,2$ in normalized units. Both preparations have $\mu=E=1$, $R=8$, $A=10$, $B=20$ and predicted final compactness $0.2$. The period count is $P=\omega\,\Delta t/(2\pi)$ for the consecutive-zero spacing. At $B=2A$, $P(\zeta)=[\sqrt{(1-\zeta)/(1-2\zeta)}-1]^{-1}$.

| Synthetic response | $K_\Phi$ | $K_{\rm pair}$ | $K_{\rm clock}$ | First spacing | Forecast spacing | Second spacing | Final compactness |
|---|---:|---:|---:|---:|---:|---:|---:|
| Common | 1 | 1 | 1 | 16.485281 | 6.464102 | 6.464102 | 0.2 |
| Different | 1 | 2 | 2 | 16.485281 | 6.464102 | 3.097168 | 0.3 |

The local loads, calibration packets, source law and second scan can differ. The coefficient is chosen to construct each consistent example. Recovering it checks consistency. For a fixed design, once the second scan and energy are fixed, [distinguish](ThreeRoutes.lean#L124) forbids two different static slopes.

**One operational account.** [SharedBudget](SharedBudget.lean) gives two portions $x,y\ge0$, with $x+y\le E$, and memory $(\mu+px+ky)/A$. The source retains $E-x-y$. Every transfer is reversible in this account. Both pure endpoints register a change, and [anchored](ThreeRoutes.lean#L99) identifies their readings with the actual field forecast and reconstructed static compactness. Independence of the partition at fixed total is equivalent to $p=k$ in this family. Postulating it would put the desired result into the assumptions. The intermediate mixtures here have a mathematical definition and still need a physical realization.

## 3. The missing exchange

Let $S$ contain the signed exchange vectors across finitely many sectors, with all entries expressed in common units. A vector can represent one component of an exchange current. Include every participating sector. Suppose each $v\in S$ satisfies

$$
\underbrace{\sum_i v_i=0}_{\text{ordinary balance}},\qquad
\underbrace{\sum_i g_i v_i=0}_{\text{additional weighted balance}}.
$$

The weights are positive constants. The second equation needs an independent physical justification, such as a divergence-free weighted source in the specified metric theory. In §17.10.2 the contracted Bianchi relation with the Einstein coefficient and a fixed stress decomposition provides a two-sector example. Identifying the weights with our two finite-scale estimates also requires a common normalization across preparations.

**Necessary and sufficient within this linear class.** For any design where $p$ itself is an allowed shell response, fix $g_i=p$, use $k=g_j$ and require a matched shell. Then

$$
\boxed{\text{Every admissible choice gives three-way agreement}
\iff e_i-e_j\in\operatorname{span}_{\mathbb R} S.}
$$

The $e_i$ are sector basis vectors. If a combination isolates an exchange from $j$ to $i$, applying the weighted balance gives $g_i-g_j=0$. Conversely, if the direction is absent, a separating linear functional distinguishes the two sectors. Adding a multiple of the conserved total makes all coefficients positive. We can orient and rescale it to keep $g_i=p$ while making $0<g_j<p$, which keeps the shell within its support bound. [ExchangeSpan](ExchangeSpan.lean) connects this construction to actual trial records. Particular weights can still agree accidentally. Any positive common strength satisfies the two homogeneous balances, so they cannot set the numerical scale.

The underlying row-space criterion is standard linear algebra. [Inverse problems](InverseProblems.md) gives the link to estimable contrasts and a three-sector example. If $e_i-e_j=\sum_t a_t v_t$ with exact rows and $|g\cdot v_t|\le\epsilon_t$, then $|g_i-g_j|\le\sum_t |a_t|\epsilon_t$. Nearly dependent measurements can amplify errors.

### Which direction do the field equations already supply?

At the initial event and per unit of the coordinate $y$ used by the field model, [FieldTransfer.exchange](FieldTransfer.lean#L42) gives the two comoving energy slopes per sector

$$
\left(\frac{d\mathcal E_{\rm em}}{dy},\frac{d\mathcal E_{\rm spin}}{dy}\right)_0=(-W,W),\qquad W=\varepsilon g_{\rm spin}>0 .
$$

This uses the field equations, their tensor condition, the initial data and the split that assigns interaction energy to the spin sector. Here $g_{\rm spin}$ is the field model's spin coupling. It differs in meaning from the gravitational weights $g_i$. **Expansion matters.** For physical densities $\rho=\mathcal E/r^4$, $r(0)=1$, $r'(0)=L$ and $y'(0)=Q$, [the corresponding slopes](FieldTransfer.lean#L56) are

$$
\left(-W-\frac{4L}{Q}\mathcal E_{\rm em}(0),\ W\right).
$$

The spin energy vanishes initially. The expansion term in the electromagnetic density must be accounted for before interpreting a balance. No transfer to the static source occurs in this calculation.

In the proposed three-sector extension, assign weights $(p,b,k)$ to the mode, spin and static source. The first row $(-W,W,0)$ fixes $b=p$ **if** its weighted sum vanishes. For a second closed row $(x,y,z)$ with $x+y+z=0$, the residual becomes

$$
px+by+kz=(k-p)z\quad\text{when } b=p.
$$

Thus any independently justified second weighted balance with $z\ne0$ suffices. If $z=0$, the two rows cannot compare the source. [FieldTransfer.rigidity](FieldTransfer.lean#L108) proves the equivalence to existence of a unique common $G$ in the prepared trial. [FieldTransfer.bound](FieldTransfer.lean#L121) gives $|k-p|\le(\eta+|y|\delta/W)/|z|$ when the two absolute weighted residuals are bounded by $\delta,\eta$ and the transfer entries are exact.

**Open physical step.** The static source is a separate experiment. We have not constructed a joint evolution producing this second row, or derived its weighted balance from §2. Assigning the row by identifying the comoving derivative with the static energy at infinity would require a conversion law. Inferring the weighted balance from the desired equality would be circular.

## 4. Two checks that can expose a false agreement

**Mixed loads.** Suppose a single apparatus can realize $W_m(x,y)=a x^2+2bxy+d y^2+ux+vy+w$ over a tested window. Put $D(t)=W_m(t+h,t)-W_m(t,t+h)$. Then

$$
D(t)-D(s)=2h(t-s)(a-d).
$$

The cross term and fixed affine background cancel. For $h(t-s)\ne0$ this four-reading test isolates the two diagonal coefficients even on positive inputs. It tests agreement if $p=\alpha a$, $k=\alpha d$ for an independently established $\alpha\ne0$. At most $\epsilon$ error per reading and an observed absolute contrast bounded by $\delta$ give $|p-k|\le |\alpha|(\delta+4\epsilon)/(2|h||t-s|)$. [FourReadings](FourReadings.lean) also gives a cubic false positive that fails on a different pair of backgrounds. The stronger requirement that the entire quadratic part depend only on $x+y$ would need $a=b=d$. See [CommonWork](CommonWork.lean). The laboratory implementation remains open.

**Boundary geometry.** In a round static vacuum exterior, obtain the trace mean curvature $H$ independently from an outward proper-distance area gradient. A fixed surface radius gives $K_H=-R^3\Delta(H^2)/(8E)$. [BoundaryTest](BoundaryTest.lean) shows why changes alone miss a constant bias in squared clock rate. Computing $H$ from the same clock reading would remove the independent check. This surface quantity differs from the spacetime Riemann tensor.

## 5. Comparisons and open questions

The 31 entries below are a targeted survey of results, open problems and observational checks. They do not represent 31 independent tests of the model. The papers and preprints are cited at each comparison. The proved statements in this package concern our model and its diagnostics.

| Study | Entries | Most useful distinction |
|---|---:|---|
| [Exchange and composition](CompositionProblems.md) | 9 | Jensen rigidity on the full line, finite-window drift, polarization, reciprocity, third-order interference and Banach–Mazur symmetry |
| [Geometry and boundary data](GeometryProblems.md) | 8 | Bartnik extension, Michel rigidity, stellar inversion and which data determine an exterior |
| [Gravitation and experiments](GravityProblems.md) | 9 | Free fall, redshift, spin-two universality and differences between cosmological and local couplings |
| [Linear and nonlinear inverse problems](InverseProblems.md) | 5 | Estimability, resistor networks, tomography, global rigidity and the local Calderón problem |

The next discriminating calculation is to derive a response map for a shared preparation that exchanges energy with the static source, includes support and boundary work and predicts the second scan without using it to calibrate any coefficient. A successful construction would still need an independent experimental comparison.

## Reproduction and attribution

The [input inventory](sources.tsv) records hashes for 75 unchanged Lean files from the public 0.25 source tree (BASE) and three from the associated equation plate v5 (BOARD). The flat local module layout preserves the imports. The project versions are in [lean-toolchain](lean-toolchain) and [dependencies.json](dependencies.json). The original license for the reused source is included in [LICENSE-v0.5](LICENSE-v0.5). No private service, private code or credentials are required.

Use Python 3.10 or later for the standard-library checks. For Lean, set LEAN to the absolute path of Lean 4.38.0-rc2 or place it on PATH. Set LEAN_PATH to the colon-separated absolute build paths for Mathlib at commit 3b556f815b813d7d43e156c4ffc2c07abb413ce0 and its dependencies. The reference run used prebuilt dependencies. From this directory run

~~~sh
sha256sum --quiet -c SHA256SUMS
python3 -B check.py
python3 -B verify.py
~~~

Compare [controls.txt](controls.txt) and [verification.txt](verification.txt). The numerical example uses synthetic normalized data, with expansion selected for the unit field estimate. The verifier builds 87 modules from source in a temporary directory, imports all nine new modules together and queries the dependencies of 88 new theorems. Its allowed Lean foundations are propext, Classical.choice and Quot.sound. Physical assumptions appear in the statements and definitions.

OKHAM contributed symbolic checks of the algebra. OpenAI Codex assisted with analysis, formalization, numerical checks and the literature review. Lean verifies the stated mathematical results under their hypotheses. The author retains responsibility for the content. The [license](LICENSE.txt) covers the documentation and original code.

OKHAM contributed symbolic checks of the algebra. OpenAI Codex assisted with analysis, formalization, numerical checks and the literature review. Lean verifies the stated mathematical results under their hypotheses. The author retains responsibility for the content. The [license](LICENSE.txt) covers the documentation and original code.
