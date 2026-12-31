# Which observations could force a shared gravitational response?

Research notes for *On the Relational Foundations of Physical Reality*, preprint 0.25, §§16.10.5, 17.36, 19.3.4–5 and 19.4. Literature checked 31 December 2026. Section references below refer to that manuscript. The external results give comparison problems. Their proofs have not been independently formalized here.

## Separate a consequence from an independent measurement

At fixed areal radii, write $K_\Phi=G_\Phi/c^4$, $K_{\rm pair}=-R_s C_0(a,b)/(ab)$ and $K_{\rm clock}=r_A(\zeta_2-\zeta_1)/\Delta E_\infty$. Each has units of length per energy. When $\mu_i=r_A\zeta_i$, $\Delta\mu=K_{\rm pair}\Delta U_s$ and $\Delta U_s=\Delta E_\infty\ne0$, the last two estimates agree by substitution. The test against $K_\Phi$ still needs a law relating different preparations. Reconstructing the transferred energy from the inferred change of mass length with an assumed coupling would spoil that test.

A boundary measurement could check the geometric step. On a static Schwarzschild slice take $h$ as outward proper radial distance, $dr/dh=N$, and $H$ as the **sum** of the principal curvatures of a round sphere, with outward normal. Its area is $4\pi r^2$, so $H=\partial_h\log(4\pi r^2)=2N/r$. With lapse normalized at infinity, $N^2=1-2\mu/r$. Hence at the same fixed surface radius in both equilibria,

$$
\mu=\frac{R_s}{2}\left(1-\frac{R_s^2H^2}{4}\right),\qquad
K_H=-\frac{R_s^3\,\Delta(H^2)}{8\,\Delta E_\infty}.
$$

This is a conditional calculation in the round vacuum model. A separate determination of $H$ from the area gradient would supply a check on the lapse matching. Defining $H$ from the same clock reading would reproduce it automatically. Any surface layer requires the exterior one-sided derivative.

**Which curvature does the boundary measure?** Here $H$ measures how the two-sphere bends within a spatial slice. Even a round sphere in flat space has $H=2/R_s$. In the Schwarzschild vacuum exterior the four-dimensional Ricci tensor and scalar vanish, while the full spacetime Riemann tensor for $\mu>0$ has nonzero contraction $R_{abcd}R^{abcd}=48\mu^2/r^6$ ([Herrera, Santos and Skea](https://arxiv.org/abs/gr-qc/0306005), zero-charge case). The relation between $H$ and this invariant uses the Schwarzschild metric. The Ricci slope in the expanding matter experiment of §17.32.1 is another observable. The formal boundary calculation recovers one mass parameter under the specified radial equation.

### Which clock biases can this comparison detect?

[BoundaryTest.lean](BoundaryTest.lean) checks the exterior derivative and mass reconstruction using the specified radial equation. Let $n_i$ be the reported surface clock rate and $B_i=n_i^2-(R_sH_i/2)^2$ its squared-rate offset relative to the geometry. Write $E=\Delta E_\infty\ne0$. For fixed $R_s>0$, the signed discrepancy is

$$
K_N=-\frac{R_s(n_2^2-n_1^2)}{2E},\qquad
K_N-K_H=-\frac{R_s}{2E}(B_2-B_1).
$$

The source law in §16.10.5 with $\Delta U_s=E$ gives $K_N=K_{\rm pair}$. The theorem [comparison](BoundaryTest.lean#L127) shows exactly which errors survive this substitution. Agreement within $\delta$ constrains $|B_2-B_1|\le 2|E|\delta/R_s$. A common offset cancels exactly. With a calibrated first state and positive rates, equality of the estimates forces the second state to agree with the geometrical rate.

In the [exact example](BoundaryTest.lean#L109), take $R_s=2$, $E=1$, $(H_1,H_2)=(4/5,2/5)$ and $(n_1,n_2)=(7/10,1/10)$ in fixed units. Both estimates equal $12/25$ despite a squared-rate offset of $-3/20$ in both states. This counterexample rules out inferring absolute calibration from agreement of the changes alone. The rates are synthetic readings, so it makes no claim of an alternative vacuum solution. A common multiplicative gain on squared rates scales the inferred response.

## Eight problems with distinct data requirements

1. **Birkhoff rigidity and the radial profile.** [Schleich and Witt](https://arxiv.org/abs/0908.4110) establish a local uniqueness result for spherically symmetric vacuum solutions. We use its zero-cosmological-constant exterior regime. The test $Q_{2A}-1=3(Q_{3A}-Q_{2A})$, with $Q_r=N(r)^2/N(A)^2$, can reject a proposed radial shape at independently measured radii. Infinitely many unrestricted profiles interpolate those radii. Neither the source equation nor the value of the coupling follows from vacuum symmetry.

2. **Bartnik's extension problem.** Can one recover an asymptotically flat static vacuum exterior from the induced boundary metric and mean curvature? [Ellithy's local result](https://arxiv.org/abs/2411.02801) treats data close to Schwarzschild spheres. The corresponding [stationary problem](https://arxiv.org/abs/2509.03478) uses additional boundary data. The separate assertion that every admissible body has a least-mass extension fails in the general formulation studied by [Anderson and Jauregui](https://arxiv.org/abs/1611.08755). This counterexample leaves the local extension theorem intact. Our $K_H$ formula gives a round reference case. An average radius and a single clock cannot supply general boundary data.

3. **Compactness and admissible sources.** [Andréasson's sharp inequality](https://arxiv.org/abs/gr-qc/0702137) applies to static spherical Einstein matter with nonnegative density and radial pressure and $p_r+2p_T\leq W\rho$, $W>0$, under the paper's regularity conditions. At $W=1$ it gives $2\mu/R_s\leq8/9$. With Schwarzschild matching this implies $N_s\geq1/3$. For $N_s=1+k_s w$ and $k_s<0$ it forces $w\leq2/(3|k_s|)$. This restricts the allowed loading window, conditional on the stress assumptions. A support mechanism can violate them.

4. **Inverse stellar structure.** [Lindblom and Zhou](https://arxiv.org/abs/2502.10528) investigate the uncertainty in inferring a stellar equation of state from noisy mass and radius observations. A sequence of equilibria with a shared matter law and calibrated radii is the relevant data set. Two clock scans determine two compactness estimates within the specified exterior. To test a pressure law, fit a family of stellar interiors and reserve another equilibrium. If $R_s$ changes, the subtraction at fixed $R_s$ in §19.3.4 must be replaced by a difference of $\mu/R_s$.

5. **Michel's boundary rigidity conjecture.** For a compact simple Riemannian manifold the conjecture asks whether all boundary-to-boundary distances determine the metric up to boundary-fixing isometry. Simplicity requires strictly convex boundary, unique joining geodesics and no conjugate points. [Pestov and Uhlmann](https://arxiv.org/abs/math/0305280) proved the simple surface case. A [December 2026 preprint on thin bands](https://arxiv.org/abs/2612.17035) reports another restricted class and lists the general case as Conjecture 1.1. For a static metric $-N^2c^2dt^2+\gamma$, null propagation measures optical lengths for $\gamma/N^2$ since $c\,dt=ds_\gamma/N$ along future rays. Boundary travel times and clock rates thus constrain different data. Trapping or multiple arrivals need separate treatment. Interpolating a finite list of rates supplies no counterexample to Michel's conjecture.

6. **Active Einstein–Maxwell inversion.** [Lassas, Uhlmann and Wang](https://arxiv.org/abs/1703.10704) use controlled electromagnetic waves and local gravitational responses to determine vacuum geometry up to diffeomorphism in a causally accessible region under their hypotheses. A natural question here is whether a restricted input family still separates a changed coupling from a changed geometry. The helical flux observations of §17.36 use a prescribed mode. They supply neither the full response map nor the theorem's vacuum background in the expanding preparation.

7. **Spectral rigidity of layered bodies.** [Gordon, Webb and Wolpert](https://arxiv.org/abs/math/9207215) constructed nonisometric planar domains with identical spectra, answering Kac's general drum question negatively. Under additional restrictions [Ilmavirta, de Hoop and Katsnelson](https://arxiv.org/abs/2302.14158) study radial geometries with interfaces and wave propagation in different modes. A related test would fit a speed profile to one family of modes and reserve a second family. The fringe spacing in §17.36.1 measures one rate ratio through a known transition frequency. Applying a spectral theorem requires specifying a wave operator, interface conditions and the actual eigenvalue data.

8. **Uniqueness of the metric equation and universality of coupling.** [Navarro and Navarro](https://arxiv.org/abs/1005.2386) describe the Lovelock classification. In four dimensions the second-order natural symmetric divergence-free metric tensors lie in the span of the metric and Einstein tensor. The coefficients remain free. A [December 2026 preprint](https://arxiv.org/abs/2612.24992) studies third order and discusses additional possibilities with orientation. Our two-sector check is narrower. If two stress tensors have divergences $J$ and $-J$ and the constant-weighted source must have zero divergence, then $(g_1-g_2)J=0$. A nonzero exchange forces equal weights for these sectors. With other contributions to the divergence or no exchange the conclusion needs new evidence. Applying it to both physical preparations requires the same field equation and matter normalization across them.

## A reproducible algebra check

For stationary states 1 and 2, put $P_i=R_s^2H_i^2/4$ and $Q_i=N_{s,i}^2$. The difference of their changes is $(P_2-P_1)-(Q_2-Q_1)=(P_2-Q_2)-(P_1-Q_1)$. An identical additive offset at both states is therefore invisible to differencing. Check each state as well. The [Lean verification](BoundaryTest.lean#L71) proves the rearrangement over the reals. This check covers the algebra only. The geometry, observations and literature results are external inputs.

For terminology, see the introductory accounts of [Birkhoff's theorem](https://en.wikipedia.org/wiki/Birkhoff%27s_theorem_%28relativity%29), [Lovelock's theorem](https://en.wikipedia.org/wiki/Lovelock%27s_theorem) and [inverse spectral geometry](https://en.wikipedia.org/wiki/Hearing_the_shape_of_a_drum). The linked research papers above provide the mathematical hypotheses. Recent preprint claims are attributed to their authors and remain outside our verification.
