# Can redistributing energy test a common gravitational coupling?

Research supplement to *On the Relational Foundations of Physical Reality*, 0.25, §§16.10.5, 17.36 and 19.3.4. Literature reviewed 31 December 2026.

The most informative extra measurement would keep total input fixed and change its composition. This requires a preparation in which the two types of input can coexist. The paper's separate field experiment and static source do not yet provide one. The following nine mathematical questions identify what such a test could establish.

## The physical inputs

Use the three estimates in units of length per energy,

$$
K_{\Phi}=G_{\Phi}/c^4,\quad
K_{\rm pair}=-R_s\frac{C_0(u,v)}{uv},\quad
K_{\rm clock}=r_A\frac{\zeta_2-\zeta_1}{\Delta E_\infty}.
$$

The first uses flux and spin with a specified gravitational normalization. The second uses a separately measured work difference at fixed source radius $R_s$. The third uses two exterior clock scans and an independent nonzero energy transfer. If the surface matching and energy balance in §19.3.4 hold, the last two estimates agree algebraically. Their agreement alone cannot test the field estimate. See [the geometry questions](GeometryProblems.md).

Suppose signed loads $x,y$ have a common energy calibration. Let $W$ be a normalized response in units of length times energy after subtracting the affine terms. For the shell example, $W(0,y)=2R_s[y-U(y)]$ gives $K_{\rm pair}y^2$. The sign matters because the unmodified shell energy is concave. Extending this response to a joint $W$ and interpreting the other diagonal as $K_\Phi$ are **additional physical hypotheses**. Estimating the diagonal from the field formula itself would give no independent check. The shell's finite loading window also requires a separate argument before using any result on all signed loads.

The relevant test in [CommonWork.lean](CommonWork.lean) is

$$
R_h(x,y)=W(x+2h,y)+W(x,y+2h)-2W(x+h,y+h).
$$

All three arguments have total $x+y+2h$. Constant and linear offsets cancel. The named Lean results below apply to this mathematical model. Literature results, the finite-error derivation in §2 and the experimental proposals have distinct evidential status.

## 1. Jensen's equation along a line of fixed total

For $f(t)=W(x+t,y-t)$, vanishing of every admissible midpoint residual gives $f(t+h)+f(t-h)=2f(t)$. This is the equality case of the midpoint comparison in [Jensen's inequality](https://en.wikipedia.org/wiki/Jensen%27s_inequality). If $f$ has a lower bound along the entire real line, integer iteration in both directions forces it to be constant. Consequently `bounded_iff` proves that every such residual vanishes exactly when $W$ depends only on total input, under a global lower bound. No differentiability is used.

The domain matters. On the nonnegative quadrant, $W=(x+y)(x+3y)$ is nonnegative, every residual vanishes and the pure costs differ by a factor of three. This is `quadrant_insufficient`. On a finite laboratory interval, a persistent affine drift along the line remains possible.

## 2. Stability on a finite experimental window

[Boros, Páles and Volkmann](https://doi.org/10.1007/s000100050155) study approximation by a Jensen function on intervals. A Jensen function can have a nonzero slope. To bound that slope in the experiment, the excursion length and a known lower bound matter.

Here is a finite calculation for a proposed protocol. Suppose $f\ge m$ along the measured points and $|f(2s)+f(0)-2f(s)|\le\varepsilon$ for $s=t,2t,\ldots,2^{n-1}t$. Iterating the upper bound gives

$$
m\le f(2^nt)\le f(0)+2^n[f(t)-f(0)]+(2^n-1)\varepsilon.
$$

Hence $f(0)-f(t)\le 2^{-n}[f(0)-m]+(1-2^{-n})\varepsilon$. To bound the opposite difference, repeat from $t$ in the opposite direction with its own floor and accessible points. The resulting uncertainty includes the finite excursion even at zero measurement error. This derivation is on paper. The exact all-line version is in Lean.

## 3. Cauchy additivity and the energy scale

If the change in response caused by appending a packet is independent of all earlier packets, its increment $g$ satisfies $g(u+v)=g(u)+g(v)$. The [Cauchy functional equation](https://en.wikipedia.org/wiki/Cauchy%27s_functional_equation) allows non-linear additive solutions in the absence of regularity. On the full real line a bound on a nontrivial interval suffices to obtain $g(u)=ku$. In the source argument the analogous additive quantity is $N(q)-N(0)$ under marginal calibration and independence of pair interactions. The source proof uses boundedness on its loading window.

This step selects dependence on the local load. Two independently additive channels can still have slopes $k_1$ and $k_2$. To compare them, measure the energy scale of each before examining the gravitational outputs. The next question treats noisy composition.

## 4. Hyers–Ulam stability of approximate addition

[Hyers's original theorem](https://pmc.ncbi.nlm.nih.gov/articles/PMC1078310/) gives an additive approximation under a uniform bound on the defect of addition on the full domain. In the real scalar case, if $|g(u+v)-g(u)-g(v)|\le\delta$ everywhere, successive terms of $2^{-n}g(2^nx)$ differ by at most $2^{-n-1}\delta$. Their limit is additive and within $\delta$ of $g(x)$. A regularity condition is still needed for real linearity.

For a finite source the available doubling steps stop at the edge of the loading window. The finite sum only bounds the discrepancy between the measured scales. An extrapolation to the limit requires further input. Shared clock or energy calibration errors must also be included when comparing channels.

## 5. Polarization and the missing interaction

The [polarization identity](https://en.wikipedia.org/wiki/Polarization_identity) reconstructs the cross term from sums and differences. [Aczél's treatment of the quadratic functional equation](https://web.math.pmf.unizg.hr/glasnik/skenirano/aczel1965.pdf#page=5) connects the parallelogram equation with symmetric biadditive forms. Over real coordinates, an appropriate regularity hypothesis promotes separate additivity to real bilinearity. In the regular two-channel case write

$$
W(x,y)=a x^2+2bxy+d y^2,\qquad
b=\frac{W(h,h)-W(h,-h)}{4h^2}\quad(h\ne0).
$$

The two pure measurements fix $a,d$. The mixed experiment supplies $b$. With nonnegative work on all signed loads, `split_test` proves $R_h=0$ at one nonzero step exactly when $a=b=d$. Indeed $R_h=2h^2(a-2b+d)$ and the null transfer direction then lies in the kernel of the positive semidefinite form. The more general `one_split` requires signed degree-two homogeneity, a lower bound and background independence of the residual at that step. A solitary zero without those assumptions is inconclusive.

For the shell normalization above the external identifications are $a=K_\Phi$, $d=K_{\rm pair}=K_{\rm clock}$. The formal theorem `flux_clock` accepts separate calibrations with common multiplier $c^4$ in this convention. It derives the directly comparable equation of §17.36.2. The hypotheses do not supply a numerical value of $G$.

## 6. Jordan–von Neumann geometry and approximate rigidity

The [parallelogram law](https://en.wikipedia.org/wiki/Parallelogram_law) characterizes norms coming from an inner product, as shown by [Jordan and von Neumann](https://doi.org/10.2307/1968653). [Passer](https://arxiv.org/abs/1305.3546) studies the corresponding approximate question in finite-dimensional real normed spaces using Banach–Mazur distance. A global bound over vectors is much stronger than a single split measurement.

There is a useful subtlety. When $a=b=d>0$, $\sqrt{W}$ is a seminorm on the input plane. The entire transfer line $x+y=0$ is invisible. One must quotient by that line before applying a norm theorem. The directly relevant finite-error statement is `stability`. For $a,d\ge0$, $b^2\le ad$ and $R_h\le\varepsilon$ it gives

$$
2h^2(a-d)^2\le(a+2b+d)\varepsilon.
$$

The multiplier $a+2b+d$ can be estimated from $W(h,h)/h^2$ after affine subtraction. This bounds the difference between the two diagonal estimates, conditional on the response model and matched units.

## 7. Reciprocity and equality of the two channels

[Onsager reciprocity](https://en.wikipedia.org/wiki/Onsager_reciprocal_relations) concerns off-diagonal responses in linear transport under particular physical assumptions. [Gabrielli, Jona-Lasinio and Landim](https://arxiv.org/abs/adap-org/9507009) give examples where reciprocity holds even without microscopic reversibility. Neither transport assumptions nor a microscopic model have been established for the proposed gravitational preparation.

The distinction can be tested algebraically. The positive form $W=(x+y)^2+y^2$ has reciprocal cross terms and unequal pure costs. Conversely, $W=x^2+y^2$ is invariant under channel exchange but varies with the partition at fixed total. Both counterexamples are verified in Lean. When negative loads are unavailable, `two_exchanges` gives an alternative for a homogeneous quadratic response. Compare the cost of adding $h>0$ in either channel first at $(u,0)$ and then at $(0,u)$ with $u>0$. Equal outcomes in both comparisons force $a=b=d$. This protocol requires the affine subtraction.

## 8. Third-order interference as a control for composition

[Sorkin's hierarchy](https://arxiv.org/abs/gr-qc/9401003) motivates a separate test of whether an additional input changes an existing pair interaction. Put $\Delta_u F(z)=F(z+u)-F(z)$. Independence of the pair difference from a third packet is exactly $\Delta_w\Delta_u\Delta_v F(z)=0$. This involves eight readings, including the baseline. A quadratic work law passes the test even when the diagonal coefficients differ.

[Sinha and collaborators](https://arxiv.org/abs/1007.4193) examined a related combination of probabilities with three optical paths. [A nonlinear optical experiment](https://arxiv.org/abs/2112.06965) illustrates why the preparation and response map matter. Adding a source can change the medium or the boundary data. A nonzero work contrast would challenge the specific pair model. Interpreting it as a violation of the Born rule would require an independent identification with a quantum measure on fixed alternatives.

## 9. An open rigidity question about symmetry

The [Banach–Mazur rotation problem](https://mathworld.wolfram.com/Banach-MazurRotationProblem.html) asks whether transitivity of all surjective linear isometries on the unit sphere of a separable real Banach space forces Hilbert geometry. The finite-dimensional case is known. The general infinite-dimensional separable case remains open in the sources consulted. Two preprints by Beata Randrianantoanina dated 30 December 2026 report progress for Banach lattices. [Theorem 1.2 in the real case](https://arxiv.org/abs/2612.49015) treats separable reflexive transitive real Banach lattices. [Theorem 1.1 in the complex case](https://arxiv.org/abs/2612.49028) treats infinite-dimensional transitive complex Banach lattices with order-continuous norm and a weak unit. Both conclusions are linear isometry to a Hilbert space. We have not independently verified these proofs.

For a future continuum of preparations one would first need an actual normed space, a specified class of reversible transformations and a proof of transitivity. Even a Hilbert norm distinguishes independent directions. The three-way gravity test instead asks whether one particular transfer direction becomes invisible. The rotation problem is an analogy about the strength of symmetry assumptions and does not settle this question.

## What to measure next

First test the source work law and the exterior matching at fixed radii, with the energy transfer determined independently. Then specify how both input types could be varied in one preparation while keeping the calibration and boundary conditions fixed. Measure a mixed term and reserve a second background or step as a check on the model. If the two channels cannot be realized together, the equality of the three separately reconstructed couplings remains a prediction to test directly.
