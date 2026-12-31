# Can geometry fix the occupation of a calibrated cell?

[Lean proof](OccupationOrbit.lean) · [Integer checks](../identities/Arithmetic.lean)

## What is fixed

Use the reduced flat FLRW source of Sections 17.26–17.35.1 of preprint 0.16. Fix positive $c,\hbar,k,V,T,\kappa,Q,g,d$, a signed $m\ne0$, $K=c^2k^2$, $g=Td$, $\chi=\kappa T$ and either sign of $L$ with $L^2=2\kappa T(K+Q^2)$. The preparation has $x=v=r=1$, $p=y=u=z=0$, $q=Q$ and $r'=L$. Fix the physical unit system, cell volume at preparation, wave number, time weight and all local clock calibrations. In every equivalent sector assume additive action with $\hbar$ per constituent. The count is unknown. All twelve sectors have the same count and normalization.

For each positive integer $N$, set

$$
 \varepsilon_N=\hbar N/V,\qquad
 I_N=\varepsilon_N T,\qquad
 G_N=\frac{c^2\kappa}{8\pi\varepsilon_N}.
$$

Each assignment satisfies the same counting law and $\chi=8\pi G_N I_N/c^2$. The alternative with count $nN$ multiplies $\varepsilon_N$ and $I_N$ by $n$ and divides $G_N$ by $n$ (`counted`, `match_count`, `fixed_count`, `replicate`).

## One solution for all counts

An initial Friedmann match alone would constrain only one scalar. Extend the physical identification by weighting **all** components of the reduced stress at every event by the same constant $\varepsilon_N$. With length coordinate $x^0=cη$ in the stress components and the reduced Einstein tensor in time units,

$$
 \mathsf T^{(N)}_{\mu\nu}
 =\frac{\varepsilon_N}{r^2}\operatorname{diag}(\rho_c,P_c,P_c,P_c)_{\mu\nu},
 \qquad
 c^2\mathsf G_{\mu\nu}=8\pi G_N\mathsf T^{(N)}_{\mu\nu}.
$$

The Einstein tensor here uses the time scale of the reduced equations. Equivalently, divide that tensor by $c^2$ to use inverse square metres and the usual $8\pi G_N/c^4$. At each time the comoving physical energy density and pressure are $\varepsilon_N\rho_c/r^4$ and $\varepsilon_N P_c/r^4$. The action coefficient is the normalization at $r=1$.

`family` constructs **one** local normalized solution with positive scale factor. On one common neighbourhood, every count satisfies all sixteen component equations and covariant conservation. This uses `FreePhase.realized`, `ScaleBalance.tensor_iff`, the energy exchange law and `Geometry.conserved_iff`. The pointwise identity

$$
 G_{nN}\mathsf T^{(nN)}_{\mu\nu}=G_N\mathsf T^{(N)}_{\mu\nu}
$$

holds even before imposing evolution (`source_orbit`). The absolute source changes. The same trajectory gives identical geometry, curvature, normalized amplitudes and spin, unwrapped phase, order response and clock derivatives. A common replication across cells with shared $G$ also preserves their relative rates. The equation for the complete reduced source leaves a physical degeneracy under these assumptions. A microscopic realization of the sectors remains an extra requirement.

## What the measurements actually determine

With $\alpha_k=G\hbar k^2/c^3$, `product_iff` gives

$$
 B=\frac{\chi}{8\pi}\frac{k^3 V}{ckT}=\alpha_k N .
$$

At one cell the exact possibilities are $\alpha_k=B/N$. The maximum $B$ occurs at $N=1$ and there is no strictly positive lower bound for unbounded counts (`envelope`). Replication by $n>1$ strictly reduces this dimensionless coupling (`strength_changes`). Changes of units leave a dimensionless coupling invariant. Here physical geometry, time and length units stay fixed.

For example, choose consistent units with $c=\hbar=k=V=T=Q=g=d=1$, $\kappa=1/4$, $L=1$, $m=1/2$. Then $K=1$ and $\chi=1/4$. The two assignments $(N,I,G)=(1,1,1/(32\pi))$ and $(2,2,1/(64\pi))$ share the reduced solution. Initial physical densities are 12 and 24, and magnetic energy densities per sector are $1/2$ and $1$. These numbers illustrate the conditional model.

## Measurements that can break the ambiguity

* `initial_separates` gives strictly different initial densities. A measurement inferred from the same Einstein equation with a preselected $G$ would be circular.
* With $\epsilon_0,\mu_0$ fixed, the Maxwell calibration $I=\epsilon_0 A_*^2$ requires $A_*,|\mathbf E|,|\mathbf B|$ to grow by $\sqrt n$ in the prepared mode. Both energy densities and the independently measured work per unit $y$ grow by $n$ (`maxwell_copy`, `work_copy`). The ratio $u_B/u_E$ stays fixed. Absolute field calibration can distinguish the copies.
* An independent active microscopic law $g=eA_*$ with fixed response coefficient $e$ would force $n=1$ (`fixed_vertex`). The reduced equations supply no such independently calibrated coefficient. A full matter model could impose further restrictions.
* If two samples of common $I$ have count difference $h$ at fixed $k$, write $\delta_*=k^2(V_2/T_2-V_1/T_1)/c$. The count law and field calibration imply $2u_B\delta_*=\hbar c k^4 h$. Adding the gravitational match gives $\alpha_k h=\chi\delta_* /(8\pi)$ (`step_product`). Simultaneous replication sends $h$ to $nh$. A certified single increment excludes every $n>1$ (`unit_step`). An apparent spacing without an independently known step retains the ambiguity.

## Verification scope

The real and tensor statements were formalized directly in Lean. The identity $(g-n)+(r+n)=(g+r)+(n-n)$ records cancellation between coupling and density. A common shift of the density and pressure also passes through their maximum. These are arithmetic checks. They do not imply the Einstein or matter equations.

The 19 theorems in `OccupationOrbit.lean` were checked separately with the archived prerequisite imports. Their reported axiom dependencies are contained in `propext`, `Classical.choice` and `Quot.sound`.
