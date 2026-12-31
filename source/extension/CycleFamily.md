# What can be inferred from elementary cycle translations?

[CycleFamily.lean](CycleFamily.lean) extends the marked-cycle calculation of §17.6.3. All results concern scalar functions. The coefficient group can be any commutative group, including the unit circle. The integer lattice and the assignment of measured multipliers to named cycles are inputs.

## From directions to all translations

Let $L=\mathbb Z^n$ have ordered generators $e_i$. For a chosen phase tuple $z$, define

$$
\rho_z(x)=\prod_i z_i^{x_i}.
$$

Let $A_d(y)$ be the signal at index $d\in\mathbb Z$ and cycle $y\in L$. Consider an inert step and one step in each generator direction,

$$
A_0(0)=1,\qquad A_{d+1}(y)=A_d(y),\qquad
A_{d+1}(e_i+y)=z_i A_d(y).
$$

**What follows.** If the tests hold for every $d,y,i$, then $A_d=\rho_z$ for every degree. The only possible multiplier extending the generator values to the full equation

$$
A_{d+1}(x+y)=\chi(x)A_d(y)
$$

is $\chi=\rho_z$. Conversely a normalized solution with those generator values satisfies the elementary tests. These are the equivalences in **axes_iff** and **axis_extension**. At a fixed degree the quotient $A_d/\rho_z$ is invariant under every elementary shift. Applying a forward shift at the preceding point also gives invariance under the inverse shift. Every lattice point can be reached by integer shifts. Thus the quotient is constant in space and the inert step fixes its common value across degrees.

A finite number of directions is enough under the uniformity assumptions. A finite list of readings cannot establish those assumptions on an unrestricted infinite lattice. The theorem supplies a testable extrapolation to composite translations. Its geometric interpretation is conditional on the cycle assignment and the meaning of the degree increment.

## How much normalization is necessary?

Drop all normalizations but retain the full recurrence, with invertible scalar values. Then **raw_lattice** gives exactly

$$
k=\chi(0),\qquad c=A_0(0),\qquad
\chi(x)=k\rho_z(x),\qquad A_d(x)=k^d c\rho_z(x).
$$

The phases $z_i=\chi(e_i)/k$ are unique. Setting $x=0$ makes each degree step multiply by $k$. Comparing one composite shift with two consecutive shifts gives $k\chi(x+y)=\chi(x)\chi(y)$. Thus division by $k$ produces a character. Requiring $A_0(0)=A_1(0)=1$ suffices for normalization at every degree (**calibrated**). For example $A_d(x)=(-1)^d$ and $\chi(x)=-1$ satisfy the recurrence and $A_0(0)=1$, while $A_1(0)=-1$. The extra factors describe undercalibrated scalar data. Actual local-system monodromy sends the identity loop to the identity.

## What changes with the marking or a relation?

If $T$ sends each new coordinate vector to an old lattice vector, the new tuple is $z'_i=\rho_z(Te_i)$. Then $\rho_{z'}(x)=\rho_z(Tx)$ (**pullback**). An inverse change recovers the original data (**rebase_inverse**). A shear replacing $e_i$ by $e_i+e_j$ sends $z_i$ to $z_i z_j$. In rank at least two, demanding that the same tuple remain unchanged under every lattice automorphism forces every $z_i=1$ (**fixed_iff**). This concerns the full lattice automorphism group. A geometric marking may have more restrictions.

If the actual group is $L/R$ with $R$ any subgroup, the tuple gives a unique character on the quotient precisely when $\rho_z(r)=1$ for every $r\in R$ (**descent**). For a relation $e_i-m e_j$ this condition is $z_i=z_j^m$ (**coupled_cycles**). In particular two independent recorded phases need not define a character on a physical system that identifies these cycles.

## What still requires geometry?

The rank of a scalar local system is one. The number of generators of its marked cycle lattice is a different quantity. For a closed oriented genus-$g$ surface the usual surface presentation of reference [68] in the paper gives $2g$ such generators after abelianization. It takes extra data to identify the lattice with that of a particular curve or its Jacobian. Neither the finite-direction criterion nor the formal quotient constructs the curve, a sheaf or an equivalence of categories. The geometric motivation is the rank-one Hecke rule in [Frenkel, equation (4.1)](https://math.berkeley.edu/~frenkel/houches.pdf#page=49).

The lemma **additive_cancellation** separately proves both cancellations. All 21 theorem declarations in this module were checked directly with Lean 4.38.0-rc2.
