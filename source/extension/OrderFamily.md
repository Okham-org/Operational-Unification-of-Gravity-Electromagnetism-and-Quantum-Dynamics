# Order reversal for arbitrary axes and unequal intervals

**Inputs.** In a fixed frame and clock take the two-level generator $H(t)=\mathbf h(t)\cdot\boldsymbol\sigma$, differentiable at zero with $\mathbf h(0)=x$ and $\mathbf h'(0)=y$. Assume a propagator obeying the local Pauli coordinate equations and a state obeying $\mathbf B'=2\mathbf h\times\mathbf B$. Use the same unit vector $n=\mathbf B(0)$ for preparation and final selection. The two propagation intervals have positive lengths $a\delta,b\delta$ with $a,b$ fixed. The phases of the two order paths must be calibrated.

**Effect of order.** Write $v$ for the vector part of $U(a\delta)$ and $w$ for that of $U((a+b)\delta)U(a\delta)^\dagger$, with the convention $U=sI-i\,v\cdot\boldsymbol\sigma$. The coordinate equations imply

$$
v=a\delta x+\tfrac12a^2\delta^2 y+o(\delta^2),\qquad
w=b\delta x+\tfrac12[(a+b)^2-a^2]\delta^2y+o(\delta^2).
$$

The products of the first-order terms cancel in the cross product. The two mixed orders give $[a((a+b)^2-a^2)-ba^2]/2=ab(a+b)/2=:C$. With $S=n\cdot(x\times y)$, the signed amplitude after removing the factor $-i$ and the joint probability have limits

$$
\lim_{\delta\downarrow0}\frac{n\cdot(v\times w)}{\delta^3}=CS,\qquad
J_n=\lim_{\delta\downarrow0}\frac{P_n}{\delta^6}=C^2 S^2.
$$

If $S=0$, a higher order may be the first observed. No gravity assumption enters this calculation. Under a clock change with $dt/ds=k>0$ and $d^2t/ds^2=l$ at the origin, the transformed generator data are $kx,k^2y+lx$. The parallel part cancels, $S$ scales by $k^3$, and $J_n$ scales by $k^6$.

**The state prediction needs a correction.** Put $\Delta B(t)=\mathbf B(t)-n$. The signed area is that of the projected parallelogram, oriented by $n$. Define

$$
M_n=\lim_{\delta\downarrow0}
 \frac{n\cdot[\Delta B(a\delta)\times\Delta B((a+b)\delta)]}{\delta^3}.
$$

The first two derivatives at zero are $u=2x\times n$ and $r=2y\times n+2x\times u$. Expanding both displacements gives

$$
M_n=C\,n\cdot(u\times r)=C(4S+8D),\qquad
D=(n\cdot x)|x\times n|^2,\qquad
J_n=(M_n/4-2CD)^2.
$$

The correction scales with $k^3$ just as the signed order coefficient does. With the original $+Y$ preparation and $x=(g,0,m)$, $D=0$. The $(x,z)$ determinant in §17.22.6 has the opposite orientation, so its coefficient is $-M_n$ at $a=b=1$.

**A control using opposite generator data.** Repeat only the Bloch experiment with the same initial axis and a second prescribed generator with data $-x,-y$. The cross product of the two generator data keeps its sign while $D$ reverses. This gives

$$
J_n=\left(\frac{M_n^++M_n^-}{8}\right)^2.
$$

This cancellation requires the same clock, frame and interval choices and opposite generator value and derivative. It does not follow from a reversal of the state axis, a traversal in the opposite order, or running the original self-consistent field equations backwards. Coherent order control and calibration of either $D$ or the second generator are physical requirements.

## Checks and boundaries

[OrderFamily.lean](OrderFamily.lean) imports [Propagator](../geometry/Propagator.lean). The initial expansions are derived in the formalization. The right limits use local equations for a given evolution. Existence of that evolution, the interpretation of Pauli products as laboratory operations and attainable precision remain external. The real-variable proofs are separate.

Run **python3 -B order_family.py** in this directory for the [recorded output](order_family.txt). The standard-library script integrates the two Pauli operations independently over their prescribed intervals and the two state trajectories directly from the Bloch equation. It uses $\mathbf h(t)=x+ty$, 50-digit decimal arithmetic and fourth-order Runge–Kutta integration with 32 substeps per interval. Raw probabilities and determinants precede all rescaling. A quadratic extrapolation from steps $h,4h,16h$ uses weights $(64,-20,1)/45$. At $h=2^{-18}$ the single corrected equatorial estimate missed the absolute tolerance of $10^{-8}$. Using $h=2^{-20}$ with the same tolerance gives the following results rounded to whole numbers.

| $n$ | $x$ | $y$ | $(a,b)$ | $M^+$ | $M^-$ | $(M^+/4)^2$ | Paired estimate | Direct $J_n$ |
|---|---|---|---|---:|---:|---:|---:|---:|
| $(0,0,1)$ | $(1,0,1)$ | $(0,0,0)$ | $(1,1)$ | 8 | −8 | 4 | 0 | 0 |
| $(1,2,2)/3$ | $(1,1,0)$ | $(2,0,1)$ | $(1,2)$ | 4 | −44 | 1 | 25 | 25 |
| $(0,1,0)$ | $(7,0,2)$ | $(0,7,4)$ | $(1,1)$ | −112 | −112 | 784 | 784 | 784 |

The constant generator demonstrates precession even with commuting operations. The tilted case gives $C=3$, $S=-5/3$, $D=1$. The last case matches the initial generator and derivative of the equatorial example in conformal time. It uses a prescribed linear generator. The coupled background simulation is in [the earlier check](../geometry/check.py). All results here are synthetic.
