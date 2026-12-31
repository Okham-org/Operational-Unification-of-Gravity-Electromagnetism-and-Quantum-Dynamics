# Two inverse problems for curvature and clocks

Both calculations assume static spherical Einstein gravity in areal coordinates, an isotropic perfect fluid, $G=c=1$, $\Lambda=0$, a positive lapse and $x=2m/r<1$ at $r>0$. Use $D=r\,d/dr$, $y=8\pi r^2\rho$, $z=8\pi r^2p$ and $L=D\log N$. These assumptions enter before the inverse questions.

## A constant ratio on an open interval

Assume positive density and $p=w\rho$ for a fixed unknown $w>0$. If $k=\mathcal K/\mathcal J$ is constant on an interval, the earlier [fixed-shape proof](../measures/LinearFluidInvariant.lean) gives $x=y=4w/(1+6w+w^2)$. The [extension](CurvatureFamily.lean) restates its consequences in `constant_region`,

$$
 k=\frac{7+2w+3w^2}{1+3w^2},
 \qquad L=s(w)=\frac{2w}{1+w}.
$$

The inverse equation is $3(k-1)w^2-2w+k-7=0$. Define $D_k=1-3(k-1)(k-7)$. A positive solution exists exactly for $k>1$ and $D_k\ge0$. The algebraic candidates are

$$
 w_\pm=\frac{1\pm\sqrt{D_k}}{3(k-1)} .
$$

Exactly two distinct positive candidates occur for $k>7$ and $D_k>0$, equivalently $7<k<4+\sqrt{28/3}$. They coincide at the maximum. At $k=7$ only $w=1/9$ qualifies, since $w=0$ was excluded. At $k=6$ only $w=1/3$ qualifies. These conclusions concern the local family selection and assume no regular center. The Lean results are `roots`, `range_iff` and `two_positive_iff`. The near-coincidence of the roots close to the maximum limits stable inference with noisy data.

For example, $w=1/30$ and $1/13$ give $k=303/43$, but $s=2/31$ and $1/7$. Integrating the constant logarithmic lapse slope gives $N(qr)/N(r)=q^s$ for two radii in that interval. At every fixed $q>1$ this ratio separates the candidates. Lean checks the slope formula, `same_ratio_different_clocks` and `clock_inj`. The integration step is stated analytically. A single curvature ratio at one event need not obey the interval classification.

## A local prediction without an equation of state

Denote the three scaled curvature contractions by $S=r^2R$, $J=r^4R_{ab}R^{ab}$ and $K=r^4R_{abcd}R^{abcd}$ at a known areal radius. Use signature $(-,+,+,+)$ and the Riemann convention in [CurvatureFamily.py](CurvatureFamily.py). This script computes the contractions from the metric using only

$$
 Dx=y-x,\quad L=\frac{x+z}{2(1-x)},\quad Dz=2z-(y+z)L.
$$

These reduced Einstein and fluid-balance equations are supplied. No derivative of the density is needed. The [symbolic output](CurvatureFamily.txt) gives

$$
 S=y-3z,\quad J=y^2+3z^2,\quad K=12x^2-8xy+3y^2+2yz+3z^2.
$$

Take $y+z\ge0$. Since $4J-S^2=3(y+z)^2$, the positive square root $H=\sqrt{(4J-S^2)/3}$ is $y+z$. At equality use $H=0$. Then $y=(S+3H)/4$ and $z=(H-S)/4$. Dropping the sign assumption leaves an ambiguity unless $H=0$. In particular $S$ must retain its sign. At fixed $y,z$, two values $x,u$ give identical $K$ exactly when $x=u$ or $3(x+u)=2y$. This follows from

$$
 3K-6J+S^2=4(3x-y)^2.
$$

The reduced data $y=3/5$, $z=1/5$, and either $x=1/10$ or $3/10$ give the same $S=0$, $J=12/25$, $K=27/25$. The logarithmic lapse slopes are $1/6$ and $5/14$. This is an example of pointwise ambiguity. No assertion about a global stellar interior is made.

A logarithmic clock gradient can replace the measurement of $K$. With $z\ne-1$, $1+2L=(1+z)/(1-x)\ne0$, so $x=(2L-z)/(1+2L)$. At $z=-1$ every $x<1$ has $L=-1/2$. For the nondegenerate case the prediction from independent $S,J,L$ is

$$
 K=\frac{6J-S^2+4[3(2L-z)/(1+2L)-y]^2}{3}.
$$

Lean proves `point_prediction`, `clock_domain`, `singular_clock`, `symmetric_ambiguity` and `equal_scalars`. A measurement of $L$ needs neighbouring clock comparisons with a radial calibration. This pointwise identity cannot be tested with one local clock rate alone. An empirical test would have to estimate the curvature channels without imposing the very metric equations under test.

## Verification scope

Compile [LinearFluidInvariant.lean](../measures/LinearFluidInvariant.lean) first with Lean 4.38.0-rc2 and prebuilt Mathlib. Add its output directory to LEAN_PATH when checking [CurvatureFamily.lean](CurvatureFamily.lean). Run `python3 -B CurvatureFamily.py` with SymPy 1.13.1 for the tensor check. The geometric and inverse claims above were proved separately in Lean and calculated symbolically from the stated inputs.

