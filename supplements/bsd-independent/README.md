# Independent inputs to the Birch–Swinnerton-Dyer formula for 389.a1

Alejandro Teixeira Muñoz · Research supplement to Appendix B.1 of *On the Relational Foundations of Physical Reality*, 0.25 · 31 December 2026

**Question.** Which parts of the two sides can one recover from the operational laws without assuming BSD? We start from the same rational curve $E:y^2+y=x^3+x^2-2x$. We separate its analytic and arithmetic calculations, then compare their intervals. Neither calculation uses a tabulated special value, a fitted scale, the other channel's output or an order for the Tate–Shafarevich group.

**Result for this example.** Write $A=L''(E,1)/2$ and $B_0=\Omega_E\operatorname{Reg}(E)$, since the local product and torsion order are both one. The second grid, with the input facts below, gives

$$
\left|\frac{A}{B_0}-1\right| < 3\times10^{-132}.
$$

Both quantities begin with $0.75931650028842677023019260789472201907809751649\ldots$. The full arithmetic expression also contains $\#\mathrm{Sha}(E/\mathbb Q)$, where $\mathrm{Sha}$ denotes the Tate–Shafarevich group. Its finiteness and triviality remain outside this calculation. Finite precision cannot establish exact equality.

| Step | Evidence | What it requires |
| --- | --- | --- |
| Operational laws | [Modelos](Modelos.lean), [Readout](Readout.lean), [OperationalFreedom](OperationalFreedom.lean) | The same operational account as the preprint and explicitly chosen readouts |
| Central vanishing | [Manin389](Manin389.lean), [rational elimination](manin.py) | Weight-two modular symbols, Hecke action and the identification with the central integral |
| Order and leading coefficient | [AnalyticSide](AnalyticSide.lean), [Central](Central.lean), [Mellin calculation](analytic.py) | Modularity, positive sign, a reflected Mellin expansion and its moments |
| Arithmetic factor | [ArithmeticSide](ArithmeticSide.lean), [heights and period](arithmetic.py) | A saturated basis, canonical height convention, local factors and real period |
| Joint comparison | [JointTest](JointTest.lean), [Separation](Separation.lean), [intervals](comparison.txt) | The four explicit bounds computed independently, passed to Lean as hypotheses |

## What follows from the operational laws?

Every nonnegative function $w$ can be read as the ratio of two shares $w/(1+w)$ and $1/(1+w)$ of a unit budget. The ledger stores $w$ and detects changes in it. The original identification, balance and tick clauses hold. This freedom is already enough to admit a quartic response on the integers. Its interaction for two unit packets is 14 on background 0 and 50 on background 1.

On an abelian group, suppose $H(0)=0$ and $H(-x)=H(x)$. Define

$$
C_q(x,y)=H(q+x+y)-H(q+x)-H(q+y)+H(q).
$$

[ArithmeticSide.parallel_iff](ArithmeticSide.lean) proves that $C_q=C_0$ for every background is equivalent to the parallelogram law. It then derives the quadratic form on integral combinations of two points. Evenness is essential. For example $H(n)=n^2+n/2$ admits a stationary mixed difference while failing the parallelogram law. The height scale remains free, with the determinant scaling as its square.

On a fixed active account, any finite set of observations can agree with two even analytic functions whose leading coefficients differ by a factor of two, even with the whole positive quadratic form held fixed. Orders two and four can also give identical samples. These witnesses range over analytic functions and positive quadratic forms. They do not purport to be elliptic L-functions or canonical heights. The result limits identification in that class. It says nothing against BSD for genuine curves.

## The analytic calculation

### Vanishing without a rank or period input

By modularity, use the normalized weight-two eigenform of level 389 attached to $E$. There are five points including infinity modulo two, giving $a_2=-2$. The discriminant is 389 and the split multiplicative reduction has $a_{389}=1$, giving global sign $+1$. The Fourier calculation checks both traces directly.

Index bottom rows $[c:d]$ in the projective line modulo 389 by $c/d$ for $d\ne0$ and 389 otherwise. Use real parts of integrals normalized by $-2\pi i$, oriented from the image of 0 to the image of infinity. The identity symbol has index zero. Denote the readings by $m$. The two Manin relations are

$$
m[c:d]+m[d:-c]=0,
\qquad
m[c:d]+m[d:-c-d]+m[-c-d:c]=0.
$$

The four matrices for $T_2$ and the eigenvalue give a third family

$$
2m[c:d]+m[2c:d]+m[c:2d]+m[2c:c+d]+m[c+d:2d]=0.
$$

See Stein on [weight two and the integration pairing](https://wstein.org/books/modform/modform/weight_two.html) and [the four Hecke matrices](https://www.wstein.org/books/modform/modform/modular_symbols.html). The pairing with the identity symbol gives $m[0:1]=L(E,1)$ by Mellin integration.

The [rational certificate](manin.txt) uses 187 two-term rows, 125 three-term rows and 58 Hecke rows. The integer combination leaves exactly $290m[0:1]=0$. Python finds the weights. Lean independently checks the finite cancellation by reducing the certificate in its kernel. The two Manin relations alone leave 65 free coordinates and allow a nonzero central reading. Including the Hecke family leaves two free coordinates and forces the central reading to vanish. These dimensions refer to the linear system on symbols, not to the arithmetic rank. The geometric interpretation of the relations remains external to Lean.

### First surviving moment

Put $c=2\pi/\sqrt{389}$, $K(u)=e^u\sum_{n\ge1}a_n\exp(-cne^u)$ and $F(h)=L(E,1+h)$. The Mellin representation is

$$
C(h)F(h)=W(h)+W(-h),\qquad
C(h)=c^{-h}\Gamma(1+h),\qquad
W(h)=c\int_0^\infty K(u)e^{hu}\,du .
$$

Since $C(0)=1$, the central zero gives $W(0)=0$. Reflection removes the odd term. The positive value of $W''(0)=c\int_0^\infty u^2K(u)\,du$ gives order two and $A=W''(0)$. Lean proves the real Taylor implication and uniqueness of the order and coefficient. Holomorphic continuation, the Mellin representation, differentiation under the integral and its interval evaluation are external inputs. An alternative sign-change test appears in AnalyticSide.even_moments.

## The arithmetic calculation

The separate descent and saturation argument in [the conductor-389 study, v0.3](https://doi.org/10.5281/zenodo.25727719) supplies rank two, generators $P=(0,0), Q=(1,0)$ and trivial torsion. The only bad fiber has type $I_1$. See also the [LMFDB record](https://www.lmfdb.org/EllipticCurve/Q/389/a/1). These facts are inputs when interpreting the three heights as the full regulator. No analytic order of Sha from a database enters the calculation.

Use the diagonal convention $H(R)=\lim 4^{-k} h(x(2^kR))$, with logarithmic projective height. Since $P+Q=(-2,-1)$, the abscissae are $0,1,-2$. The ledger formula gives

$$
\operatorname{Reg}(E)=H(P)H(Q)-\frac{(H(P+Q)-H(P)-H(Q))^2}{4}.
$$

The determinant agrees with the difference-point convention of B.1.1 by the parallelogram law. For the real roots $a<b<d$ of $4x^3+4x^2-8x+1$, integrating over both real components gives $\Omega_E=2\pi/\operatorname{AGM}(\sqrt{d-a},\sqrt{d-b})$. Changing the scale of all heights by two multiplies $B_0$ by four. Counting only one component halves it.

## Error bounds and the remaining equality

The scripts adapt the interval argument from §§10 and 12 of the [earlier study](https://doi.org/10.5281/zenodo.25727719). The shared utilities perform outward rounding with integer units of $10^{-450}$. Machin's formula uses 115 terms per arctangent with the first omitted term. For exponentials, divide by 512, bound the degree-120 remainder by $2/121!$ and square nine times. For logarithms, take four square roots and sum 120 terms of the atanh series at $0\le z\le1/4$. The error is at most $64z^{241}$ after rescaling.

For mesh $1/h$ use a last node of $29/4$, with $e^{29/4}>1400$. The even analytic integrand $u^2K(u)$ on the strip of half-width $1/2$ has horizontal integral of absolute value bounded by 3200 as in the earlier contour estimate. Poisson summation and the integral of $100v e^{-v/4}$ from 1400 to infinity bound the grid and omitted-node errors, before multiplication by $c$, by

$$
3200/(e^{\pi h}-1)+561600e^{-350}.
$$

At each node the tail of the Fourier series is bounded by $32(N+1)q^{N+1}$ from $|a_n|\le 2n$, $q<3/4$. The arithmetic side uses 480 bisections per root, ten AGM steps, and the primitive duplication formulas of the earlier study. The omitted height tail is between zero and $\log(54)/(3\cdot4^k)$. The triples $(h,N,k)$ are $(92,960,205)$ and $(100,1024,220)$. The grids share the algorithm. The reported strict bound uses the second grid.

The two enclosures for $A,B_0$ are rounded outward to units of $10^{-135}$ for Lean. The reproduction checks these four endpoints against the formal hypotheses. Lean proves the quotient bound **conditional on the endpoints**. It also shows that if the quotient were rational with positive denominator at most $10^{131}$, it would equal one. This denominator condition remains unproved. If the Tate–Shafarevich group is finite, the strong formula for this example is equivalent, under the bounds, to the conjunction of exact equality $A=B_0$ and triviality of the group. Neither conclusion is supplied by the numerical agreement.

## Reproduce

Run from the directory containing this guide with Python 3 (tested with 3.14.4). Only the standard library is needed for the numerical checks. Do not disable assertions.

~~~sh
sha256sum --quiet -c SHA256SUMS
python3 -E -B manin.py
python3 -E -B compare.py
~~~

Compare the output with [manin.txt](manin.txt) and [comparison.txt](comparison.txt). The separate programs analytic.py and arithmetic.py can also run independently. For the [formal audit](verification.txt) use Lean 4.38.0-rc2 and its matching compiled Mathlib. Set LEAN to the executable if absent from PATH and LEAN_PATH to absolute paths for Mathlib and its compiled dependencies. From a matching Mathlib checkout on Linux one can use the following before returning to the supplement.

~~~sh
export LEAN="$(lake env which lean)"
export LEAN_PATH="$(lake env printenv LEAN_PATH | tr ':' '\n' | while read -r dir; do realpath "$dir"; done | paste -sd:)"
~~~

Run `python3 -E -B verify.py` from this directory. The clean build imports all nine modules together and checks 58 new declarations and 14 prerequisites. Only the standard dependencies propext, Classical.choice and Quot.sound are allowed. The operational source is identical to Modelos.lean from edition 0.25.

The authorship and licenses follow the parent preprint. OKHAM checked additive rearrangements, including those used in polarization and in grouping reflected coefficients. Codex assisted with the mathematical analysis, programs, certificate and Lean formalization. Lean checked the stated implications. The public replay requires only the dependencies listed above.
