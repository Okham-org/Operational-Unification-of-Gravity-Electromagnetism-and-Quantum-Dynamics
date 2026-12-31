# Exact comparison and the Tate–Shafarevich group for 389.a1

Research supplement to Appendix B.1 of *On the Relational Foundations of Physical Reality*, 0.25 · 31 December 2026

**Question.** How far do the three operational principles take us toward an independent proof for $E:y^2+y=x^3+x^2-2x$ over $\mathbb Q$? The two targets are $A=B_0$, where $A=L''(E,1)/2$ and $B_0=\Omega_E\operatorname{Reg}(E)$, and triviality of $\operatorname{Sha}(E/\mathbb Q)$, written $G$ below. We use the real period over all components, a Tamagawa product of one, trivial rational torsion and rank two for [389.a1](https://www.lmfdb.org/EllipticCurve/Q/389/a/1). A database estimate for the analytic order of the group is never an input.

**Result.** The operational principles admit observations that lose all information about torsion. We also give observations that distinguish it in an abstract model. Adding arithmetic and analytic data reduces the two goals to two universal tests. We have not proved either test over its full range for this curve by this route. No inference here uses the equality $A/B_0=\#G$. The results do not settle BSD for a curve or contradict it.

Start with [the two joint criteria](JointCriterion.lean). The second one, *parity_combined*, reads as follows under the assumptions detailed below. Write $q_n=80^4\,16^n$ and $X_n=A_{10+2n}/B_0$ for the normalized Green partial sums.

$$
\begin{aligned}
A=B_0\quad &\text{and}\quad G=0\\
&\Longleftrightarrow\\
\operatorname{dist}(q_n X_n,\mathbb Z)&\le 1/32
&&\text{for every integer }n\ge103,\\
&\text{and}\\
\#\operatorname{Sel}_p(E/\mathbb Q)&<p^4
&&\text{for every prime }p\ge107.
\end{aligned}
$$

The conjunction combines two separate equivalences. In this proof the numerical coefficient supplies no bound on the Selmer groups, and the Selmer bound supplies no evaluation of the integral. The Lean statements quantify over real numbers, sequences, groups and maps. Instantiating them with the indicated mathematical objects requires the external facts identified below.

## 1. What information can the operational account retain?

The [original account](prior/Modelos.lean) links detection to a change in memory and conservation of total energy, splits a positive budget, and requires ticks to be detected. The [ledger](prior/Readout.lean) encodes any nonnegative real function as the ratio of two shares. Hence the principles alone leave considerable freedom.

* [HiddenKernel](HiddenKernel.lean) extends an additive observation $L$ to $(x,k)\mapsto Lx$. Every record of the seven fields, over an arbitrary index set, can stay unchanged while the kernel becomes $\ker L\times K$. Taking $K=(\mathbb Z/n)^2$ gives invisible factors of any positive square order. Conversely, reconstruction of two coprime multiples on a generating set suffices for joint injectivity. Neither example constructs the localization map of the curve.
* [TorsionProbes](TorsionProbes.lean) removes the projection premise for a class of real readings. Define $\Delta_t h(x)=h(x+t)-h(x)$. If $nt=0$ for some $n>0$ and $\Delta_t^{k+1}h=0$ for some finite $k$, then $\Delta_t h=0$. A constant first difference on a periodic orbit must vanish, and induction lowers the degree. In particular a mixed difference independent of the starting state gives this result already in a repeated direction, without evenness or normalization. If the **memory** has this property, the account cannot detect the shift or register a tick. The mixed-difference premise is additional.
* [OrderedProbe](OrderedProbe.lean) shows why the type of observable matters. A mixed difference of a function on an abelian group is symmetric. For an alternating biadditive pairing $B$, swapping arguments measures $2B(x,y)$. This separates all nonzero $x$ exactly when the radical and the 2-torsion are trivial. On the finite plane the ordered increment $F(x,y)=x_1y_2$ satisfies the associative cocycle identity. Comparing the two orders against the two coordinate vectors detects every nonzero vector, including at even modulus. Here $F$ is an ordered cocycle whose antisymmetrization is alternating. An explicit ledger satisfies the three principles with inputs given by ordered pairs.

The last example supplies a design for a measurement. It does not derive a Cassels–Tate pairing. The torsion of $E(\mathbb Q)$ and the torsion group $G$ are different objects.

## 2. Analytic equality and the cost of a missing index

The [replayed calculation](prior/comparison.txt) encloses $A$ by reflected Mellin quadrature and $B_0$ by periods and heights. It returns the same four rounded endpoints used by [Separation](prior/Separation.lean) and the upper bound $|A/B_0-1|<3\cdot10^{-132}$. The endpoint membership hypotheses, modular interpretation, saturated basis, period and height normalization are external to Lean. The agreement is compatible with distinct real values.

For $D=A/B_0$, the additional input for the series is

$$
 |D-X_n|\le \frac{17}{16}\left(\frac{33}{256}\right)^{11+2n} D .
$$

This follows for the specified partial sums from the Green expansion in the [conductor-389 study](https://doi.org/10.5281/zenodo.25727719), assuming the area identification. It bounds truncation alone. It does not account for numerical errors in evaluating the moments. We chose the fourth power in $q_n=(80\cdot2^n)^4$ motivated by denominators of pairings of wedges. We have no construction realizing these Green sums by such pairings.

[ExactArea](ExactArea.lean) bounds the scaled tail by $1/64$. The relation $q_{n+1}=16q_n$ prevents a change of nearest-integer branch when consecutive absolute residuals are strictly below $1/17$. The sum $1/32+1/64$ is smaller than this limit. Repeated multiplication by 16 then forces the initial deviation to vanish. A residual exactly at $1/17$ can alternate signs, which explains the strict threshold.

[TightMesh](TightMesh.lean) uses the original endpoints to start this argument. The $1/32$ test on $X_n$ is automatic through 101. At 102 the direct $1/17$ bound on $q_{102}(D-1)$ suffices even though the $1/32$ test need not hold for arbitrary admissible data. This leaves every index from 103 onward.

[MissingIndex](MissingIndex.lean) proves that each of those tests is indispensable **given only the two boxes and the tail inequality**. Omit any $m\ge103$, choose $D=1+1/q_{m+1}$, $A=A_{\rm lo}$, $B_0=A/D$ and set $X_n=D$. These data lie in the boxes. Earlier residuals are at most $1/256$, later residuals vanish, and the residual at $m$ is $1/16$. This artificial sequence need not consist of Green moments. A proof for the actual sequence must exploit more of its structure.

## 3. Arithmetic vanishing without assuming global finiteness

[ShaSide](ShaSide.lean) checks a nonsquare residue in a cubic ring modulo 4 and gives a conditional 2-descent. The local interpretation, sign maps, Selmer upper bound and exactness still require arithmetic input. Each nonzero element of a torsion group implies the existence of a nonzero class of prime order.

[Ordinary389](Ordinary389.lean) counts affine points by direct enumeration for the 26 odd primes below 107. Each satisfies $p\nmid389$ and $p\nmid a_p$, where $a_p=p-\#E_{\rm affine}(\mathbb F_p)$. At 107 there are 107 affine points and $a_{107}=0$. Applying [Stein and Wuthrich, Theorem 12.3](https://wstein.org/papers/mcom2649-iwasawa-alg.pdf#page=32) gives the low-prime vanishing used here. Lean accepts the theorem's restricted implication and vanishing at 2 as premises. The full cited result covers many larger primes too. The cutoff 107 is convenient for this proof. It is not evidence that $G[107]\ne0$.

Two routes then apply. Both assume the [Kummer exact sequence](https://math.mit.edu/~setia/7370sp20.pdf#page=75) for the corresponding level $r$,

$$
0\longrightarrow E(\mathbb Q)/rE(\mathbb Q)
\longrightarrow\operatorname{Sel}_r(E/\mathbb Q)
\longrightarrow G[r]\longrightarrow0 .
$$

1. **Pairing route.** [LocalGrid](LocalGrid.lean) assumes torsion, an alternating biadditive pairing, and divisibility by $p$ of radical elements killed by $p$. For elliptic curves the relevant external input comes from [Cassels–Tate duality as stated by Poonen and Stoll](https://arxiv.org/pdf/math/9911267#page=2). A nonzero $G[p]$ forces at least $p^2$ distinct elements of $G[p^2]$. They may come from a single cyclic group of order $p^2$. The injection is a set map. Each element lifts to a fibre of size $p^4$ at level $p^2$ for the given rank and rational torsion. Hence nonvanishing forces at least $p^6$ elements in the $p^2$-Selmer group. The first joint theorem uses the equivalent strict upper-bound test at all remaining primes.
2. **Parity route.** [Parity389](Parity389.lean) instead uses the parity theorem stated by [Bhargava and Shankar, Theorem 39](https://arxiv.org/pdf/1312.7859#page=29), with root number $+1$ and trivial rational torsion. The Selmer dimension is even. The rank-two Kummer kernel already contributes two dimensions. Thus $G[p]$ has even dimension and, if nonzero, at least $p^2$ elements. This yields the $p^4$ threshold at level $p$ in the second joint theorem. No global finiteness assumption enters this route.

**What remains.** The parity input does not rule out dimension four. We still need a uniform upper bound, or a separate construction controlling every possible exceptional prime. An isolated computation at 107 could remove one case. It cannot replace this quantifier.

## Comparison with an external formalization

The OpenAI source at revision 0364b3e includes [valueE](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P6/Three89/Exact.lean#L21) and [shaE](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P6/Three89/Clearance.lean#L36). Both use the [quotient comparison](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P6/Three89/Calibration.lean#L22). We inspected that dependency in the source. We did not rebuild the external library or import those results. The question here is whether the operational principles and independent inputs suffice without that comparison.

## Reproduction and credits

This supplement accompanies the study by Alejandro Teixeira Muñoz and carries forward its independent calculations. Parallel Codex agents assisted with the arguments, code, formalization and review. OKHAM checked additive rearrangements with Lean verification. It did not supply the analytic or arithmetic premises. The included sources are sufficient for the following checks without access to OKHAM.

Use Python 3 and Lean 4.38.0-rc2 with [Mathlib revision 3b556f8](https://github.com/leanprover-community/mathlib4/tree/3b556f815b813d7d43e156c4ffc2c07abb413ce0). Set LEAN to the executable and LEAN_PATH to absolute compiled library paths. On Linux, in the matching Mathlib checkout, run

~~~sh
export LEAN="$(lake env which lean)"
export LEAN_PATH="$(lake env printenv LEAN_PATH | tr ':' '\n' | while read -r dir; do realpath "$dir"; done | paste -sd:)"
~~~

From the directory containing this guide, run

~~~sh
sha256sum --quiet -c SHA256SUMS
python3 -E -B prior/compare.py > comparison.replay
cmp prior/comparison.txt comparison.replay
python3 -E -B verify.py > verification.replay
tail -1 verification.replay
~~~

The [clean audit](verification.txt) rebuilds 16 modules in a temporary directory, imports them together and checks 86 new theorems plus 52 prior declarations. The permitted logical dependencies are propext, Classical.choice and Quot.sound. Quantified premises remain visible in the theorem signatures. The prior directory contains unchanged prerequisites and the two independent numerical calculations. See [license terms](LICENSE.txt).

