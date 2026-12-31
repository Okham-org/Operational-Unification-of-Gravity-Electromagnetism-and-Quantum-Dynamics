# Can weighted balance fix the leading coefficient of 389a1?

Research note for Appendix B.1 of *On the Relational Foundations of Physical Reality* and the [conductor-389 study v0.3](https://doi.org/10.5281/zenodo.25727719). This supplement tests the independent approach to the leading coefficient. It is not peer reviewed.

## Abstract

We ask whether the operational axioms, composition and a second, weighted conservation law determine

$$
D=\frac{L''(E,1)}{2\Omega_E\operatorname{Reg}(E)},\qquad
E:\ y^2+y=x^3+x^2-2x.
$$

They determine relative weights in the model tested here. A common scalar survives even with two independent transfers, every conservative contrast, the finite-place cancellations and the interval constraints from both numerical meshes. We exhibit two distinct positive scalars satisfying the same constraints. We also obtain a sharp denominator criterion from the more precise area and height calculation. In a proposed reconstruction from the degree-97 winding data, integrality at one position **after multiplication by 97** is necessary and sufficient for equality in the given interval. Plain integrality is impossible. The arithmetic origin of the required denominator is open.

**Read first** — [joint theorem](Cross389.lean#L30), [two candidates at working precision](Full389.lean#L74), [single-position test](Cross389.lean#L50), [controls](controls.txt), [Lean reports](verification.txt).

## 1. Which statements follow from composition?

Take the operational account from [Modelos](prior/Modelos.lean#L32) and the [parallel construction](prior/CompositionLimits.lean). Two actual moves in the construction have records $(-1,1,0)$ and $(0,-1,1)$. Their span is the whole plane of vectors whose entries sum to zero. A weighted reading that vanishes on that plane must have three equal coefficients.

The proposed arithmetic interpretation supplies the factors $9,81,M^2$, where

$$
M=187022866628199982766488387.
$$

The degree-three and degree-nine ratios concern the subfields of conductor 37. The degree-97 ratio concerns a different field of conductor 389. These are the earlier field-relative normalizations with the order of the Tate–Shafarevich group omitted. The full real period and the saturated rank-two height lattice are inputs. Here we test the consequences of those normalizations. They are not derived from the operational axioms.

[Operational389.classify](Operational389.lean#L30) shows exactly which readings are compatible with positive balance when the first normalized coefficient is called $D$,

$$
D>0,\quad C_3=9D,\quad C_9=81D,\quad C_{97}=M^2D.
$$

Using the raw coefficients as the weights would violate balance even at $D=1$. The normalized weights give the functional $x\mapsto D\sum_i x_i$. It vanishes on **every** internal record for every $D>0$. An external, independently calibrated unit response on one record with nonzero total would identify the scale. An arithmetic construction of such a response is still needed.

A tempting alternative is to compose the two cubic steps in the degree-nine tower. [Cross389.tower](Cross389.lean#L72) separates ratios from absolute values,

$$
\frac{C_9}{C_3}=\frac{C_3}{D}=9,\qquad
C_9D=C_3^2,\qquad
C_9=C_3^2\ \Longleftrightarrow\ D=1.
$$

The base contribution is counted twice in the square. Dropping the base from the left already imposes the answer.

## 2. Why all 98 directions still leave one scalar

In the **separate** compositum at auxiliary conductors 971 and 1553, label the characters by the plane over the field of 97 elements. The 98 lines have 96 nonzero indices each. All 9,408 nonzero indices occur once. The trivial index occurs 98 times. Consequently

$$
\sum_{\text{lines }L}\mathbf 1_L=\mathbf 1_{\rm plane}+97\mathbf 1_{\{0\}} .
$$

[TwistBalance](TwistBalance.lean) proves this counting identity over any finite field with the corresponding cardinality. A multiplicity vector $x$ reads a sum of log magnitudes. Hold every nontrivial entry fixed and replace the trivial entry by $\log D$. For two multiplicity vectors $x,y$, subtracting the contrast at $D'$ from the contrast at $D$ gives

$$
(x_0-y_0)(\log D-\log D').
$$

All identities between equal multiplicity vectors survive this change. Even an arbitrary list of nontrivial amplitudes leaves the same ambiguity in [Cross389.joint](Cross389.lean#L88). This is a result about the information in the additive identities. A measured absolute value with unequal trivial multiplicities would carry additional information. For context on representation relations and Artin formalism see [Bartel and Dokchitser](https://arxiv.org/abs/1103.2047) and [Dokchitser, Evans and Wiersema, §2.5](https://arxiv.org/pdf/1905.04282#page=9). The Lean calculation uses finite sums. The identification of analytic leading terms with this representation model is a separate assumption.

## 3. A sharp numerical separation bound

### Four separately rounded endpoints

The [independent comparison](prior/compare.py) evaluates the reflected Mellin integral $A$ and the product $B_0$ of period and regulator on separate paths. The four outward-rounded bounds in [Separation](prior/Separation.lean) enter Lean as hypotheses. They are checked against the interval programs. These programs depend on the modular and height formulas, tail estimates and basis normalization of the earlier study.

For any $D=A/B_0$ in this rectangle,

$$
|D-1|\le r=1-\frac{A_{\rm lo}}{B_{0,\rm hi}}
\simeq 2.062381101168\,10^{-132}.
$$

For $X=M^2D$ define $B$ as the largest integer satisfying $BM^2r<1$. The exact value is

~~~text
13862503244035675567560353359126083633113903414216756725377044148689304873133571
~~~

This improves the previous denominator threshold $7\,834\,361\,575\,178\,698\,537$ by a factor of approximately $1.77\,10^{60}$. It uses the more precise four endpoints. The weighted balance does not itself improve numerical precision.

[Sharp389](Sharp389.lean) proves that any integer $1\le d\le B$ with $dX\in\mathbb Z$ forces $D=1$. Equivalently, if $3uX$ and $-38vX$ are integers for positive integers $u,v$, the bound $\gcd(3u,38v)\le B$ suffices. Existence of either certificate in this range is unproved for the actual curve.

The threshold for $X$ is optimal with these independent endpoints. Lean verifies the alternative

$$
D_* = 1-\frac1{(B+1)M^2}.
$$

The choice $A=A_{\rm lo}$, $B_0=A_{\rm lo}/D_*$ lies in the same rectangle. The least positive clearing factor of $M^2D_*$ is exactly $B+1$. The alternative is a numerical witness about the given constraints. We make no claim that another elliptic curve, modular form or analytic continuation realizes it.

### Working precision and the effect of rounding

The programs compute intervals on a grid of $10^{-450}$ before displaying multiples of $10^{-135}$. Forming the ratio first and rounding later preserves more information. In particular, [the directly calculated interval excludes the preceding witness](Full389.lean#L71). Its displayed bound is $2.061\times 10^{-132}$. This matters when asking for the largest possible clearing factor.

[Full389](Full389.lean) uses all six endpoints of $A$, $B_0$ and their directly computed ratio on the finer mesh before display rounding. The [checks](checks.py) recover those six integers from the two calculation paths and verify that each finer interval lies inside the corresponding coarser one. These endpoints are numerical inputs to the proof. At this precision the radius is approximately $2.060761019147\times 10^{-132}$. The exact cutoff $B_{\rm fine}$ is

~~~text
13873401350153901058456831278227516194281947968329278601328125210868580924850907
~~~

[Uniqueness](Full389.lean#L54) holds for a positive clearing factor at most $B_{\rm fine}$. [The new witness](Full389.lean#L74) is

$$
D_{\rm fine}=1-\frac{1}{(B_{\rm fine}+1)M^2}.
$$

It lies in the directly computed interval and has a representation using the unrounded numerator and denominator intervals. Both it and 1 satisfy the same [operational comparisons](Full389.lean#L79). Its [least clearing factor](Full389.lean#L91) for $M^2D_{\rm fine}$ is exactly $B_{\rm fine}+1$. The numerical cutoff changes with the endpoints. The ambiguity survives.

## 4. A single-position test using the 97 winding coefficients

The [winding calculation](winding/paper_v_base_change_certificate.py#L46) returns 97 integers $a_i$ with sum zero. The multiplication determinant modulo the cyclotomic polynomial is $97^3M^2$. The numerical program checks all 97 entries as exact integers against the entries in [Cross389](Cross389.lean#L15). Lean checks its sum. These are **order-zero** winding data. Our missing real coefficient is an **order-two** quantity.

We test a specific proposal. Preserve all relative readings $\sum_i x_i a_i$ for real $x$ with $\sum_i x_i=0$, and prescribe a new total $X=M^2D$. [SpectralAnchor.forced](SpectralAnchor.lean#L40) proves that the only possible real vector is

$$
f_i=a_i+\frac{M^2D}{97}.
$$

With this definition the total is an input. Simply evaluating this formula can never certify an independent arithmetic reconstruction. The gain is a precise obstruction for any proposed reconstruction satisfying these two requirements.

[SpectralAnchor.lattice](SpectralAnchor.lean#L92) gives, for every position and every $1\le d\le B$,

$$
\boxed{d f_i\in\mathbb Z\quad\Longleftrightarrow\quad D=1\ \text{and}\ 97\mid d.}
$$

Indeed $df_i\in\mathbb Z$ implies $dM^2D\in97\mathbb Z$. The sharp interval forces $D=1$. Now $M\equiv -1\pmod{97}$, so $M^2\equiv1\pmod{97}$. This proves necessity of the factor 97 and also gives the converse. Even one integral coordinate would contradict the box. At $D=1$ all coordinates have fractional part $1/97$.

There is an important limitation. Since $97f_i=97a_i+M^2D$, the [test with multiplier 97](Full389.lean#L101) is exactly equivalent to $M^2D\in\mathbb Z$ even before using any bounds. The single-position formulation offers a target for a construction. It supplies no additional arithmetic evidence by itself.

The independent task is to construct a comparison with the real leading term that controls the denominator of **one** coordinate. Averaging 97 integers would have the right denominator. The missing step is identifying such an average with the required order-two coefficient by an arithmetic argument. Defining it by the target, or assuming the desired integrality of $M^2D$, would be circular.

## 5. Two other ways to test the missing information

**Local comparison.** The previous affine differential calculation gives a zero sum of its local log shifts. [LocalAnchor](LocalAnchor.lean) shows why equality at all finite places allows a discrepancy $n\log D$ at the real place for $n$ copies, preserving additivity. One sufficient condition is an independently derived summable envelope of local errors with arbitrarily small cost per copy. Another is a total discrepancy in $\frac12\log(2)\mathbb Z$ for a positive number of copies at most $10^{70}$ under the earlier precision bound. No such restriction on the real discrepancy is supplied by the differential factors.

**Repeated observations.** The two within-pair differences are $72D$ and $41M^2D$. Their integer coefficients are coprime. [LevelBridge](LevelBridge.lean#L109) proves a criterion requiring only $0<D<2$ as a prior. For each pair let a fixed offset be unknown, and require the repeated difference plus this offset to lie within strictly less than $1/6$ of an integer on a set of counts whose differences cover all positive integers. Subtracting readings cancels the offset. This forces both differences to be integers and hence $D=1$. Every finite list with positive tolerance can still accept alternative scales arbitrarily close to one. The infinite repetition condition remains unproved.

## 6. Conclusions and reproduction

[Cross389.reduce](Cross389.lean#L30) proves that the stipulated combined constraints are satisfied exactly by scalars in the numerical rectangle. The full operational laws and transfer span, a choice of additive local weights agreeing at every finite place, and the proposed interpolation all coexist for both $1$ and $D_*$ in the rounded rectangle. With the full constraints, replace $D_*$ by $D_{\rm fine}$. This countermodel tests the stated inference. It neither disproves BSD nor exhausts the arithmetic of 389a1. The curve-specific equality and the separate question of triviality of the Tate–Shafarevich group remain open **by this independent method**.

The highest-value test for a new construction is to identify the order-two trivial component without importing its expected value. Check its normalization against the degree-97 determinant and the real height lattice. The denominator test in §4 is then decisive. More homogeneous relations that preserve the multiplicity of the trivial component cannot remove the ambiguity.

**Files.** Eight new modules use 91 existing Lean modules from the operational and source-exchange studies, the exactness study and the independent Mellin calculations. Earlier proof files have been copied unchanged, with namespaced subfolders preserved. The new proofs import no external BSD proof. [Lean version](lean-toolchain), [dependencies](dependencies.json), [earlier licenses](LICENSE-v0.5) and [BSD terms](LICENSE-bsd.txt) are included.

Run from this directory with Python 3.10 or later. Set LEAN to an absolute executable path for Lean 4.38.0-rc2 or place lean on PATH. Set LEAN_PATH to the colon-separated absolute build paths of the specified Mathlib revision and its dependencies.

~~~sh
sha256sum --quiet -c SHA256SUMS
python3 -I -B checks.py
python3 -I -B verify.py
~~~

Compare [controls](controls.txt) and the [formal audit](verification.txt). The reference run built 90 earlier modules in an empty work directory, then checked their source bytes and built the remaining prerequisite and eight new modules there. It imported the new modules together and audited 63 theorem declarations. The supplied verifier performs the entire build in one pass. Its permitted foundations are propext, Classical.choice and Quot.sound. These checks cover formal deductions from stated inputs.

OKHAM supplied bounded integer rearrangements for selected additive comparisons. Accepted steps were checked in Lean. Searches that reached their limits supply no conclusion. Codex and three parallel agents wrote the real and arithmetic proofs separately. No private service or credentials are required to reproduce the mathematical results.
