# A counted intervention and the field coefficient

[Formalization](ActionDensity.lean) · [Integer checks](../identities/Arithmetic.lean)

## Assumptions

At the common preparation event $r=1$, take a homogeneous physical volume $V$ and the coefficient $\varepsilon$ of the normalized state action per unit volume in one sector. Supply a count $N$ of independently additive, equally weighted constituents. Assign the coefficient $\hbar$ to one constituent. Then $\varepsilon V=A(N)=N\hbar$ by additivity (**extensive**). This postulate concerns the coefficient of a term in the action. It places no integrality requirement on the action accumulated along an arbitrary path. It must apply separately to each equivalent sector if the twelve-sector source is used.

Sections 17.15–17.17 specify a comoving density and the sum of twelve stresses. Section 17.22.2 uses a unit coordinate cell to track work. None of these fixes a physical occupation count by normalizing the state. The new postulate and its physical implementation remain to be tested.

## What the count adds

Given $T=g/d$, **density** and **joined** give $I=\hbar NT/V$ and the volume-weighted rule for disjoint samples at common $T$. Two preparations sharing the same positive $I$ obey **difference**,

$$
I\left(\frac{V_2}{T_2}-\frac{V_1}{T_1}\right)=\hbar(N_2-N_1).
$$

If the change in each sector is independently certified as one, the positive difference $\Delta(V/T)$ recovers $I=\hbar/\Delta(V/T)$ before any gravitational equation is used. **infer** adds the SI matching condition in NewtonBridge and yields $G=c^2\chi\,\Delta(V/T)/(8\pi\hbar)$. At fixed $V$ this requires measuring a change of $1/T$ in a calibrated unit. A passive subdivision that leaves the density fixed supplies no independent count. A change of basis or of the norm of the spinor does not establish a physical intervention.

Even when the field coefficients differ, **signal_iff**, **counted** and **single** give

$$
Y_i=\frac{c^2\chi_i V_i}{8\pi\hbar T_i}=G N_i,\qquad
N_2=N_1+1\ \Longrightarrow\ G=Y_2-Y_1.
$$

The interpretation presumes the same $G$ across runs. Repeated interventions give an independent test of the spacing. The model supplies neither an experimental method of producing the increment while preserving the matter law nor a calibration of the physical volume.

## What remains free

* For a finite positive family of exact $Y_i$, **commensurable** characterizes the existence of a common positive $G$ and positive integer counts by rational ratios $Y_i/Y_o$. A common denominator gives a constructive solution.
* **replicate** preserves the data under $(G,N_i)\mapsto(G/k,kN_i)$ for any positive integer $k$. If a finite signed integer combination of the true counts equals one, **integer_sum** and **primitive** show that all alternative positive couplings are exactly $G/k$. Knowing such a combination in advance is extra information.
* **finite_precision** handles an absolute tolerance $\delta>0$ on $Y$. With unbounded counts, every $0<G\le\delta$ works to that accuracy for any positive data. Taking $N_i=\lceil Y_i/G\rceil$ gives $Y_i\le G N_i<Y_i+\delta$. Approximate commensurability alone has very little discriminatory power.
* Even if counts are known, **rescale** permits $T\mapsto bT$, $V\mapsto b^3V$, $I\mapsto I/b^2$, $G\mapsto b^2G$ for $b>0$. This preserves $V/(cT)^3$ and the gravitational matching condition. An external dimensional calibration is indispensable for a numerical value of $G$ in SI units.

## Verification scope

The fourteen theorems on the conditional model were written and checked directly in Lean with NewtonBridge imported. No physical data enter these proofs.
