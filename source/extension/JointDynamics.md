# A simultaneous scalar test of the equatorial preparation

[JointDynamics.lean](JointDynamics.lean) treats the leading coefficients in the original $(u,z)$ orientation. The experiment has equal consecutive intervals, unit initial scale, unit field amplitude and unit initial field-direction rate. Keep the wave number $k$ free. Let $p$ be the initial radial velocity of the field and put $C=1+k^2+p^2>0$. Here $C$ denotes the energy factor, distinct from the interval factor in [OrderFamily](OrderFamily.md). Write $P=u'z'=-4mg$ in the calibrated clock, $R=d\mathcal R/d\beta|_0$, $M$ for the signed determinant coefficient and $J$ for the joint probability coefficient.

## One preparation

The scalar hypotheses with unknown initial scale slope $L$ and coupling $\kappa$ are

$$
L^2=2\kappa C,\qquad M=P(p-L),\qquad 16J=M^2,\qquad R=-6\kappa P.
$$

For $P\ne0$, a solution with $\kappa\ge0$ exists **if and only if**

$$
3(pP-M)^2+CPR=0,\qquad 16J=M^2.
$$

The reconstruction gives $L=(pP-M)/P$ and $\kappa=-R/(6P)$. The action assumes $\kappa>0$, which adds $PR<0$. Equality $PR=0$ at nonzero $P$ describes the limiting scalar control.

If the sign was discarded, put $A=3(pP)^2+48J+CPR$. Expanding the first equation gives $A=6pPM$. The equivalent unsigned test is

$$
J\ge0,\qquad A^2=576(pP)^2 J.
$$

When $pP\ne0$, the independently measured curvature slope fixes $M=A/(6pP)$. At $p=0$ the condition reduces to $48J+CPR=0$ with $J\ge0$ and the two signs remain admissible if $J>0$. At $P=0$ the separate test is $M=J=R=0$, with $M$ omitted in the unsigned case. Dividing by $P$ in that limit would give an invalid test.

For $P=-56$, $p=1$, $C=11$ and $J=784$ there are two alternatives. The pair $(L,M)=(-1,-112)$ gives $\kappa=1/22$ and $R=168/11$. The pair $(3,112)$ gives $\kappa=9/22$ and $R=1512/11$. The intensity alone cannot select between these alternatives.

## A signed velocity pair

Prepare $p=+h$ and $p=-h$ at fixed $P$, $k$, $\kappa$ and the same geometric branch. The two energies coincide because the velocity enters $C$ quadratically. Only the field velocity is changed. This differs from reversing the whole generator in the precession control. For $hP\ne0$, define

$$
d=\frac{4(J_--J_+)}{P^2h}.
$$

The same scalar solution exists for both preparations with $\kappa\ge0$ if and only if

$$
J_++J_-=\frac{P^2(h^2+d^2)}8,\qquad 3Pd^2+CR=0.
$$

These equations reconstruct $L=d$, $\kappa=d^2/(2C)$ and both signed determinants $M_\pm=P(\pm h-d)$. Their difference is $M_+-M_-=2Ph$. Again impose $PR<0$ to retain strictly positive coupling. For $P=-56$, $h=1$, $k^2=9$, $L=2$ and $\kappa=2/11$, the model gives $J_+=196$, $J_-=1764$, $M_+=56$, $M_-=168$ and $R=672/11$.

The tests concern existence of real scalar parameters in the stated initial relations. Constructing a history that realizes the inputs, preparing both branches consistently, collecting enough joint counts, and measuring curvature independently of the fitted state are separate requirements. Substituting a curvature slope computed from the same fitted parameters would check algebraic consistency alone.
