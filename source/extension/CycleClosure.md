# Three cycle observations and one common explanation

[CycleClosure.lean](CycleClosure.lean) treats an exact composition law with errors in the readings. The inputs are two independent marked cycles $e_1,e_2$ in $\mathbb Z^2$, observation of their sum, one common reference, and a scalar character $\chi$ taking addition to multiplication. An arbitrary noncommuting pair of transformations lies outside this model.

## Why pairwise agreement can fail

Label the three proposed readings $a,b,c$ in order. With any abelian coefficient group, the character $\rho_{x,y}(m,n)=x^m y^n$ realizes all three precisely when $x=a$, $y=b$ and $c=ab$. The following three choices always work separately.

| Readings retained | Generator values $(x,y)$ |
|---|---|
| $a,b$ | $(a,b)$ |
| $a,c$ | $(a,c/a)$ |
| $b,c$ | $(c/b,b)$ |

The witnesses may differ across rows. The triple $(1,1,-1)$ therefore gives a minimal inconsistent set of readings on the unit circle. Every proper subset admits a character. The full triple would require $-1=1$. The formal results are **all_pairs**, **together_iff** and **minimal_conflict**.

## A rejection test with bounded errors

For unit phases use the chord distance $d(z,w)=|z-w|$ in the complex plane. Let $u,v,w$ bound the respective distances from $a,b,c$ to the true phases $x,y,xy$. Multiplication by a unit phase preserves distance, so any common fit requires

$$
 |c-ab|\le |c-xy|+|xy-ay|+|ay-ab|\le w+u+v .
$$

An excess rejects a common fit under these assumptions. Passing this check alone need not establish a fit (**closure_bound**, **rejects**). These are deterministic bounds. Measurements with random errors would need simultaneous uncertainty bounds before using this criterion.

## Exact tolerance for the incompatible triple

The special observations $(1,1,-1)$ admit a sharper certificate for every candidate pair $x,y$ of unit phases,

$$
 |1-x|^2+|1-y|^2+|-1-xy|^2=3+|1-x-\overline y|^2.
$$

Expanding the squares and using $|x|=|y|=1$ gives the identity. Consequently $u^2+v^2+w^2\ge3$ is necessary. A common chord tolerance $\varepsilon$ must be at least one, whereas the triangle test yields only $\varepsilon\ge2/3$. Taking $x=y=(1+i\sqrt3)/2$ attains distance one in all three readings. Thus a joint fit exists exactly when $\varepsilon\ge1$ (**square_identity**, **squared_bound**, **sixty_errors**, **uniform_iff**).

The threshold is specific to this triple and this distance. A failed test challenges the conjunction of the readings, error budget, cycle assignment and scalar composition law. It cannot identify which input is at fault.
