# Calibrating matter without a known unit increment

Assume positive counts of equally weighted independent constituents in homogeneous sectors, a common positive kinetic coefficient $I$, and the count law of §17.33. Write $R_i=V_i/T_i$ for the matter reading, called `Y` in `PrimitiveCount.Matter`. Then $I R_i=ℏ N_i$ and $R_i/R_o=N_i/N_o$ by `from_weight` and `read_ratio`.

## What the data identify

If exact readings admit a fit, `canonical` gives one unique fit $(I_*,n)$ whose counts have no common divisor greater than one. By `fixed`, every fit is $(kI_*,kn)$ for an integer $k≥1$. Choosing the primitive fit as physically realized requires independent evidence.

Suppose an independent capacity measurement gives $N_o≤B$, with $B≥2$. Each measured ratio lies in a closed interval of width strictly below $1/[B(B-1)]$. Two unequal fractions with different denominators have a nonzero integer cross difference, and their denominator product is at most $B(B-1)$. Equal denominators give separation at least $1/B$. The threshold is sharp at $1/B$ and $1/(B-1)$ by `separation` and `sharp`.

If a fit exists, `normalize` and `bounded` leave exactly the multiples $1≤k≤⌊B/n_o⌋$ of a primitive candidate. Thus $2n_o>B$ forces the actual counts, even without any assumption of physical primitivity (`unique`).

## Synthetic two-preparation test

Suppose the reference preparation has eight independently certified channels, each holding at most one constituent. The correspondence between channel occupancy and the homogeneous sector coefficient would require experimental validation. With $R_1/R_0$ in $[1.395,1.405]$, the candidate $(5,7)$ fits, has $3·5-2·7=1$, and doubling it violates capacity. The theorem `five_seven` proves uniqueness without an upper bound on the second count.

A calibrated absolute reading then gives $I=5ℏ/R_0$. With the additional gravitational correspondence $c^2χ=8πGI$, this gives $G=c^2χR_0/(40πℏ)$ by `calibrate`. For an interval on $R_0$, `interval` propagates bounds with fixed nonnegative $χ$. The count inference uses no $G$. A ratio alone cannot fix a dimensional scale.

Three auxiliary integer rewrites enter the contrast calculation. The general identifiability and calibration proofs are separate Lean arguments importing `ActionDensity`.
