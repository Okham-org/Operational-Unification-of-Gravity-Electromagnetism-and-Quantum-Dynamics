# Receiver alignment with stable unknown zeros

For repeated calibrated delivered energy $E>0$, stable positive gains, stable additive zeros and complementary fractions $p_i\in[0,1]$, write $X_i=a+k_AEp_i$ and $Y_i=b+k_BE(1-p_i)$. The zeros cancel in differences. Two distinct splits define a negative-slope affine line; a third reading must satisfy

\[
(Y_2-Y_1)(X_3-X_1)+(X_1-X_2)(Y_3-Y_1)=0.
\]

The exact pairs $(2,6),(6,2)$ imply $X+Y=8$ and equal gains, but $(3,4)$ has sum 7. Their gain scale remains unidentified: at $E=4$, both $(k_A,k_B,a,b)=(2,2,0,0)$, with splits $1/4,3/4$, and $(1,1,2,2)$, with splits $0,1$, reproduce the first two pairs.

## Independent bounded errors

If each reported coordinate has error at most $ε ≥ 0$, the exact threshold for any stable positive-gain affine line through all three error boxes is **$ε ≥ 1/4$**. Normalize its positive coefficients to $u,v>0$, $u+v=1$. The three reported levels are $6-4u$, $2+4u$, $4-u$; their range is at least $1/2$, attained at $u=v=1/2$. Each level can move by at most $ε$, so coincidence requires $2ε ≥ 1/2$. At equality, corrected points $(7/4,23/4)$, $(23/4,7/4)$, $(13/4,17/4)$ all sum to $15/2$, proving sharpness. The spread is bounded below by the maximum of $2-3u$ and $5u-2$. Its minimum of $1/2$ occurs only at $u=1/2$. Consequently, at the exact threshold every feasible line has equal gains. Larger error boxes admit nearby slopes.

## A second calibrated delivered energy

Let another reading $z'=(X',Y')$ use known delivered $E'\ne E$, with the same gains and zeros. Set $n=(Y_2-Y_1,X_1-X_2)$ and $\Delta=n\cdot(z'-z_1)$. Exact data give

\[
k_A=\frac{\Delta}{(E'-E)n_x},\qquad k_B=\frac{\Delta}{(E'-E)n_y}.
\]

The first two splits must differ; inferred gains must be positive, and common zeros and fractions in $[0,1]$ must exist. For example, with $E=4$, $E'=8$, the first two pairs above and $z'=(4,12)$, zero offsets give both gains 2. Individual zeros remain underdetermined. Calibration uncertainty, changing delivered losses, zero or gain drift, and small energy or split separations limit this inversion. These algebraic controls do not establish a measured gravitational coupling.

## Checking the model

The symbols `a,b` in [Robust.lean](Robust.lean) are the reciprocal gains $1/k_A,1/k_B$. The Lean names `u,v` in the physical model denote the stationary offsets. For exact corrected readings verify that the weighted sum minus energy is the same constant $C$ in every preparation. Stationary offsets with nonnegative deposits exist exactly when $C$ is at most the sum of the two minima weighted by the reciprocal gains. See `offset_criterion`. The two individual zeros can still be undetermined.

The following commands run from the source directory. Use Lean 4.38.0-rc2 with compiled Mathlib and its dependencies on the Lean search path.

~~~sh
python3 -B receivers/check.py
lean -j2 -DwarningAsError=true receivers/Robust.lean
~~~

The Python control checks the minimum spread, an attaining sample and a second-energy example with exact fractions. The ten Lean statements cover projection (`row_iff`, `joint_iff`), the test for physical offsets (`offset_criterion`), the affine threshold (`threshold`), loss of scale (`rescale`), inversion (`identify`, `interpolate`), the equal-gain boundary (`boundary`) and the nonnegative-deposit threshold (`on_line`, `physical_threshold`). Each statement has an axiom report. These calculations are conditional on the specified response model.
