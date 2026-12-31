# What can clock comparisons establish about static gravity?

Start with [ThreeRates.joint](ThreeRates.lean). Three trials preserve the energy history at each of two sites and the reference reading. Each trial satisfies the [operational postulates](../../lean/Modelos.lean). Set the reference rate and link weight to one and identify the remote energy with a load $q=2\log 2$. The identification is an extra calibration.

| Assumed response | Unique positive remote rate |
| --- | --- |
| $\log N=-q$ | $1/4$ |
| $N-1=-qN$ | $1/(1+2\log 2)$ |
| $\log N=-qN$ | $1/2$ |

The rates increase strictly down the table. The operational history therefore leaves the response law open.

## From comparisons to a network equilibrium

[RelationalLaw.classify](RelationalLaw.lean) assumes a rule for converting the second increment into the first clock's units before addition. The rule $J(x+y)=J(x)+e^xJ(y)$ forces $J(x)=J(\log 2)(e^x-1)$. Local balance then gives the middle response on one link. On the finite network the corresponding equations are

$$
(b_i+q_i)N_i+\sum_j w_{ij}(N_i-N_j)=b_i.
$$

Weights, loads and links to the unit reference are nonnegative. Every nonempty set has a positive outgoing link or a positive link to the reference. Under these conditions the rates exist uniquely and lie in $(0,1]$. Reciprocal weights give a minimum principle. Let $A$ denote the operator on the left at zero load. With reciprocity and a nonzero load, the normalized rate vector cannot also satisfy $A(\log N)_i=-q_iN_i$. This second law reduces to the last row of the table on a unit link.

The two network laws agree to first order whenever both equilibria exist. Let $Ap=q$ and assume $p_i\le M$ everywhere. At load $tq$, $t\ge0$, [RelationalLaw.ratio_error](RelationalLaw.lean) bounds the error for either equilibrium by

$$
\left|\log(N_j/N_i)+t(p_j-p_i)\right|\le t^2M^2.
$$

## Testing a static field equation

[StaticObstruction.no_reader](StaticObstruction.lean) shows why the temporal data alone are insufficient. Two metrics agree on the stationary clock ratios and fringes. At the reference point they also agree on the metric and its first derivatives, the temporal tides, the scalar curvature and the time-time Einstein component. Their contracted Einstein tensor squares are 24 and 26.

[ClockGravity](ClockGravity.lean) uses a controlled quarter-turn pulse for the signed time response. [EchoGravity.plane_read](EchoGravity.lean) uses a second protocol based on local signal returns. Together these determine the temporal tidal form and the spatial curvature form in the same static frame. Each symmetric form uses three axes and three pair sums. Readings involve derivatives or limits. Calibration of propagation, the chart identities, the static curvature blocks and a common frame are hypotheses.

[TensorLaw.classified](TensorLaw.lean) selects the trace coefficient within a specified tensor family by requiring zero divergence for all allowed metric third derivatives. [EchoGravity.tensor_iff](EchoGravity.lean) gives a pointwise equivalence between a componentwise source test on the reconstructed tensor and the Einstein equation in this setting. The source law, the couplings and the existence of a global solution remain additional physical questions.

## Reproduction

The [index](roots.tsv) lists 107 theorems including auxiliary lemmas in six new modules. The [build plan](batch.json) selects 22 existing modules, including [Radiation from the source study](../relational-sources/Radiation.lean). Use the full archive structure and the [main toolchain instructions](../../README.md). Run from the extracted source root on Linux with Python 3.9 or later and assertions enabled.

~~~sh
python3 -B reconstruction/relational-gravity/verify.py --records-only
python3 -B reconstruction/relational-gravity/verify.py
~~~

The first command checks inputs, the index and the [archived proof reports](proofs.txt). The second also rebuilds in a fresh directory, checks the exported proof bodies and invokes the default Lean kernel. It needs Lean 4.38.0-rc2, leanexport and leanchecker on PATH and absolute Mathlib and dependency build paths in LEAN_PATH. Supply a stack hard limit of at least 400000 KiB or unlimited. The [release replay](replay.txt) records this second check.
