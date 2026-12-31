# Curvature response and the choice of gravitational law

[Declaration index](roots.tsv) · [Lean audit](verified.txt)

This supplement supports Sections 17.32.1 and 19.4–19.4.3. All 23 declarations are conditional mathematical statements. Each stress history is held fixed across the candidate theories. The stress histories may differ between the two preparations.

| Module | Inputs | Verified consequence |
| --- | --- | --- |
| [MatterResponse](MatterResponse.lean) | Prepared state, energy functions and first derivatives in an arbitrary regular common parameter | The trace contrast per unit field amplitude is 24 times the spin response times the work density. The Einstein trace with a constant offset separately gives an intercept and an estimate of G. The finite contrast removes a shared offset and gives no estimate when the trace difference vanishes. |
| [GravityContrast](GravityContrast.lean) | Smooth reference data, the trace identity, homogeneous wave operator and candidate quadratic trace | The curvature derivatives, crossing relation, opposite-branch exclusion and correction to the inferred slope. |
| [MetricLocal](MetricLocal.lean) | The two trace and temporal equations at zero curvature, distinct squared expansion rates and a common nonzero curvature velocity | Elimination of the first four Taylor data. A second theorem proves uniqueness for the homogeneous residual equation from zero data. |
| [MetricInterval](MetricInterval.lean) | The crossing equations, differentiability of the scalar law, a regular curvature crossing and the residual evolution equation on an interval | The function equals the specified linear function throughout some open interval of curvatures containing zero. |

Use the same Lean 4.38.0-rc2 and prebuilt Mathlib environment as in [the normalization guide](../normalization/README.md). From this directory run the following in a fresh shell with the Lean executable on PATH and LEAN_PATH set to dependency libraries. A temporary build directory keeps the distributed sources unchanged.

~~~sh
set -eu
build=$(mktemp -d)
export LEAN_PATH="$build:$LEAN_PATH"
for module in MatterResponse GravityContrast MetricLocal MetricInterval
do
  lean -j2 -DwarningAsError=true -o "$build/$module.olean" "$module.lean"
done
lean -j2 -DwarningAsError=true Audit.lean > "$build/audit.txt"
cmp verified.txt "$build/audit.txt"
~~~

The supplied [audit](Audit.lean) imports all four modules together and queries the axioms of every indexed theorem. The observed dependencies are contained in propext, Classical.choice and Quot.sound. For the metric comparison Lean starts from the indicated equations and regularity. Deriving these equations from a covariant action, the scalar-tensor comparison and the example of reconstruction with only one history are outside this batch. The physical references are [82] and [83] in the manuscript. A local functional identity with the original stresses does not by itself specify the common multiplicative normalization or validate a measured value of G.
