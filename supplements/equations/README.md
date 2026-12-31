# Three estimates of the gravitational coupling

[Full-resolution PNG](equations-v5.png) · [Vector PDF](equations-v5.pdf) · [LaTeX source](equations-v5.tex) · [Lean audit](verification.txt)

[![Three conditional estimates using flux and spin, the cost of loading a source, and stationary clocks. The last line predicts the second clock scan.](equations-v5.png)](equations-v5.pdf)

## Read the comparison

The gold column uses flux and spin in an expanding field model. The teal column uses a charged two-level clock at two radii in each of two stationary exteriors. The violet calculation measures how the cost of one additional input depends on an earlier one. It uses the same stationary source states as the clock comparison.

The signed mixed difference $C_w$ is the cost of adding $a_2$ after $a_1$, minus the cost of adding it directly at load $w$. The main paper writes $q,U,N,R$ for the source variables. The plate writes $w,U_s,N_s,R_s$ to distinguish them from electric charge, the spin derivative, the scan rates and the clock ratios. Both inputs must be positive. The radius $R_s$ stays fixed while loading. It can differ from the inner scan radius $r_A$.

The [response theorem](https://github.com/Okham-org/Operational-Unification-of-Gravity-Electromagnetism-and-Quantum-Dynamics/blob/2d38031e12a363ba346dd772a94bf8d7c36c32b1/source/response/PacketResponse.lean) assumes differentiability, marginal calibration $U_s'=N_s>0$, and independence of $C_w$ from the initial load for **all** admissible packets. Together these give the pair coefficient $k_s$ and the law $\Delta(N_s^2)=2k_s\Delta U_s$. Here $\Delta(N_s^2)=N_{s,2}^2-N_{s,1}^2$. The [surface calculation](https://github.com/Okham-org/Operational-Unification-of-Gravity-Electromagnetism-and-Quantum-Dynamics/blob/2d38031e12a363ba346dd772a94bf8d7c36c32b1/source/response/ClockSelection.lean) uses matched, normalized static spherical vacuum exteriors with zero cosmological constant. It gives

$$
\Delta\mu=K_{\rm pair}\Delta U_s,\qquad K_{\rm pair}=-R_s k_s .
$$

For the net transfer $\Delta U_s=\Delta E_\infty\ne0$, all three entries of the main line have units of length per energy. Equality with $G_\Phi/c^4$ is a proposed experimental test. The question marks matter. Source and clock agree algebraically under the matching assumptions, so the two comparisons with the field are then equivalent. The experiment needs independently obtained input, energy and clock records. Inferring the cost from a shell formula containing the desired coupling would make the comparison uninformative.

The dimensionless line uses $\mathcal K_{\rm pair}=(h_{\rm P}f_*^2/c)K_{\rm pair}$. The final forecast uses the field estimate, the net transfer and **only the first scan**. The second spacing is reserved for testing it. The Planck-length bound refers to the specified single-probe design. It does not impose a universal minimum length.

See [the preprint](https://github.com/Okham-org/Operational-Unification-of-Gravity-Electromagnetism-and-Quantum-Dynamics/blob/2d38031e12a363ba346dd772a94bf8d7c36c32b1/On_the_Relational_Foundations_of_Physical_Reality_v0.25_Public.pdf), §§16.10.3–5, 17.36–17.36.3, 18.9.5 and 19.3.4.

## Check the displayed algebra

| Source | Scope |
| --- | --- |
| [PlateAudit](PlateAudit.lean) | Field and clock expressions, phase-independent visibility, conversion from zero spacings, prediction of a withheld scan |
| [PlatePlanck](PlatePlanck.lean) | Reference scaling and the positive-coupling bound for the stated probe |
| [PlateSource](PlateSource.lean) | Quadratic response, surface matching, three-way normalization and rescaling of the reference frequency |
| [PlateLink](PlateLink.lean) | The same exterior states and energy record in the source and clock calculations, conditional identifiability and the withheld scan |

The [audit](verification.txt) compiles 69 modules and checks the logical dependencies of all 29 plate theorems. The Lean files check implications for the hypotheses in their signatures. They do not verify instrument feasibility or agreement with experimental data.

Use the [public Lean environment](https://github.com/Okham-org/Operational-Unification-of-Gravity-Electromagnetism-and-Quantum-Dynamics/blob/2d38031e12a363ba346dd772a94bf8d7c36c32b1/source/README.md#check-the-formal-results) for Lean 4.38.0-rc2 with matching compiled Mathlib. Set LEAN to the executable and LEAN_PATH to absolute compiled library directories. From the repository root run

~~~sh
(cd supplements/equations && sha256sum --quiet -c SHA256SUMS)
python3 -E -B supplements/equations/verify.py source
~~~

For typesetting, use Tectonic with Liberation Serif and Noto Sans Display installed. Render the single PDF page with Poppler. From this directory use a separate output directory to keep the archived files intact.

~~~sh
mkdir -p build
tectonic --outdir build equations-v5.tex
pdftocairo -png -singlefile -r 144 build/equations-v5.pdf build/equations-v5
~~~

The figure and guide are licensed under CC BY 4.0. Original code is covered by the [repository license](https://github.com/Okham-org/Operational-Unification-of-Gravity-Electromagnetism-and-Quantum-Dynamics/blob/2d38031e12a363ba346dd772a94bf8d7c36c32b1/LICENSE).
