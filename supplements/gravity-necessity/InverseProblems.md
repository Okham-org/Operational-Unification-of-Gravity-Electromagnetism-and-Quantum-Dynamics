# Which combinations of measurements identify a physical coefficient?

Five further inverse problems for the three estimates in §§17.36 and 19.3.4. The first is a direct mathematical comparison. The others have different data and unknowns. The external proofs have not been independently checked here.

## 1. Estimability of a contrast

In a real linear model with design matrix $J$, a contrast $l$ is estimable from the means $Jg$ exactly when $l$ lies in the row space of $J$. See [the standard criterion](https://support.sas.com/documentation/cdl/en/statug/66859/HTML/default/statug_intromod_sect042.htm) and [Strang on the fundamental subspaces](https://ocw.mit.edu/courses/res-18-010-a-2020-vision-of-linear-algebra-spring-2020/resources/res-18010-strang-part-1-version-2_mp4/).

Here each row gives a signed exchange across sectors. Ordinary balance gives $J\mathbf 1=0$. A **separate physical law** would require $Jg=0$. Then $g_i=g_j$ for every admissible positive vector exactly when $l=e_i-e_j$ is in the row space. [ExchangeSpan.criterion](ExchangeSpan.lean#L43) gives the result even for an arbitrary set of rows over finitely many sectors. [ExchangeSpan.exact_test](ExchangeSpan.lean#L143) retains the fixed field slope and a strict bound on the static source. The standard linear criterion accounts for the algebra. The construction of a second admissible source with the same prior data connects it to the experiment.

For $u=(1,-2,1)$, $v=(0,1,-1)$, $u+2v=e_1-e_3$. The triple $(1,3/4,1/2)$ obeys the first weighted balance and violates the second by $1/4$. Errors bounded by $\delta_u,\delta_v$ in the two weighted balances imply $|g_1-g_3|\le\delta_u+2\delta_v$. This uncertainty assumes the rows themselves are exact. Uncertain exchange records require an additional error budget.

## 2. Interior recovery from resistor networks

[Johnson](https://arxiv.org/abs/1203.4045) studies recovery in circular planar networks, including nonlinear and signed conductors. The unknowns are edge laws. The observations are boundary relations, and the graph matters. In a simple series connection, positive resistances $R_1,R_2$ give the terminal relation $V=(R_1+R_2)I$. Infinitely many pairs give this same response. A measurement of the intermediate voltage at known nonzero current separates them. In the gravitational case an intermediate energy account can play a similar experimental role only if it is independently calibrated. Repeated transfers along the same row cannot enlarge its span.

## 3. Quantum tomography with prior information

[Heinosaari, Mazzarella and Wolf](https://arxiv.org/abs/1109.5478) ask how prior restrictions on quantum states change the measurements needed to distinguish them. For a finite family of effects, two states are indistinguishable when their difference pairs to zero with every effect under the trace. To infer one quantity, it suffices to show that the quantity is constant on these indistinguishable pairs. The issue here is whether the prepared spin and field data fix a **static** response as well. The two witnesses share the full field record, so even complete knowledge of this preparation leaves the static response open in the product model. A cross-preparation law would restrict the admissible pairs.

## 4. Global rigidity of a framework

[Gortler, Healy and Thurston](https://arxiv.org/abs/0710.0926) characterize generic global rigidity of Euclidean frameworks using stress matrices. Their unknown is an embedding recovered up to rigid motion from prescribed edge lengths. For a simple warning, fix a common edge of two planar triangles and reflect just one free vertex across it. All five prescribed lengths are preserved. For noncollinear triangles the distance between the two free vertices changes. The sixth distance distinguishes the arrangements. The gravitational protocol has a similar design question. Its data describe energy transfers in place of edge lengths. A graph of linked systems alone does not determine the rank of the exchange records.

## 5. Calderón's problem with local data

[OpenAI's preprint, Theorem 1.1](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Smooth-Anisotropic-Uniqueness-in-the-Calderon-Problem-from-One-Boundary-Patch-September-24-2026/build/sections/01-introduction.tex#L54-L69), claims uniqueness for smooth Riemannian metrics in dimension at least three, up to diffeomorphism fixing the measured patch. It assumes equal energy Dirichlet-to-Neumann maps for inputs and observations on a common open boundary patch of a compact connected manifold. We checked the statement against the manuscript. A [three-dimensional Schrödinger preprint](https://arxiv.org/abs/2606.10247) addresses local potential recovery near a boundary point. A [planar preprint](https://arxiv.org/abs/2612.41631) treats bounded positive scalar conductivities with a uniform lower bound under its domain and measurement hypotheses. These are different inverse problems.

The term “one patch” refers to the spatial region accessible to many input functions. A first clock scan and one net energy datum supply a few scalars. They do not determine the operator in these preprints. The natural follow-up is to specify a class of independently varied sources, define the map from each source to all accessible readings, and identify which changes of geometry or calibration preserve that map. The two witnesses in [ThreeRoutes](ThreeRoutes.lean) separate after the second scan. They offer no counterexample to uniqueness from a complete boundary map.
