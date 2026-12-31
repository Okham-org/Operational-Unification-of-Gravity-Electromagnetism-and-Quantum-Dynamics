# Which genera can carry two observed operations?

Assume the usual presentation for a connected closed orientable surface of genus \(g\),

\[
\Pi_g=\langle x_1,y_1,\ldots,x_g,y_g\mid\prod_{i=1}^{g}[x_i,y_i]=1\rangle,
\quad [x,y]=xyx^{-1}y^{-1}.
\]

The presentation is an input. [Surface.lean](Surface.lean) constructs the quotient using Mathlib's `PresentedGroup`. It does not derive this choice of topology from the three axioms.

For \(a,b\in G\), `Carries g a b` asks whether some homomorphism \(\rho:\Pi_g\to G\) contains both operations in its image. The preimages may be any words. No marking of the two loops, external constraints on their intersection, surjectivity or faithfulness are required.

| Genus | Necessary and sufficient condition | Lean |
| --- | --- | --- |
| 0 | Both are the identity | `sphere_iff` |
| 1 | They commute | `torus_iff` |
| Every \(g\ge2\) | Any pair | `sufficient` |

For noncommuting operations the smallest compatible genus is exactly two, and there is no upper bound (`spectrum`). The transpositions \((01),(12)\) of three states give an explicit witness (`three_state`).

**Why the upper bound disappears.** Choose any \(g\) target operations as the images of the \(x_i\). Assign identity to every \(y_i\). All commutators vanish, so the assignment extends to a homomorphism. Sending \(x_i\) to the free generators gives a retraction onto the free group of rank \(g\) (`split`). The assignments lose nontrivial loops in positive genus (`sideMap_not_injective`). More strongly, every homomorphism to a finite group loses information when \(g>0\). A homomorphism to the additive integers distinguishes infinitely many powers of one generator (`finite_not_faithful`).

**What the two checks cover.** The independent Lean lemma `counting_shadow` settles the cancellation directly. Scalar increments always erase the commutator. The noncommutative classification above was proved in Lean separately.

The pair tests which presentations admit a representation. Recovering a particular surface, a complex structure, a reductive group and a geometric Langlands correspondence requires additional data and arguments.
