# Auxiliary integer calculations

Run `lean identities/Arithmetic.lean` from the extracted directory with Lean 4.38.0-rc2 and prebuilt Mathlib. Each equality is independently quantified over the integers. Translation, cancellation and maximum identities are separate from physical assumptions.

The original 316 comparisons contain 258 different ordered pairs of expressions after removing exact duplicates within each study. Of these, 257 are universal identities. The remaining proposition has a counterexample. At a = b = 0 and x = 1, (a − x) + (b − x) equals −2 while a + b equals 0. The file proves existence of this witness. This arithmetic check alone has no implication for a measured physical law.

| Group | Identities | Counterexamples |
| --- | ---: | ---: |
| Compatibility | 54 | 0 |
| Composition | 6 | 0 |
| Dynamics | 29 | 1 |
| Exchange | 15 | 0 |
| Extension | 16 | 0 |
| Forward | 6 | 0 |
| Geometry | 11 | 0 |
| Normalization | 53 | 0 |
| Optical | 11 | 0 |
| Reconstruction | 56 | 0 |
