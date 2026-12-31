# Reconstruction from physical records

Seven batches contain 1,106 named Lean theorems across 96 modules. The first five contain 835 entries and the two additional batches contain 271. Counts include auxiliary lemmas and counterexamples. Each index gives the fully qualified name, source file and line. The [build plan](batches.json) reuses the required earlier modules and assigns each batch a fresh compilation directory.

| Index | Modules | Theorems | Finite records | Starting points |
| --- | ---: | ---: | ---: | --- |
| [relational-selection](relational-selection/roots.tsv) | 13 | 138 | 9 | `Selection.identify_action` and `Selection.attainable` describe identification within the tested action family. |
| [relational-families](relational-families/roots.tsv) | 15 | 134 | 12 | `CommonRecord.joint`, `Wiring.replacement` and `GlobalJoin.exists_iff` distinguish comparing alternatives, composing systems and finding a shared history. |
| [relational-covariance](relational-covariance/roots.tsv) | 16 | 181 | 10 | `FieldAction.coupled_iff` treats the local field variations. `JointJets.forced` requires nonzero exchange to constrain the relative stress coefficients. |
| [relational-clocks](relational-clocks/roots.tsv) | 14 | 153 | 16 | `FromRecords.arbitrary_rates` and `TransportRates.fits_iff` separate unconstrained clocks from compatible measured increments. |
| [relational-sources](relational-sources/roots.tsv) | 20 | 229 | 14 | `EnergyHistory.impossible` and `ThermalCounters.characterize` isolate the extra information supplied by paired thermal modes. |
| [relational-gravity](relational-gravity/roots.tsv) | 6 | 107 | — | [Static reconstruction](relational-gravity/README.md) connects phase contrasts and an independent signal-return survey with the components of a static field equation. |
| [relational-compatibility](relational-compatibility/roots.tsv) | 12 | 164 | — | [Response and calibration](relational-compatibility/README.md) covers frame changes, couplings, energy accounts, direction ratios and the curvature prediction. |

The last two rows have independent verification scripts and replay logs. A dash in the records column means no finite comparison table is distributed for that batch. The noise-free numerical calibration is distributed separately.

## Tracing the gravitational claim

1. [JointSource.contracted](relational-sources/JointSource.lean) assumes the field equation and an identification of the contracted tide with the temporal Ricci component in a common frame. The active source depends on the energy density and the sum of principal pressures.
2. [StellarRates.recover](relational-sources/StellarRates.lean) calculates a lapse ratio from density, pressure and mass at a reference radius for a regular static spherical solution. [VacuumRates.distinct](relational-sources/VacuumRates.lean) varies that enclosed mass while keeping the observed annulus empty.
3. [SourceCompatibility.sphere](relational-sources/SourceCompatibility.lean) assumes a density proportional to inverse squared radius, a constant linear equation of state and a thermal comparison in a neighborhood. With the specified field and fluid equations these conditions select the pressure coefficient and density amplitude.
4. [RadiationSolution.solution and RadiationSolution.angular](relational-sources/RadiationSolution.lean) check the temporal, radial and angular equations and the fluid balance for the same explicit solution at positive radii. The reduced component formulas are inputs. The center is singular and the total mass on the entire half-line is unbounded.

For different meanings of energy data, compare [LagrangeSpace.reconstruction](relational-sources/LagrangeSpace.lean) with [QuantumGravity.joint_control](relational-sources/QuantumGravity.lean). The former uses the complete velocity-dependent energy on a smooth fibre including zero. The latter treats a finite source and clock with a postulated weak-field coupling.

## Reproduction

Run these commands from the archive root on Linux with Python 3.9 or later and assertions enabled. These integrity and numerical checks need no Lean installation.

```sh
sha256sum --quiet -c SHA256SUMS
python3 -B reconstruction/verify.py --records-only
python3 -B reconstruction/relational-gravity/verify.py --records-only
python3 -B reconstruction/relational-compatibility/verify.py --records-only
```

For the full check, use the [main toolchain instructions](../README.md). Place Lean 4.38.0-rc2, `leanexport` and `leanchecker` on `PATH`. Supply absolute Mathlib and dependency build paths in `LEAN_PATH`. Leave local archive paths out of that variable. Set the stack hard limit to at least 400000 KiB or unlimited. Allow space for temporary compilation and proof exports.

```sh
python3 -B reconstruction/verify.py
python3 -B reconstruction/relational-gravity/verify.py
python3 -B reconstruction/relational-compatibility/verify.py
```

With the first verifier use `--batch relational-sources` for the source batch alone or `--jobs 5` for five simultaneous batches on a suitable machine. Keep the directory structure intact. The older `lean/Selection.lean` and `dynamics/relational-field/Radiation.lean` have names in common with different modules in this supplement. The [verifier](verify.py) uses the [existing compiler and export checks](../dynamics/verify.py) with isolated module paths. It treats new compilation warnings as errors, checks the axiom reports, verifies the presence of the selected proof bodies in each export and invokes Lean's default kernel. Only `propext`, `Classical.choice` and `Quot.sound` are permitted as logical dependencies.

The [historical Lean replay excerpt](replay.txt) covers the first five batches. See the [static](relational-gravity/replay.txt) and [compatibility](relational-compatibility/replay.txt) logs for the two additional batches. Each batch also has an earlier Lean proof report in `proofs.txt`. Earlier builds can include additional imported modules and their reports. Only the indexed roots count toward the totals above.

## Interpreting the finite evidence

Each `checks.py` reconstructs the specified tables from its physical assumptions. It computes the observations and targets before any comparison with the scientific reference data in `cases.json`. The [pairwise checks](../dynamics/universal-closure/checks.py) test equality of observations along every reachable pair of states. They also check whether a proposed additional observation distinguishes the required alternatives and whether fewer observations would suffice.

Of the 61 finite controls, 17 records are sufficient and 44 are insufficient for their stated targets. Each verdict is confined to the supplied rows and candidate observables. The tables retain the scientific predictions from the original study. The scripts repeat these tests independently. Neither the finite comparisons nor the separate auxiliary integer checks substitute for the analytic Lean proofs.
