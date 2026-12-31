# Dynamics and observable records

These four supplements add 719 named Lean declarations across 60 source modules. Counts include auxiliary lemmas and counterexamples. Each [batch specification](batches.json) selects the exact earlier modules needed for a fresh build. Keep the four folders separate. Some module names, including `Coupled` and `Lapse`, refer to different sources in different batches.

| Batch | Modules | Proofs | Finite records | Starting points |
| --- | ---: | ---: | ---: | --- |
| [universal-closure](universal-closure/roots.tsv) | 7 | 90 | 13 | `Synthesis.joint_iff`, `Synthesis.no_unique_dynamics` and `TableInterpreter.no_total_evaluator` distinguish faithful representation from a unique dynamics. |
| [relational-action](relational-action/roots.tsv) | 14 | 148 | 7 | `RelEinstein.einstein_iff` assumes the specified metric variation identities. `Coupled.system` treats a reduced action. |
| [relational-field](relational-field/roots.tsv) | 16 | 254 | 7 | `MatterVariation.system` and `ThreeLive.rank_three` concern state-dependent currents. `Radiation.einstein_iff` uses a separate prescribed radiation source. |
| [relational-backreaction](relational-backreaction/roots.tsv) | 23 | 227 | 6 | `TotalStress.hilbert`, `Coupled.self_consistent`, `Curvature.opposite_curvature` and `FeedbackTest.geometry_to_state` treat the coupled model. |

The last batch proves local existence for specified data. It fixes a classical, spatially flat FLRW metric, a preferred comoving frame for a two-level matter action, and twelve electromagnetic sectors with shared mode amplitudes. Their stresses add independently. The feedback test compares a comoving current component at equal conformal times. The result leaves global evolution, general initial fields, a unique physical choice of the action and experimental validation open.

## Which coefficients are free?

In the last batch, `FreeCoefficients.original` specializes the reduced flow to the worked pair. `FreeBalance.hilbert`, `FreeBalance.exists_iff`, `FreeBalance.response` and `FreeFields.joint` cover general coefficients with squared wave number 9. `CoefficientTests.locked` treats the algebra of a unit circular mode in the flat subsystem. `CoefficientTests.identify` requires nonzero calibration signals. The integral action proof and the two trajectory contrasts retain the worked parameters.

## Reproduce the checks

Use a clean extraction. Run the following from the archive root on Linux with Python 3.9 or later and assertions enabled. The first command checks the entire archive. The second checks the dynamics manifest, seven base source hashes, declaration inventories and finite records. It needs only the Python standard library.

```sh
sha256sum --quiet -c SHA256SUMS
python3 -B dynamics/verify.py --records-only
```

For the full check, use the prebuilt dependencies from the [main guide](../README.md). Place Lean 4.38.0-rc2, `leanexport` and `leanchecker` on `PATH`. Set `LEAN_PATH` to absolute paths for Mathlib and its dependencies only. The compiler builds the local sources afresh. Set a stack hard limit of at least 400000 KiB or unlimited. Allow temporary space for compiled modules and proof exports.

```sh
python3 -B dynamics/verify.py
python3 -B dynamics/verify.py --batch relational-backreaction
```

The first command includes all four batches. The second is an alternative for one batch. The default is sequential. Use `--jobs 4` for concurrent batches when resources permit. Each uses its own temporary directory. The script checks the declared roots against the source lines and the archived proof excerpts, compiles the new modules with warnings treated as errors, checks the axiom reports and exported theorem bodies, then runs the default Lean kernel on each export. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The two earlier proof inventories in `lean/` and `interference/` have their own replay instructions.

## Checking the finite predictions

Run the commands above to repeat 33 comparisons. Each batch builds its own physical inputs in `checks.py` and compares its result with the scientific values in `cases.json`. These files preserve the original numerical predictions and the observations selected for the examples. They exclude the software sessions that produced the tables. The scripts compute the answers before reading the expected data.

For each pair of initial states the [independent calculation](universal-closure/checks.py) follows all reachable pairs under the same successive inputs. A difference in the measured record or required output distinguishes the two initial states. Equality on every reachable pair gives the number of distinct behaviours in the table. The calculation tests alternative measurements by exhaustive enumeration of the small supplied sets. A reported choice must work and have minimum size. Other choices may tie. The scripts also test transition constraints where specified.

The four `proofs.txt` files contain historical Lean excerpts. Their original proof checks, including dependency reports, are separate from the Python comparisons. Running `--records-only` validates the inventories and finite calculations and skips the compilation and replay of formal proofs.
