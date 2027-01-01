# Clocks, light and curvature

Companion to Sections 16.30–16.39 of *On the Relational Foundations of Physical Reality*, version 0.26, 1 January 2027.

The starting question is what one can learn from exchange and clock comparisons before imposing a geometry. The later tests add a local frame, a curvature convention and specific field equations. The calculations below use synthetic data. Reproducing them checks the consequences of those inputs.

In the standalone ZIP, the folder containing this guide plays the role of `source/observations`. Run `sha256sum --quiet -c SHA256SUMS` here to check the files.

## Numerical checks

From the [full source directory](https://github.com/Okham-org/Operational-Unification-of-Gravity-Electromagnetism-and-Quantum-Dynamics/tree/main/source), `python3 -B reproduce.py` runs the full numerical suite. It counts the three observation checks below as three of its 55 commands in edition 0.27. To run just these checks, start in `source/observations` and use Bash and Python 3.12 without optimization. These scripts need only the standard library.

```bash
set -eo pipefail
python3 -B clocks/controls.py | diff -u clocks/controls.tsv -
python3 -B gravity/verify.py --controls
python3 -B bridge/controls.py
```

* [Clock controls](clocks/controls.py) compare two pressure responses. Both give 1 for radiation. At the reserved pressure fraction 1/4 they give 7/8 and 11/12. The first command is silent on success. Its output must match [the reference table](clocks/controls.tsv) exactly.
* [Gravity controls](gravity/README.md) check the [input manifest](gravity/inputs.sha256) and run six scripts covering the exterior, metric components, directional reconstruction, frame choice, waves and observation windows.
* [Joint controls](bridge/controls.py) use rational arithmetic. Three clock pairs give a corrected sum of 7. A direct linear solve uses nine light readings. The reconstructed tensor and its representative with zero temporal entry both predict 127/9 in a tenth direction withheld from the solve. The clock sum distinguishes the two tensors.

The second joint example uses the singular radiation profile at radius 7. The clock pairs and a null reading give density 3/343 and pressure 1/343 in the paper's units. With the matter data held fixed, the two selected Weyl terms give curvature ratios 2 and 6. The surface calculation uses the metric profile independently of the clock inputs. Both sides of the comparison in Section 16.35 equal 6/7. This is a local check at positive radius. The example uses an exact quadratic clock expansion and tests no noise model.

## Formal checks

Use Lean 4.38.0-rc2 and prebuilt Mathlib at commit `3b556f815b813d7d43e156c4ffc2c07abb413ce0`. Put that Lean executable on `PATH`. Set `LEAN_PATH` to the colon-separated absolute paths of the compiled Mathlib library and its dependencies. Check the version and run each verifier separately from `source/observations`.

```bash
lean --version
bash clocks/verify.sh
python3 -B gravity/verify.py
bash bridge/verify.sh
```

Each verifier builds in a fresh temporary directory. Keep other study modules off `LEAN_PATH`. Names including `Joint` and `ResponseLaw` recur in different groups. The bridge verifier selects the required sources from both sibling directories and rebuilds them. Keep all three directories together. The gravity verifier also repeats its six numerical controls.

| Group | Study modules | Audited declarations | Recorded transcript |
| --- | ---: | ---: | --- |
| Exchange, pressure, calibration, tidal measurements and scale | 23 | 155 | [Clock audit](clocks/lean.txt) |
| Exterior uniqueness, source exchange and optical resolution | 30 | 280 | [Gravity audit](gravity/verification.txt) |
| Joint reconstruction and surface comparison | 2 | 12 | [Bridge audit](bridge/verification.txt) |
| Total | 55 | 447 | |

The clock count excludes seven prerequisites. The gravity count excludes five prerequisites and comprises 83, 103 and 94 statements respectively. The bridge adds nine statements in [SkyClock](bridge/SkyClock.lean) and three in [SurfaceClock](bridge/SurfaceClock.lean). The 447 entries include intermediate lemmas. The verifiers inspect logical dependencies with `#print axioms`. The permitted Lean axioms are `propext`, `Classical.choice` and `Quot.sound`. The numerical driver does not run these builds.

## Interpretation and limits

* Sections 16.30–16.31 require the specified entropy and equilibrium laws, a common reference and calibrated probes. A single pressure fraction cannot distinguish the two gains.
* Sections 16.32–16.35 assume a common event, orthonormal frame and scale for the paired clocks and directional readings. The latter must sample one symmetric form. The temporal component removes a metric ambiguity. An unknown cosmological term still allows distinct matter assignments. Interpreting the surface derivative requires a static spherical model with the stated field equations.
* Sections 16.36–16.39 add exterior and optical hypotheses. Comparisons across resolutions require compatible screens and averaging rules. Identifying an effective optical signal with a local curvature reading requires additional geometric evidence. The checks leave the absolute coupling and the experimental tests open.

## Optional literature inventory

[OpenAI-31.tsv](clocks/OpenAI-31.tsv) records 57 added PDF paths at the [pinned public revision](https://github.com/openai/math/commit/a2bbc6fd79ca59f967fa6599169d1e688ca75185). Of these, 55 appear in the 31 December history entry and 28 in the Lean source list. The term labels screen titles and abstracts. A label or a listing alone cannot establish that two results coincide or that a proof was verified.

To rebuild the table offline with Git and a local clone containing that revision and its parent, replace the path below. The numerical and formal checks do not require this clone.

```bash
python3 -B clocks/catalogue.py /path/to/openai/math/.git | diff -u clocks/OpenAI-31.tsv -
```
