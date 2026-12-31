# Operational Unification of Gravity, Electromagnetism and Quantum Dynamics

**[On the Relational Foundations of Physical Reality](On_the_Relational_Foundations_of_Physical_Reality_v0.23_Public.pdf)**

[Alejandro Teixeira Muñoz](https://orcid.org/0009-0004-0151-035X) · Preprint 0.23 · 31 December 2026 · 293 pages · Not peer reviewed

[Read the PDF](https://zenodo.org/records/25843931/files/On_the_Relational_Foundations_of_Physical_Reality_v0.23_Public.pdf) · [Download the source ZIP](https://zenodo.org/records/25843931/files/On_the_Relational_Foundations_of_Physical_Reality_v0.23_Public_Sources.zip) · [Browse the sources](source/) · [Reproduction guide](source/README.md) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25843931)

How does a source’s energy distribution shape the interference pattern of a charged quantum clock? In a static, spherically symmetric model of Einstein gravity, energy density, pressure and boundary conditions determine relative clock rates. When the clock travels along two paths, magnetic flux shifts the fringes. The difference in proper time and the splitting between two equally populated levels determine their visibility.

The paper follows this prediction from the source to the detector. It also examines feedback in a coupled model, where the quantum state contributes to the current and stress that generate the fields governing its evolution. Gravity remains classical in that model. The three starting postulates leave the physical action and coupling constants open.

## A prediction to check

For the radiation profile studied in §16.27, the clock rate is proportional to the square root of the radius. Compare paths at radii *r* and 4*r* with paths at *r* and 9*r*. The differences in clock rate are in the ratio 1 to 2. With the same balanced clock, the predicted spacing between successive zeros of fringe visibility is therefore **twice as large for the first pair** as the dwell time varies. The test assumes the specified profile over the radii sampled. The joint experiment remains a proposal.

## Find a result

Pages 1–4 map the argument. Section 21.3 (pp. 255–261) brings together twelve results, their assumptions and ways to test them.

| Question | Paper | Code and evidence |
| --- | --- | --- |
| How do curvature and relative clock rates constrain the interference signal? | §§16.27, 17.4–17.8 | [Curvature](source/extension/CurvatureFamily.md) · [Interference](source/interference/README.md) |
| What would a measurement of Newton’s constant require? | §§17.32.1, 17.35 | [Calibration](source/normalization/README.md) · [Precision](source/precision/README.md) |
| When does energy conservation determine how a transfer is shared? | §§6.6–6.8, 17.3 | [Rational systems and controls](source/exchange/README.md) |
| Which optical and thermal measurements distinguish competing models? | §18.13 | [Transmission](source/optical/README.md) · [Thermal scales](source/thermal/README.md) |
| When do trial counts and incident energy scale as ℓ⁻⁴ and ℓ⁻³? | §18.9 | [Resolution assumptions and limits](source/planck/README.md) |

## Run a first check

The [PDF](On_the_Relational_Foundations_of_Physical_Reality_v0.23_Public.pdf) and [ZIP](On_the_Relational_Foundations_of_Physical_Reality_v0.23_Public_Sources.zip) match the Zenodo deposit. The [source directory](source/) contains the extracted ZIP. Use either the checkout or the ZIP. No OKHAM installation or account is required.

On Linux with Git and Python 3, run the following. The interference check uses only the Python standard library.

```sh
git clone --branch v0.23 --single-branch https://github.com/Okham-org/Operational-Unification-of-Gravity-Electromagnetism-and-Quantum-Dynamics.git foundations
cd foundations
sha256sum --quiet -c SHA256SUMS
cd source
sha256sum --quiet -c SHA256SUMS
python3 -B interference/checks.py
```

The last line should read `PASS 8 independent synthetic comparisons`. See the [expected output](source/interference/checks.txt). These comparisons test the calculations on prepared inputs. They do not measure a gravitational signal.

## Reproduce the numerical results

Stay in `source/`. If you downloaded the Zenodo ZIP instead, extract it into an empty directory and start there. Use Python 3.12 and the pinned dependencies. Installation requires access to the packages. The checks then run offline.

```sh
python3.12 -m venv ../foundations-env
. ../foundations-env/bin/activate
python3 -m pip install -r requirements.txt
python3 -B reproduce.py
```

Expect **42 successful commands**. The rational solver checks 711 systems across eight studies. Of these, 304 have a fixed value for the quantity tested, 398 leave it free and 9 have inconsistent constraints. The driver also checks numerical examples and selected proof records. It reports any use of its floating-point tolerance.

For a fresh build of the [Lean proofs](source/README.md#check-the-formal-results) or the [paper](source/README.md#build-the-paper), follow the separate instructions. The particle study supplies aggregate results only. Its original trajectories and simulator are outside this supplement.

## Cite and review

Cite [the versioned preprint](https://doi.org/10.5281/zenodo.25843931) using [CITATION.cff](CITATION.cff). To report a discrepancy, please include the section, input, command, software versions and observed output in a [GitHub issue](https://github.com/Okham-org/Operational-Unification-of-Gravity-Electromagnetism-and-Quantum-Dynamics/issues).

OKHAM contributed symbolic calculations and model comparisons. OpenAI Codex assisted with analysis, literature review, formalization, numerical checks and preparation. The author retains responsibility for the content.

© 2026 Alejandro Teixeira Muñoz. The article is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original code uses the [MIT License](LICENSE). The [provenance notes](source/README.md#provenance) identify eleven supporting modules covered by their [original license](source/LICENSE-v0.5).
