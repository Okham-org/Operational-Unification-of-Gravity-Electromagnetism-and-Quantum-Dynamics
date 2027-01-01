# Gravity, radiation and momentum exchange

Reproduction guide for §§16.46–16.49, 19.3.8–19.3.10, 19.5–19.5.3 and 21.3.11–21.3.12 of *On the Relational Foundations of Physical Reality*, 0.28. The paper includes the assumptions, experimental distinctions and bibliography on pp. 117–120, 280–282, 287–290, 312–313 and 358–359.

## Reproduce the numbers

Run from this directory with Python 3.12 and Bash. These three programs use the standard library only.

```bash
set -eo pipefail
sha256sum --quiet -c SHA256SUMS
for study in controls torque flight; do
  python3 -IB "$study.py" | diff -u "$study.txt" -
done
```

- [controls.py](controls.py) checks directional averages on a basis, offsets, changing stress, three windows and 10,890 split-transfer triples including rejection controls. The 300 K to 600 K example uses [CODATA](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf) for a forward estimate and [the photon energy law](https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S3.html). A measured radiation density and curvature contrast are still needed.
- [torque.py](torque.py) reconstructs eight preliminary estimates from [Schlamminger et al.](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=961075), Eq. (5), Tables 2 and 15. Compare the sapphire rows with Table 16. The script uses each configuration's radius and the approximation of opposite torque extrema. The error column propagates the Type A torque term at fixed masses, radius and geometry. The records share apparatus. The script uses neither a reference G nor the consensus of Eq. (64). The optical instrument reads a torsion signal caused by matter. The near-beam calculation uses [Spengler et al.](https://arxiv.org/abs/2104.09209), Eq. (19), to **predict** an acceleration during a pulse. There is no measured light-source acceleration in these input data.
- [flight.py](flight.py) evaluates the finite probe separation with decimal arithmetic, including a change of source radius. It takes Earth parameters as illustrative model inputs. The ideal propulsion estimates assume the system boundaries given in the paper. For experimental context see [gravitational balancing](https://arxiv.org/abs/1604.08360), [photon force metrology](https://doi.org/10.1088/1681-7575/abcd81) and [IKAROS](https://www.jaxa.jp/press/2010/07/20100709_ikaros_e.html). The [orbital calculation](https://arxiv.org/abs/2002.10922) is a leading-order approximation. None of these calculations establishes gravitational shielding.

## Check the proofs

Use Lean 4.38.0-rc2 with prebuilt Mathlib at commit `3b556f815b813d7d43e156c4ffc2c07abb413ce0`. Place Lean on PATH and set LEAN_PATH to the colon-separated absolute paths of the compiled Mathlib and dependency libraries. No other project modules are needed. Run `bash verify.sh`. The script builds in a temporary directory, treats warnings as errors, checks the reported logical dependencies and imports all ten modules together. The [transcript](verification.txt) covers 122 declarations including intermediate lemmas.

| File | Checked statements | Domain |
| --- | ---: | --- |
| [RadiationScale](RadiationScale.lean) | 21 | Einstein contractions, offsets, trace changes and an ambiguity of scale |
| [Tetra](Tetra.lean) | 11 | A four-direction mean and the obstruction for fewer fixed rays |
| [ThermalBridge](ThermalBridge.lean) | 6 | Conditional density and length calibration, field and receiver comparisons |
| [Complementary](Complementary.lean) | 20 | Two gains, sharp intervals and reserved transfers |
| [WindowBridge](WindowBridge.lean) | 10 | Two-window separation and the third-window criterion |
| [TorqueBeam](TorqueBeam.lean) | 7 | Consistency of three supplied scalar laws |
| [Tides](Tides.lean) | 15 | Uniform and differential forces, clocks and local error bounds |
| [Compensation](Compensation.lean) | 5 | Central gravitational gradient for four prescribed sources |
| [PhotonForce](PhotonForce.lean) | 13 | Photon support, power and impulse |
| [Rocket](Rocket.lean) | 14 | Causal exhaust, propulsion and braking at one tenth of light speed |

The proofs use the stated model equations as inputs. The idealized central gradient cancellation does not extend to an entire volume. The checks do not verify feasibility, derive the physical laws from the three operational axioms or demonstrate propulsion by a closed cycle.

Original code © 2027 Alejandro Teixeira Muñoz. MIT license, included in this archive.
