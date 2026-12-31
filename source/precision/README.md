# Precision and shared calibrations

From the extracted source directory use Python 3.11 or later with its standard library.

~~~bash
python3 -B precision/precision.py | cmp - precision/results.txt
~~~

Keep this folder next to [exchange](../exchange/README.md). These calculations use the same tower, torsion and capture observations as the article. The recoil comparison uses published measurements. The precision example for a future gravitational experiment uses hypothetical errors. Neither the rational matrix counts nor the formal theorem counts include this Python calculation.

## What supplies each number

- Sections 18.5.1 and 18.9.1 use the tower clock result from [43], its reported height and the common static profile of Section 16.12. The script propagates clock and height errors at zero covariance. The input field in the forward calculation comes from two independent positions. The inverted field is a different use of the same observations. The Chou and Bothwell outputs are linear inversions for reference.
- Section 18.9.1 uses the angle, period, masses and geometry of Section 18.9. The length, time and mass scales all inherit the same torsion measurement and the assigned SI values of c and h. Varying the period and angle over their stated ranges probes sensitivity. The calculation does not estimate a joint probability or a complete apparatus uncertainty.
- Sections 18.11 and 18.12 read the original [masses](../exchange/clock-free-exchange/quanta/mass.csv) and [transition wavelengths](../exchange/clock-free-exchange/quanta/capture.csv). The independently transferred central values of K come from the atom recoil measurements, excluding both reserved nuclear lines. The inputs have a shared metrological context. The calculation is retrospective and makes no assumption that all calibration errors are statistically independent.
- For Section 19.3.1 the script uses the two vectors of sensitivities, with signs corresponding to each estimate separately. For the ratio, reverse the second vector. This leaves its Euclidean norm unchanged for equal independent errors. With correlated readings use the signed vector in the paper. These error scenarios are design examples.

## Recoil, physical units and uncertainties

The [2022 CODATA adjustment](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf#page=38), reference [77], supplies the dated inputs. Use Tables XXV and XXVI, D3 to D6, for the two recoil measurements, AME2020 relative masses and their correlation. See [Section VI and Eq. (92)](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf#page=24), [Table XXXIII](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf#page=45) and the [reported expansion factor](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf#page=54). The two measurements are [Parker et al. (2018)](https://doi.org/10.1126/science.aap7706) and [Morel et al. (2020)](https://doi.org/10.1038/s41586-020-2964-7). The 2011 value of [46] is retained in the historical script for Section 18.5.2 only. The calculation with 2020 recoil confirms the reported three significant digits for that fraction.

Let a and b denote the rubidium and caesium relative masses respectively. For relative standard uncertainties uᵣ the mass ratio contributes uᵣ(a)² + uᵣ(b)² − 2ρ uᵣ(a)uᵣ(b), with ρ = 0.1032. Add the relative variance of the rubidium recoil for the inferred caesium value. The difference between the recorded caesium recoil and this estimate additionally uses its own absolute variance. The script also reports the ratio with the same covariance assumption. The factor 2.5 reproduces the effect on this diagnostic of inflating the input uncertainties. It does not recompute the full CODATA fit.

The central values of the inverse fine structure constant use the 2022 adjusted electron relative mass and Rydberg constant. In the exact ratio these common factors cancel. The [SI defining constants](https://www.bipm.org/en/measurement-units/si-defining-constants) set c and h. Expressing a recoil result as a mass through h / r only changes its units and variable.
