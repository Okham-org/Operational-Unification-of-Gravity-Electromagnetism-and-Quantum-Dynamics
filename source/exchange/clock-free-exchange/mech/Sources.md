# Two experiments with independently supplied energy

Run `python3 control.py` offline. The conventional predictions in [control.txt](control.txt) use standard mechanics and calorimetry. The observations enter only when scoring the predictions. All comparisons are retrospective. The controls and the energy calculation use the same physical assumptions.

## Launch from a ramp

Galileo’s MS Gal. 72, fol. 116v records a table height $h=828$ punti. [Hahn, §3 and reproduction](https://math.nd.edu/assets/20636/ahes.pdf#page=5) and the [Max Planck Institute manuscript record](https://www.mpiwg-berlin.mpg.de/Galileo_Prototype/HTML/F116_V/F116_V.HTM) document the historical source. [Breiland (2022), Table 1, Eq. 3](https://doi.org/10.1088/1361-6404/ac93c6) supplies the transcription and the modern rolling calculation. We omit the separate *release* height of 828 paired with a range of 1340 because Breiland marks that release height as conjectural. The table height itself is inscribed on the folio.

| Release above table H (punti) | Recorded horizontal range (punti) | Rolling prediction (punti) |
|---:|---:|---:|
| 300 | 800 | 842.45 |
| 600 | 1172 | 1191.40 |
| 800 | 1328 | 1375.71 |
| 1000 | 1500 | 1538.09 |

Take a uniform solid sphere released from rest. Assume rolling without slip, no dissipation or drag, a horizontal exit preserving the speed and uniform gravity. In the conventional calculation $v^2=2gH/(1+2/5)$, the flight lasts $\sqrt{2h/g}$ and $D=v\sqrt{2h/g}$. The control uses Breiland’s approximate conversion of 0.938 mm per punto. Both this conversion and the gravity scale cancel in the prediction in the original units.

In energy per unit weight the input is $H$ and rotational energy consumes $2H/7$. For the readout $D^2$ the coefficient is $1/(4h)$, giving $D^2=20hH/7$. The spatial slope assumption and immediate descent give this coefficient by the mean value theorem in FlightRange.profile and FlightRange.endpoint. Energy conservation alone would not specify the impact point. The direct calculation takes no elapsed time, fitted loss or observed range as an input. Both reductions predict the same distances.

All four rolling predictions overshoot. Their RMSE is 38.42 punti versus 268.05 for sliding without rotation. The latter is a different physical model. These discrepancies cannot distinguish drag, rolling losses, exit geometry or errors in the historical reconstruction. No loss has been estimated from the ranges.

## Mechanical heating of water

[J. P. Joule, On the Mechanical Equivalent of Heat (1850), Table I and printed pp. 69–70](https://www2.lawrence.edu/fast/STONEKIM/COURSES/Joule_1850.pdf#page=12), also [Princeton scan](https://commons.princeton.edu/josephhenry/wp-content/uploads/sites/71/2021/02/Joule.pdf), reports 40 friction trials in the first water series. We use **one aggregate**. The tabulated mean total descent per experiment was 1260.248 inches. The combined weight corresponded to 406152 grains. Separate opposing-load tests give $(2955+3055)/2-168=2837$ grains equivalent for pulley and string resistance. The water, copper and brass contributed $93229.7+2430.2+1810.3=97470.2$ grains of water equivalent.

Use [standard conversions](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication811e2008.pdf), one grain = 0.00006479891 kg, one inch = 0.0254 m, $g_0=9.80665$ m/s² and a nominal specific heat of 4184 J/(kg K). This conventional approximate heat capacity uses 4.184 J per gram per kelvin. It is an external assumption, with no adjustment for the actual temperature of the water or local gravity.

Gross work is 8261.65 J. The independently assessed resistance accounts for 57.71 J. With a capacity of 14681.10 J per °F, the predicted rise is **0.55881 °F**. The conventional calculation divides net work by heat capacity in J/K and converts the temperature difference by $9/5$. Joule measured a mean increase of 0.575250 °F and reported 0.563209 °F after correcting for ambient exchange. The signed errors are −2.86% and −0.78%, respectively. The corrected value is a processed response from the same trials.

We did not use Joule’s inferred 773.64 ft·lbf per lb of water per °F, his terminal-speed adjustment or the additional work assigned to the elastic string. The first would use the response itself. The latter two are omitted mechanical effects. Ignoring pulley resistance as well gives 0.56274 °F. Its closer agreement illustrates that omitted contributions can offset one another. The numerical fit does not independently establish a microscopic heat mechanism or improve on the same first-law balance expressed in different units.
