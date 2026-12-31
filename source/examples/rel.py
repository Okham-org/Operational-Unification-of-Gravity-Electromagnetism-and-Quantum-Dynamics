"""Static clock comparison at two scales. Python 3 standard library.

Chou et al. (2010), Fig. 3 and surrounding text, g approximately 9.80 m/s^2.
https://tsapps.nist.gov/publication/get_pdf.cfm?lang=en&pub_id=905055#page=3
Bothwell et al. (2022), Fig. 3 and main text, corrected gradient across sample.
https://arxiv.org/pdf/2109.12238#page=6
The positive z direction in the second study points downwards.
The reported gradient is a single campaign summary, not 14 independent entries.
"""

from decimal import Decimal as D, localcontext


def main():
    # Keep effects below binary64 resolution near one. SI units throughout.
    with localcontext() as ctx:
        ctx.prec = 70
        c = D("299792458")
        g = D("9.80")
        k = g / c**2
        # labelling, initial and final heights in metres, summary and uncertainty.
        # Bothwell reports a slope per mm, so the controlled change is -1 mm.
        records = [
            ("Chou shift", D("-0.17"), D("0.16"), D("4.1e-17"), D("1.6e-17")),
            ("Bothwell slope per mm", D("0"), D("-0.001"), D("-9.8e-20"), D("2.3e-20")),
        ]
        for label, h0, h1, measurement, uncertainty in records:
            predicted = k * (h1 - h0)
            # Equal model intervals only. Neither duration is laboratory metadata.
            # Static weak-field lapse, expressed relative to the reference at h=0.
            for duration in map(D, ("1", "86400")):
                elapsed0 = duration * (1 + k * h0)
                elapsed1 = duration * (1 + k * h1)
                via_time = (elapsed1 - elapsed0) / duration
                assert abs(via_time - predicted) < D("1e-64")
            # Alternative homogeneous response with an externally supplied slope.
            # Compare the same two rates relative to h=0, not two different ratios.
            exponential = (k*h1).exp() - (k*h0).exp()
            difference = abs(exponential - predicted)
            assert difference < D("1e-33")
            print(label)
            print(f"  measured {measurement:.5E} +/- {uncertainty:.5E}")
            print(f"  weak field {predicted:.8E}")
            print(f"  (measured - weak field) / quoted uncertainty = {(measurement-predicted)/uncertainty:+.4f}")
            print(f"  |exponential - weak field| on this contrast = {difference:.5E}")
        print("PASS. Both model intervals match the reduced expression for both contrasts.")


if __name__ == "__main__":
    main()
