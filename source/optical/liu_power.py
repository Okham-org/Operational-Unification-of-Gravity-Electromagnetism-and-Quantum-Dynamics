"""Reproduce the retrospective power comparison for Liu et al. (2015).

Source: https://www.nature.com/articles/srep10190.pdf#page=6
Table 1, BER column, in the order (1,2), (2,3), (3,1). Columns are
pairwise blocking extinction ratios in dB. Figure 6 also plots 9 dBm
but the table does not supply a numerical row for it. No plot was digitized.

This comparison uses only Table 1 at each power. Figure 5 reports ASE
spectra around 1557.35 nm under a 1547.72 nm drive. The table accompanies
the Figure 6 wavelength scans. A common fixed probe detuning across powers
is an extra assumption. Do not count Figure 5 and the 15 dBm row as two
independent tests. The published values were known when choosing models.
"""
from fractions import Fraction as F
from math import log10, sqrt


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def two_point(low, middle):
    """Predictions in tenths of a dB for equal 2 dBm steps from 11 to 15."""
    ratio = 10 ** 0.2
    return {
        "constant dB increment": [2 * y - x for x, y in zip(low, middle)],
        "constant at 13 dBm": list(middle),
        "dB affine in power": [y + ratio * (y - x) for x, y in zip(low, middle)],
    }


def power_interval(exponent):
    """Enclose 10**exponent by exact integer comparisons, no float rounding."""
    e = F(exponent)
    check(0 <= e <= 4, "power interval outside the supported range")
    scale = 10**14
    lo, hi = 0, 10001 * scale
    rhs = 10**e.numerator * scale**e.denominator
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**e.denominator <= rhs:
            lo = mid
        else:
            hi = mid
    check(lo**e.denominator <= rhs < hi**e.denominator, "bad power enclosure")
    return F(lo, scale), F(hi, scale)


def saturating_bounds(d11, d13, radius):
    """Inputs in tenths of a dB. Return bounds for the 15 dBm ratio R.

    Let u=(P/P11)^2 be 1,k,k^2 and assume R=1+a*u/(1+b*u), a,b>0.
    Then z=u/(R-1)=1/a+(b/a)*u. Given z11,z13 this requires
    z11 < z13 < k*z11. Also z15=z13+k*(z13-z11).
    """
    check(d13 - d11 == 40, "exact central incompatibility requires +4 dB")
    # The central values imply R13=k*R11 exactly. Thus
    # (R13-1)-k*(R11-1)=k-1>0, incompatible even with b=0.
    kl, kh = power_interval(F(2, 5))
    check(kl > 1, "input step must increase power")
    r11hi_l, r11hi_h = power_interval(F(d11 + radius, 100))
    r13hi_l, _ = power_interval(F(d13 + radius, 100))
    r13lo_l, r13lo_h = power_interval(F(d13 - radius, 100))
    # A=min z11, B=max z13. At z11=A the entire segment A<z13<=B
    # has positive slope and intercept. Its z15 values cover (A,B+k(B-A)].
    al, ah = 1 / (r11hi_h - 1), 1 / (r11hi_l - 1)
    bl, bh = kl / (r13lo_h - 1), kh / (r13lo_l - 1)
    check(kh/(r13hi_l - 1) < al <= ah < bl <= bh < kl*al,
          "segment is not certified feasible")
    zmax_low = bl + kl*(bl-ah)
    zmax_high = bh + kh*(bh-al)
    # Enclose the infimum and supremum separately. The upper endpoint
    # is only a supremum when b must be strictly positive.
    infimum = (1 + kl**2 / zmax_high, 1 + kh**2 / zmax_low)
    supremum = (1 + kl**2 / ah, 1 + kh**2 / al)
    return infimum, supremum


def outward_cents(ratio):
    """Find a centi-dB interval enclosing a positive power ratio."""
    # Floats only nominate a display bin. Exact integer powers certify it.
    n = int(1000 * log10(float(ratio[0])))
    check(10**n < ratio[0]**1000 <= ratio[1]**1000 < 10**(n+1),
          "endpoint not certified to the requested precision")
    return n, n+1


def predict():
    # Fixed training rows of Table 1 in tenths of a dB.
    low = (105, 230, 150)
    middle = (125, 270, 190)
    predictions = two_point(low, middle)
    d11, d13 = low[2], middle[2]
    # At b=0 these are limiting fits from one reading at a time.
    for d, steps in ((d11, 1), (d11, 2), (d13, 1)):
        upper = 10 * log10(1 + (10**(d/100)-1)*10**(0.4*steps))
        start = 11 if d == d11 else 13
        print(f"3,1 limiting contrast from {start} to {start+2*steps} dBm: {upper:.6f} dB")
    print("Central 3,1 values at 11 and 13 dBm violate the saturation inequality.")
    endpoints = saturating_bounds(d11, d13, 5)
    lower, upper = [outward_cents(pair) for pair in endpoints]
    print("Illustrative +/-0.5 dB on the two 3,1 inputs only, powers exact")
    print(f"Certified outer range: [{lower[0]/100:.2f}, {upper[1]/100:.2f}] dB")
    print(f"Certified feasible interior: [{lower[1]/100:.2f}, {upper[0]/100:.2f}] dB")
    return predictions, (lower[1], upper[0])


def compare(predictions, interior, actual):
    print("15 dBm, pairs 1,2 / 2,3 / 3,1 (dB)")
    print("Observed:", [x/10 for x in actual])
    for name, row in predictions.items():
        errors = [(x-y)/10 for x, y in zip(row, actual)]
        rmse = sqrt(sum(e*e for e in errors)/len(errors))
        print(f"{name}: {[round(x/10,4) for x in row]}, "
              f"errors {[round(e,4) for e in errors]}, RMSE {rmse:.4f}")
    print("3,1 observed in certified feasible interior:",
          interior[0] <= 10 * actual[2] <= interior[1])


if __name__ == "__main__":
    # Compute before supplying the comparison row. No uncertainty
    # distribution or statistical significance is inferred from this check.
    predicted, allowed = predict()
    compare(predicted, allowed, (173, 330, 230))
