"""Simulate the eight probabilities per state of ShortScan.lean.

The two analyzer phases and the two internal delays are different controls.
The bound used for unwrapping must be known independently. All probabilities
here are ideal ensemble means, with no finite-sample measurement claim.
"""
from cmath import exp
from math import asin, isclose, pi, sqrt
from protocol_checks import contrast, compare, Readings


def recover(cells, dwell_periods, max_excess):
    """cells[t][internal setting][analyzer phase] for t=0 and t=L."""
    if not (dwell_periods > 0 and max_excess > 0 and
            4*dwell_periods*max_excess <= 1):
        raise ValueError("Quarter-cycle bound missing or too weak")

    def read(row):
        original, shifted = row
        C = 2*contrast(*original)**2-1
        S = 1-2*contrast(*shifted)**2
        if not isclose(C*C+S*S, 1, abs_tol=1e-10):
            raise ValueError("Ideal internal quarter-period control failed")
        return C, S

    earlier, later = cells
    c0, s0 = read(earlier)
    c1, s1 = read(later)
    cross = s1*c0-c1*s0
    if not (0 < cross <= 1+1e-13):
        raise ValueError("Unusable sine in the positive-rate model")
    delta = asin(min(1, cross))/(2*pi*dwell_periods)
    if delta > max_excess*(1+1e-12):
        raise ValueError("Result contradicts the supplied rate bound")
    return delta


def generated(rate, dwell, offset, flux_phase, baseline, shift=0.25):
    """Independent forward detector calculation for a coherent balanced probe."""
    def prob(t, internal, beta):
        delay = t*rate + offset + internal
        def port(k):
            phase = beta + flux_phase - 2*pi*(baseline+k)*delay
            return abs(1+exp(1j*phase))**2/4
        return (port(0)+port(1))/2
    return [[[prob(t,i,b) for b in (0,pi/2)] for i in (0,shift)]
            for t in (0,dwell)]


def main():
    count = 0
    for rate in (0.001, 0.01, 0.03, 0.12):
        for dwell in (0.125, 0.5, 1):
            for offset in (-0.3, 0.02, 0.24):
                for phi in (0, 0.4, 2.8):
                    rows = generated(rate, dwell, offset, phi, 1.25)
                    measured = recover(rows, dwell, 0.15)
                    if abs(measured-rate) > 2e-13:
                        raise ArithmeticError((rate, measured))
                    count += 1
    print(f"PASS {count} ideal short scans, eight ensemble probabilities per state")
    for shift, bound in [(0.23,0.15), (0.25,0.5)]:
        try:
            recover(generated(0.1, 1, 0.08, 0, 0.7, shift), 1, bound)
        except ValueError:
            continue
        raise ArithmeticError("Invalid internal shift or time window accepted")
    # Aliased phases if an asserted bound is false.
    alias = recover(generated(1.1, 1, 0.08, 0, 0.7), 1, 0.15)
    if abs(alias - 0.1) > 1e-13:
        raise ArithmeticError("Expected wrong branch when supplied bound is false")
    print("PASS control errors and alias example. A false rate bound can hide a whole turn.")
    # Same illustrative data as protocol_checks.py, with a second route to
    # the signal, using a single clock period instead of consecutive zeros.
    b = 2.5
    readings = Readings(1/137,8,2*sqrt(pi),b,0.5,13.7,(1,0),(0,1))
    def equivalent_gap(zeta):
        rate = sqrt((1-2*zeta/b)/(1-2*zeta))-1
        return 1/recover(generated(rate, 1, 0.07, 0.9, 1.2), 1, 0.15)
    first, second = equivalent_gap(0.1), equivalent_gap(0.15)
    ratio = compare(readings, first, second)["relative_residual"]
    if abs(ratio) > 1e-11:
        raise ArithmeticError(ratio)
    print(f"PASS same dimensionless synthetic comparison, residual {ratio:.2E}")
    print("No experimentally achieved resolution is implied.")


if __name__ == "__main__":
    main()
