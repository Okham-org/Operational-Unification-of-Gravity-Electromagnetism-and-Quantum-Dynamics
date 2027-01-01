"""Numerical cross-check of the rectangular window by direct midpoints.
Frequencies are in angular units. No physical data or fitting."""
from math import sin, cos, pi, fsum


def integrate(turns, phase, count):
    # Unit vector of signed components. Its normalized power equals one.
    h = 2*pi*turns
    def mean(f):
        return fsum(f(phase + h*(i+0.5)/count) for i in range(count))/count
    x, y = mean(cos), mean(sin)
    return 1 - x*x - y*y


if __name__ == '__main__':
    print("cycles  normalized_gap  max_abs_midpoint_error")
    for turns in (0.001, 0.1, 0.25, 0.5, 1, 1.5, 2, 5.2, 10.1):
        gap = 1 - (sin(pi*turns)/(pi*turns))**2
        err = max(abs(integrate(turns, p, 32768)-gap) for p in (0.,0.22,1.,2.,3.2))
        assert err < 4e-10
        print(f"{turns:6.3f} {gap:16.12f} {err:16.4g}")
