"""Exact synthetic checks of the matter and curvature calibration.

Inputs are illustrative. Supply dimensionless spatial volumes k^3 V separately
from curvature. The inferred coupling is always reported as 8*pi*G.
Run with Python 3.9 or later. No third-party packages are required.
"""
from fractions import Fraction as F
from math import ceil, floor, isqrt

C_LIGHT = HBAR = F(3)
JETS = ((-36, 2, -1, -2, -7, 4, 6), (-36, 2, 1, -2, -7, 4, 6))
SLOPES = (F(4, 15), F(2, 15))


def check(ok, label):
    if not ok:
        raise AssertionError(label)


def exact_root(x):
    """These fixtures have rational square roots. General data may not."""
    r = F(isqrt(x.numerator), isqrt(x.denominator))
    check(r > 0 and r*r == x, "fixture needs a positive rational square root")
    return r


def local(raw):
    x2, y1, y2, u1, u2, z1, z2 = map(F, raw)
    X, U, Z = -x2/y1**2, -u1/(2*y1), z1/(2*y1)
    D, H = (z2/z1-y2/y1)/y1, (u2/u1-z2/z1)/y1
    chi = H**2/(2*(1+X))
    S = 24*chi*D*U/X
    return X, U, Z, D, H, chi, S, exact_root(X)*Z/D


def infer(volumes=(24, 60), jump=1, magnetic=36, electric=4, work=(8, 4),
          slopes=SLOPES, jets=JETS):
    """Apply the continuous inverse, then test independently supplied slopes
    and discrete consistency. The positive integer jump is an external input.
    """
    c, h = C_LIGHT, HBAR
    B, E = F(magnetic), F(electric)
    rows = [local(jet) for jet in jets]
    check(len(rows) == len(work) == len(slopes) == len(volumes) == 2, "two runs")
    check(isinstance(jump, int) and jump > 0, "positive integer jump")
    cells = []
    for row, volume, W in zip(rows, volumes, work):
        X, U, Z, D, H, chi, S, reduced_time = row
        if B != X*E or B <= 0:
            raise ValueError("field")
        if X*W != 2*B*D:
            raise ValueError("work")
        cells.append(F(volume)/reduced_time)
    chi = rows[0][5]
    if chi <= 0 or chi != rows[1][5]:
        raise ValueError("common chi")
    delta = (cells[1]-cells[0])/jump
    if delta <= 0:
        raise ValueError("step")

    # Predict both slopes before using any curvature data or fitting gravity.
    I = exact_root(2*B*h/(c**3*delta))
    p = I*c*delta/h
    prediction = tuple(p*row[6] for row in rows)
    check(2*B == I*c**2*p and 2*B*delta == h*c*p**2, "field and step")
    counts = []
    for j, C in enumerate(map(F, slopes)):
        S = rows[j][6]
        if S == 0:
            raise ValueError("zero slope")
        if 2*B*delta*S**2 != h*c*C**2:
            raise ValueError("squared identity")
        if C/S <= 0:
            raise ValueError("slope sign")
        check(C == prediction[j] and C/S == p, "curvature prediction")
        n = 2*B*S**2*cells[j]/(h*c*C**2)
        if n <= 0 or n.denominator != 1:
            raise ValueError("occupation")
        counts.append(int(n))
    check(counts[1]-counts[0] == jump, "integer increment")

    # The SI matching condition is now introduced. No reference G is supplied.
    coupling = c**2*chi/I
    k = exact_root(p)
    for row, volume, W, C, n in zip(rows, volumes, work, slopes, counts):
        X, U, Z, D, H, chi, S, reduced_time = row
        T, V = reduced_time/(c*k), F(volume)/k**3
        Q = c*k/exact_root(X)
        m, g, d, L = U*Q, Z*Q, D*Q**2, H*Q
        eps, kappa = I/T, chi/T
        check(g == T*d and W == eps*g == I*d, "physical work")
        check(I == h*n*T/V == 2*B/(c**2*p), "count and field")
        check(C == 24*kappa*m*g/(c**2*Q), "Ricci derivative per y")
        check(coupling == c**4*C/(24*U*W) == c**4*C*X/(48*B*D*U),
              "work and field estimates of 8*pi*G")
        check(3*c**2*L**2 == coupling*12*(B+E), "initial Friedmann matching")
    return p, I, delta, coupling, tuple(counts)


def candidates(cap, lo, hi):
    """Enumerate all positive integer pairs allowed by a reference cap."""
    return [(n, m) for n in range(1, cap+1)
            for m in range(max(1, ceil(lo*n)), floor(hi*n)+1)]


def main():
    base = infer()
    check(base == (4, 2, 2, F(9, 40), (4, 5)), "section 17.34")
    print("Synthetic k^2, I, step per count, 8*pi*G and counts", *base)
    s = tuple(local(jet)[6] for jet in JETS)
    check(s == (F(1, 15), F(1, 30)), "normalized curvature slopes")
    print("Dimensionless slopes", *s, "and dimensional slopes", *SLOPES)
    check(tuple(F(v)/local(j)[7]/base[2] for v, j in zip((27, 66), JETS))
          == (F(9, 2), F(11, 2)), "fractional occupation control")
    # Negative signed curvature is admissible when the measured spin reverses.
    reverse = tuple((x, y, yy, -u, -uu, z, zz) for x, y, yy, u, uu, z, zz in JETS)
    check(infer(jets=reverse, slopes=tuple(-s for s in SLOPES)) == base, "signed fit")
    for r in (F(2), F(3, 2)):
        scaled = infer(magnetic=36*r**4, electric=4*r**4, work=(8*r**4, 4*r**4),
                       slopes=tuple(r**2*s for s in SLOPES))
        check(scaled == (4*r**2, 2*r**2, 2, F(9, 40)/r**2, (4, 5)), "dilation")
    for label, change in (
        ("field", dict(electric=5)),
        ("work", dict(work=(8, 5))),
        ("step", dict(volumes=(24, 48))),
        ("squared identity", dict(volumes=(24, 96))),
        ("slope sign", dict(slopes=(-SLOPES[0], SLOPES[1]))),
        # Cells 9 and 11 keep the step and all continuous tests unchanged.
        ("occupation", dict(volumes=(27, 66))),
    ):
        try:
            infer(**change)
        except ValueError as exc:
            check(str(exc) == label, ("unexpected rejection", str(exc)))
        else:
            raise AssertionError("accepted inconsistent input " + label)
    print("Passed signed and dilation controls. Rejected six inconsistent inputs.")

    lo, hi = F(279, 200), F(281, 200)
    pairs = candidates(8, lo, hi)
    check(pairs == [(5, 7)], "unique counts under capacity eight")
    check(candidates(10, lo, hi) == [(5, 7), (10, 14)], "capacity ten ambiguity")
    n, m = pairs[0]
    recovered = infer(volumes=(30, 84), jump=m-n)
    check(recovered == (*base[:4], (n, m)), "two-count reconstruction")
    print("Capacity eight yields", pairs, "and capacity ten yields", candidates(10, lo, hi))
    print("All checks use synthetic data and conditional physical assumptions.")


if __name__ == "__main__":
    main()
