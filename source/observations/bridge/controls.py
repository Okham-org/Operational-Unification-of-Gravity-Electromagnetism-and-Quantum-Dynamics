"""Exact synthetic clock, null, tidal and surface comparisons for §§16.32–35."""
from fractions import Fraction as F


def corrected(plus, minus, step):
    """Use squared clock ratios with zero higher-order remainder."""
    acceleration = (plus - minus) / (4 * step)
    return (plus + minus - 2) / (2 * step**2) - acceleration**2


def sky_row(x, y, z):
    assert x*x + y*y + z*z == 1
    return [2*x, 2*y, 2*z, x*x, y*y, z*z, 2*x*y, 2*x*z, 2*y*z]


def reconstruct(temporal, samples):
    """Solve nine linear equations directly, independently of the pair formulas."""
    directions = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0),
                  (0, 0, 1), (0, 0, -1), (F(3, 5), F(4, 5), 0),
                  (F(3, 5), 0, F(4, 5)), (0, F(3, 5), F(4, 5))]
    rows = [list(map(F, sky_row(*direction))) + [value - temporal]
            for direction, value in zip(directions, samples, strict=True)]
    for i in range(9):
        pivot = next(j for j in range(i, 9) if rows[j][i])
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [x / rows[i][i] for x in rows[i]]
        for j in range(9):
            if i != j:
                rows[j] = [a - rows[j][i] * b for a, b in zip(rows[j], rows[i])]
    return (temporal, *(row[-1] for row in rows))


def clock_and_sky():
    # Squared clock ratios in hundredths and nine separate null readings.
    pairs = [(122, 82), (66, 146), (173, 53)]
    q = [corrected(F(a, 100), F(b, 100), F(1, 10)) for a, b in pairs]
    assert q == [1, 2, 4]
    samples = (13, 9, 8, 16, 19, 7, F(289, 25), F(433, 25), 16)
    tensor = reconstruct(sum(q), samples)
    # Component order 00, 01, 02, 03, 11, 22, 33, 12, 13, 23.
    assert tensor == (7, 1, -2, 3, 4, 5, 6, 2, -1, 1)
    representative = reconstruct(F(0), samples)
    metric = (-1, 0, 0, 0, 1, 1, 1, 0, 0, 0)
    assert representative == tuple(t + sum(q)*g for t, g in zip(tensor, metric))
    # Neither reconstruction used this tenth direction.
    reserved = sky_row(F(2, 3), F(2, 3), F(1, 3))
    for form in (representative, tensor):
        assert form[0] + sum(t*x for t, x in zip(form[1:], reserved)) == F(127, 9)
    print("Clock sum 7. Both tensors predict 127/9 in the reserved direction.")


def radiation():
    # At r = 7 take W = r, B = 4/7 and a momentarily comoving inertial frame.
    # The clock pairs at step 1/10 use exact quadratic synthetic data.
    r = F(7)
    squared = [F(n, 34300) for n in (34299, 34302, 34302)]
    temporal = sum(corrected(s, s, F(1, 10)) for s in squared)
    null = F(4, 343)
    pressure = temporal - null/2
    density = 3*null/2 - temporal
    assert (density, pressure) == (F(3, 343), F(1, 343))
    # The radial derivatives here assume the inverse-square family.
    d_null, d_temporal = -2*null/r, -2*temporal/r
    assert (d_null/2 - d_temporal)/null == 1/(2*r)
    shift = F(1, 686)
    rho, p, cosmological = density + shift, pressure - shift, -shift
    assert rho + p == null and (rho + 3*p)/2 - cosmological == temporal

    # Hold the matter readings fixed and vary the Weyl term.
    ricci = density**2 + 3*pressure**2
    base = F(5, 3)*density**2 + 2*density*pressure + 3*pressure**2
    assert base/ricci == 2 and (base + 8*(2*density**2/3))/ricci == 6

    # Evaluate the surface derivative from the metric alone.
    lam = F(2, 7)
    assert lam**2 == F(4, 7)/r
    d_lam = -lam/(2*r)
    d_surface = d_lam*r**2 + 2*lam*r
    assert lam*d_surface == 2*r**2*temporal == F(6, 7)
    print("Radiation at r = 7. Curvature ratios 2 and 6. Surface comparison 6/7.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O.")
    clock_and_sky()
    radiation()
    print("PASS synthetic clock and curvature comparisons")
