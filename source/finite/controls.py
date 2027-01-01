"""Reproduce the finite-resolution examples from synthetic inputs. Python 3.10+."""
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def moments(x, y, z):
    # Eliminate z^2 using the unit sphere. Keep the constant monomial.
    assert x*x + y*y + z*z == 1
    return (1, x, y, z, x*x, y*y, x*y, x*z, y*z)


def sky_weights(sign=1):
    # Match nine independent polynomial moments to the reserved direction.
    a, b = F(3, 5), F(4, 5)
    directions = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0),
                  (0, 0, 1), (0, 0, -1), (a, b, 0), (a, 0, b), (0, a, b)]
    target = (F(2*sign, 3), F(2*sign, 3), F(sign, 3))
    columns = [moments(*d) for d in directions + [target]]
    system = [list(map(F, row)) for row in zip(*columns)]
    for i in range(9):
        pivot = next(j for j in range(i, 9) if system[j][i])
        system[i], system[pivot] = system[pivot], system[i]
        scale = system[i][i]
        system[i] = [x/scale for x in system[i]]
        for j in range(i+1, 9):
            factor = system[j][i]
            system[j] = [x - factor*y for x, y in zip(system[j], system[i])]
    w = [F(0)]*9
    for i in reversed(range(9)):
        w[i] = system[i][-1] - dot(system[i][i+1:9], w[i+1:])
    for row in zip(*columns):
        assert dot(row[:9], w) == row[9]
    assert dot(w, [z*z for _, _, z in directions]) == target[2]**2
    return tuple(w)


def sky():
    w = sky_weights()
    assert sum(w) == 1 and sum(map(abs, w)) == F(77, 27)
    # Positive residual means the tenth reading exceeds its prediction.
    coefficients = tuple(-x for x in w) + (F(1),)
    amplification = sum(map(abs, coefficients))
    assert amplification == F(104, 27)
    assert sum(coefficients) == 0  # Any common additive offset cancels.
    readings = (13, 9, 8, 16, 19, 7, F(289, 25), F(433, 25), 16)
    prediction = dot(w, readings)
    assert prediction == F(127, 9)
    error = F(1, 100)
    bound = amplification*error
    residuals = [dot(coefficients, errors)
                 for errors in product((-error, error), repeat=10)]
    assert len(residuals) == 1024
    assert min(residuals) == -bound and max(residuals) == bound == F(26, 675)
    assert residuals[0] == residuals[-1] == 0
    assert prediction - bound == F(9499, 675)
    assert prediction + bound == F(9551, 675)

    # Construct an exact underlying quadratic record at minimal uniform error.
    # The first nine corrected entries always have an interpolant.
    excess = F(1, 25)
    for gap in (-bound, F(0), bound, excess):
        observed = readings + (prediction + gap,)
        residual = dot(coefficients, observed)
        minimum = abs(residual)/amplification
        correction = tuple(-residual/amplification * (1 if c > 0 else -1)
                           for c in coefficients)
        exact = [x+y for x, y in zip(observed, correction)]
        assert dot(coefficients, exact) == 0
        assert max(map(abs, correction)) == minimum
        assert (minimum <= error) == (abs(gap) <= bound)
    assert (prediction + excess, excess - bound, excess/amplification) == (
        F(3184, 225), F(1, 675), F(27, 2600))
    print("Sky weights (+x -x +y -y +z -z xy xz yz)", *w)
    print("Weight sum 1. Prediction norm 77/27. Residual norm", amplification)
    print("Sky vertices", len(residuals), "  Common additive offset cancels.")
    print("Prediction", prediction, "  Reading error", error, "  Residual limit", bound)
    print("Admissible tenth reading", prediction - bound, "to", prediction + bound)
    print("Outside example", prediction + excess, "  Excess", excess - bound,
          "  Minimum uniform error", excess/amplification)
    opposite_rays(w, readings, error)


def normal(x, y):
    """Primitive integer normal to a nonzero column, up to sign."""
    scale = lcm(x.denominator, y.denominator)
    a, b = int(y*scale), -int(x*scale)
    divisor = gcd(a, b)
    assert divisor
    if a < 0 or (a == 0 and b < 0):
        divisor = -divisor
    return a//divisor, b//divisor


def opposite_rays(plus, readings, delta):
    minus = sky_weights(-1)
    assert sum(minus) == 1 and sum(map(abs, minus)) == F(55, 9)
    predicted = (dot(plus, readings), dot(minus, readings))
    assert predicted == (F(127, 9), F(115, 9))
    observed = readings + (predicted[0] + 3*delta, predicted[1] - 3*delta)
    rows = (tuple(-x for x in plus) + (F(1), F(0)),
            tuple(-x for x in minus) + (F(0), F(1)))
    residuals = tuple(dot(row, observed) for row in rows)
    assert residuals == (3*delta, -3*delta)
    assert all(sum(row) == 0 for row in rows)

    # Each separate fit can change the nine shared entries in its own way.
    separate = []
    for row, residual in zip(rows, residuals):
        norm = sum(map(abs, row))
        adjustments = [-residual/norm * ((c > 0) - (c < 0)) for c in row]
        fit = [x+d for x, d in zip(observed, adjustments)]
        assert dot(row, fit) == 0
        assert max(map(abs, adjustments)) == abs(residual)/norm < delta
        separate.append(abs(residual)/norm)
    assert separate == [F(81, 104)*delta, F(27, 64)*delta]

    # The residual image of the unit error box is a planar zonotope.
    # Its edges are parallel to columns of the two-row residual map.
    columns = list(zip(*rows))
    normals = {normal(x, y) for x, y in columns}
    vertices = [(dot(rows[0], e), dot(rows[1], e))
                for e in product((-1, 1), repeat=11)]
    assert len(normals) == 9 and len(vertices) == 2048
    bounds = {}
    for direction in normals:
        support = sum(abs(dot(direction, col)) for col in columns)
        projections = [dot(direction, point) for point in vertices]
        assert min(projections) == -support and max(projections) == support
        bounds[direction] = abs(dot(direction, residuals))/support
    minimum = max(bounds.values())
    assert [n for n in normals if bounds[n] == minimum] == [(7, -4)]
    contrast = dot((7, -4), residuals)
    limit = delta * sum(abs(dot((7, -4), col)) for col in columns)
    assert contrast == 33*delta > limit == F(244, 9)*delta
    assert minimum == F(297, 244)*delta

    # Adding this single correction to all eleven observations attains the
    # lower bound. This proves sharpness independently of the normal sweep.
    pattern = (1, -1, 1, -1, F(-7, 33), -1, 1, 1, 1, -1, 1)
    exact = [x + minimum*c for x, c in zip(observed, pattern, strict=True)]
    assert max(abs(x-y) for x, y in zip(observed, exact)) == minimum
    assert dot(plus, exact[:9]) == exact[9]
    assert dot(minus, exact[:9]) == exact[10]
    print("Opposite weights", *minus)
    print("Opposite prediction", predicted[1], "  Residual norm", sum(map(abs, rows[1])))
    print("Two-ray residuals", *residuals, "  Separate minimum errors", *separate)
    print("Projected box corners", len(vertices), "  Distinct unsigned normals", len(normals))
    print("Contrast 7 r+ - 4 r-", contrast, "  Limit", limit)
    print("Minimum common error", minimum, "  Multiple of delta", minimum/delta)


def corrected(x, y, h):
    return (x + y - 2)/(2*h**2) - ((x - y)/(4*h))**2


def clocks():
    # Per squared ratio the total bound includes any finite-step remainder.
    r, h, error = F(7), F(1, 10), F(1, 3430000)
    null, null_error = F(4, 343), F(1, 34300)
    pairs = [(F(n, 34300), F(n, 34300)) for n in (34299, 34302, 34302)]
    # The partial derivatives are (4 +/- (x-y))/(8*h^2). Each is positive
    # throughout its box, so the complete range is attained at two corners.
    assert all(abs(x-y) + 2*error < 4 for x, y in pairs)
    central = sum(corrected(x, y, h) for x, y in pairs)
    radius = 3*error/h**2
    assert central == F(3, 343) and radius == F(3, 34300)
    clock_sums = [
        sum(corrected(x + d[2*i], y + d[2*i+1], h)
            for i, (x, y) in enumerate(pairs))
        for d in product((-error, error), repeat=6)
    ]
    assert len(clock_sums) == 64
    assert (min(clock_sums), max(clock_sums)) == (central-radius, central+radius)
    # H varies separately. Matter inversion assumes a comoving perfect fluid,
    # zero cosmological term and the Einstein identification in absorbed units.
    endpoints = (null - null_error, null + null_error)
    records = [(q, 3*H/2 - q, q - H/2, 2*r**2*q)
               for q, H in product(clock_sums, endpoints)]
    assert len(records) == 128
    targets = (("Q_T", 297, 303, 34300), ("rho", 591, 609, 68600),
               ("p", 193, 207, 68600), ("2 r^2 Q_T", 297, 303, 350))
    print("Clock vertices", len(clock_sums), "  Including both H endpoints", len(records))
    for (name, lo, hi, denominator), values in zip(targets, zip(*records), strict=True):
        assert (min(values), max(values)) == (F(lo, denominator), F(hi, denominator))
        print(name, min(values), "to", max(values))
    return radius


def pressure_test(clock_radius):
    # Two gain pairs at a known zero. Radiation cannot separate the laws.
    def predictions(w):
        return F(1, 2) + F(3, 2)*w, F(2, 3) + w

    assert predictions(F(1, 3)) == (1, 1)
    # A different hypothetical preparation fixes w and rho independently.
    # Assume the same clock error bound. Do not infer rho from the clock sum.
    density = F(3, 343)
    first, second = predictions(F(1, 4))
    threshold = (second-first)/2
    ratio_error = clock_radius/density
    assert (first, second, threshold) == (F(7, 8), F(11, 12), F(1, 48))
    assert first + threshold == second - threshold
    assert ratio_error == F(1, 100) < threshold
    margin = (second - ratio_error) - (first + ratio_error)
    assert margin == F(13, 600)
    print("Radiation gives 1 for both pressure laws.")
    print("Separate w = 1/4 design with independent exact rho", density)
    print("Q/rho error", ratio_error, "  Strict threshold", threshold,
          "  Interval gap", margin)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O.")
    sky()
    pressure_test(clocks())
    print("PASS exact synthetic finite-resolution checks")
