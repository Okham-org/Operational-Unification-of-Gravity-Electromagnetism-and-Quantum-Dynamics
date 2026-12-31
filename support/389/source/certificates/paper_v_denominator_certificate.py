"""A sharper certified enclosure for the rank-two real BSD quotient of 389a1."""

from fractions import Fraction

from certificate import fourier_coefficients
from gaussian_box_certificate import Interval, ONE, SCALE, exponential, modular_kernel, power
from paper_v_certificate import bounds, cubic, polynomial, root_interval, square_root
from secant_rank_certificate import log_bounds


def pi_enclosure():
    # Machin's identity with consecutive alternating-series partial sums.
    def arctangent(inverse):
        terms = [Fraction((-1)**k, (2*k + 1) * inverse**(2*k + 1)) for k in range(25)]
        return bounds(sum(terms[:-1]), sum(terms))

    return Interval.point(16) * arctangent(5) - Interval.point(4) * arctangent(239)


def reflected_area(pi):
    c = Interval.point(2) * pi * square_root(Interval.point(389)).reciprocal()
    assert Fraction(c.low, SCALE) * Fraction(7, 8) > Fraction(1, 4)
    steps_per_unit = 20
    endpoint = 6
    total = Interval.point(0)
    coefficients = fourier_coefficients((0, 1, 1, -2, 0), {389}, 200)
    for k in range(1, endpoint*steps_per_unit + 1):
        t = Interval.point(Fraction(k, steps_per_unit))
        total = total + power(t, 2) * modular_kernel(coefficients, exponential(t), c)
    # Strip bound at half-width 1/2 for the even integrand t^2 K(t).
    trap_denominator = exponential(Interval.point(steps_per_unit) * pi) - ONE
    half_line_error = Interval.point(3200) * trap_denominator.reciprocal()
    # Monotone real tail with e^6 > 400, integrated after u = e^t.
    assert exponential(Interval.point(endpoint)).low > 400*SCALE
    tail = Interval.point(161600) * exponential(Interval.point(100)).reciprocal()
    approximation = total.divide_integer(steps_per_unit)
    error = half_line_error.high + tail.high
    return c * Interval(approximation.low - error, approximation.high + error)


def full_real_period(pi):
    a = root_interval(cubic, -3, -1)
    b = root_interval(cubic, 0, Fraction(1, 2))
    c = root_interval(cubic, Fraction(3, 4), 1)
    high = square_root(c - a)
    low = square_root(c - b)
    for _ in range(8):
        high, low = (high + low).divide_integer(2), square_root(high * low)
    return Interval.point(2) * pi * Interval(low.low, high.high).reciprocal()


def log_enclosure(interval):
    # Reduce the logarithm argument before using the existing atanh enclosure.
    for _ in range(4):
        interval = square_root(interval)
    lower, _ = log_bounds(Fraction(interval.low, SCALE))
    _, upper = log_bounds(Fraction(interval.high, SCALE))
    return bounds(16 * lower, 16 * upper)


def integral_point_height(x):
    """Sum the logarithms of the positive primitive duplication numerators."""
    top = x**4 + 4*x*x - 2*x + 3
    bottom = cubic(x)
    height = log_enclosure(Interval.point(top)).divide_integer(4)
    ratio = Interval.point(Fraction(bottom, top))
    doublings = 30
    ratio_cap = Interval.point(Fraction(4, 3)).high
    for k in range(1, doublings):
        # All doubles are on the identity component, where x > 3/4.
        ratio = Interval(max(0, ratio.low), min(ratio_cap, ratio.high))
        top_factor = polynomial((1, 0, 4, -2, 3), ratio)
        top_factor = Interval(max(SCALE, top_factor.low), top_factor.high)
        height = height + log_enclosure(top_factor).divide_integer(4**(k + 1))
        ratio = polynomial((0, 4, 4, -8, 1), ratio) * top_factor.reciprocal()
    # On [0,4/3], 1 <= F(1,r) <= 17*(4/3)^4 < 54.
    tail = log_enclosure(Interval.point(54)).divide_integer(3 * 4**doublings)
    return Interval(height.low, height.high + tail.high)


def normalized_area():
    pi = pi_enclosure()
    hp, hq, hpq = (integral_point_height(x) for x in (0, 1, -2))
    pairing = (hpq - hp - hq).divide_integer(2)
    regulator = hp * hq - power(pairing, 2)
    return reflected_area(pi) * (full_real_period(pi) * regulator).reciprocal()


if __name__ == "__main__":
    ratio = normalized_area()
    lower = Fraction(ratio.low, SCALE)
    upper = Fraction(ratio.high, SCALE)
    radius = Fraction(6, 10**17)
    assert 1 - radius < lower <= upper < 1 + radius
    endpoints = []
    for value in (ratio.low, ratio.high):
        integer, digits = divmod(value, SCALE)
        endpoints.append(f"{integer}.{digits:030d}")
    print(f"Normalized area in [{endpoints[0]}, {endpoints[1]}]")
    print(f"Lower bound for a reduced denominator if rational and unequal to one: {1 // radius + 1:,}")
