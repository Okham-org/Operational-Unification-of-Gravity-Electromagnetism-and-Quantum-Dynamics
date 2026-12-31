"""Independent interval checks for the worked 389a1 example in Paper V."""

from fractions import Fraction
from math import comb, factorial, gcd, isqrt

from certificate import fourier_coefficients, prime_trace, reduced_form_derivative_tail, reduced_form_tail
from gaussian_box_certificate import (
    ONE, SCALE, Interval, decay_rate, exponential, modular_kernel, power,
)
from secant_rank_certificate import log_bounds

ABS_DERIVATIVES = ((1,), (1, 1), (1, 3, 1), (1, 7, 6, 1), (1, 15, 25, 10, 1))
EULERIAN = ((1,), (1, 1), (1, 4, 1), (1, 11, 11, 1), (1, 26, 66, 26, 1))


def bounds(lower, upper):
    return Interval(Interval.point(lower).low, Interval.point(upper).high)


def print_bounds(label, value):
    places = 9
    step = SCALE // 10**places
    lower = value.low // step
    upper = -(-value.high // step)
    print(f"{label}: ({lower / 10**places:.9f}, {upper / 10**places:.9f})")


def check_height_identity():
    # The polynomial on the left has degree at most six.
    for x in range(7):
        top = x**4 + 4*x*x - 2*x + 3
        bottom = 4*x**3 + 4*x*x - 8*x + 1
        assert (144 - 32*x - 48*x*x)*top + (-43 + 40*x - 4*x*x + 12*x**3)*bottom == 389


def polynomial(coefficients, value):
    result = Interval.point(0)
    for coefficient in reversed(coefficients):
        result = result * value + Interval.point(coefficient)
    return result


def fourth_derivative_bound(degree, right, decay, exp_left, exp_right):
    """Bound the fourth derivative of x^degree e^x f(exp(-decay e^x))."""
    max_q = exponential(decay * exp_left).reciprocal().high
    q = Interval(max_q, max_q)
    z = decay * exp_right
    inverse_gap = (ONE - q).reciprocal()
    sums = [
        power(z, k) * polynomial(coefficients, q) * power(inverse_gap, k + 2)
        for k, coefficients in enumerate(EULERIAN)
    ]
    result = Interval.point(0)
    for j in range(degree + 1):
        derivative = Interval.point(0)
        for k, coefficient in enumerate(ABS_DERIVATIVES[4 - j]):
            derivative = derivative + Interval.point(coefficient) * sums[k]
        factor = Fraction(comb(4, j) * factorial(degree), factorial(degree - j)) * right**(degree - j)
        result = result + Interval.point(factor) * derivative
    return (Interval.point(2) * exp_right * q * result).high


def moment_value(coefficients, decay, exp_x, x, degree):
    """Shorten the Fourier sum when the same geometric tail controls it."""
    argument_lower = (decay * exp_x).low
    cutoff = -(-32 * SCALE // argument_lower)
    return Interval.point(x**degree) * modular_kernel(coefficients[:cutoff + 1], exp_x, decay)


def moment(coefficients, conductor, degree, endpoint=8):
    """Enclose the signed reflected moment by outward-rounded Simpson panels."""
    decay = decay_rate(conductor)
    exp_end = exponential(Interval.point(endpoint))
    assert (decay * exp_end).low > 80 * SCALE
    assert exp_end.low > endpoint**degree * SCALE
    tail_denominator = 78 * exponential(Interval.point(80 - 2*endpoint)).low
    assert Fraction(8 * SCALE, tail_denominator) < Fraction(1, 10**20)
    subdivisions = 400
    panel_sum = Interval.point(0)
    derivative_sum = 0
    exp_left = ONE
    left_value = Interval.point(0)
    for k in range(endpoint * subdivisions):
        midpoint, right = Fraction(2*k + 1, 2*subdivisions), Fraction(k + 1, subdivisions)
        exp_midpoint = exponential(Interval.point(midpoint))
        exp_right = exponential(Interval.point(right))
        middle_value = moment_value(coefficients, decay, exp_midpoint, midpoint, degree)
        right_value = moment_value(coefficients, decay, exp_right, right, degree)
        panel_sum = panel_sum + left_value + Interval.point(4) * middle_value + right_value
        derivative_sum += fourth_derivative_bound(degree, right, decay, exp_left, exp_right)
        exp_left, left_value = exp_right, right_value
    estimate = panel_sum.divide_integer(6 * subdivisions)
    error = Interval.point(Fraction(derivative_sum, SCALE * 2880 * subdivisions**5)).high
    error += Interval.point(Fraction(1, 10**20)).high
    return Interval(estimate.low - error, estimate.high + error)


def rank_zero_value(coefficients, conductor):
    decay = decay_rate(conductor)
    assert modular_kernel(coefficients, ONE, decay).low > 0
    q = exponential(decay).reciprocal()
    value = Interval.point(0)
    for k in range(len(coefficients) - 1, 0, -1):
        value = (value + Interval.point(Fraction(2 * coefficients[k], k))) * q
    upper_q = Interval(q.high, q.high)
    tail = Interval.point(4) * power(upper_q, len(coefficients)) * (ONE - upper_q).reciprocal()
    return Interval(value.low - tail.high, value.high + tail.high)


def logarithmic_height_bounds(integer):
    exponent = integer.bit_length() - 1
    unit = 1 << exponent
    precision = 1 << 60
    floor = integer * precision // unit
    lower, _ = log_bounds(Fraction(floor, precision))
    _, upper = log_bounds(Fraction(floor + 1, precision))
    two_lower, two_upper = log_bounds(2)
    return lower + exponent * two_lower, upper + exponent * two_upper


def canonical_height(x, b_invariants, gcd_bound):
    """Use the BSD pairing diagonal lim h(x(2^k P))/4^k."""
    b2, b4, b6, b8 = b_invariants
    arch_bound = max(1 + abs(b4) + 2*abs(b6) + abs(b8), 4 + abs(b2) + 2*abs(b4) + abs(b6))
    numerator, denominator = x, 1
    doublings = 8
    for _ in range(doublings):
        x, z = numerator, denominator
        top = x**4 - b4*x*x*z*z - 2*b6*x*z**3 - b8*z**4
        bottom = 4*x**3*z + b2*x*x*z*z + 2*b4*x*z**3 + b6*z**4
        common = gcd(top, bottom)
        assert gcd_bound % common == 0
        numerator, denominator = top // common, bottom // common
        if denominator < 0:
            numerator, denominator = -numerator, -denominator
    lower, upper = logarithmic_height_bounds(max(abs(numerator), abs(denominator)))
    lower -= log_bounds(gcd_bound)[1] / 3
    upper += log_bounds(arch_bound)[1] / 3
    return bounds(lower / 4**doublings, upper / 4**doublings)


def cubic(x):
    return 4*x**3 + 4*x**2 - 8*x + 1


def root_interval(evaluate, left, right):
    left, right = Fraction(left), Fraction(right)
    assert evaluate(left) * evaluate(right) < 0
    for _ in range(52):
        center = (left + right) / 2
        if evaluate(center) * evaluate(left) > 0:
            left = center
        else:
            right = center
    return bounds(left, right)


def square_root(interval):
    assert interval.low > 0
    return Interval(isqrt(interval.low*SCALE), isqrt(interval.high*SCALE) + 1)


def real_period(evaluate, brackets):
    alpha, beta, gamma = (root_interval(evaluate, *interval) for interval in brackets)
    gap_alpha, gap_beta = gamma - alpha, gamma - beta
    lower = upper = 0
    subdivisions = 2000
    for k in range(subdivisions):
        u = bounds(Fraction(k, subdivisions), Fraction(k + 1, subdivisions))
        square_u, square_complement = power(u, 2), power(ONE - u, 2)
        factor_a = square_u + gap_alpha * square_complement
        factor_b = square_u + gap_beta * square_complement
        value = square_root(factor_a * factor_b).reciprocal()
        lower += value.low
        upper += value.high
    return Interval(4 * lower // subdivisions, -(-4 * upper // subdivisions))


def check_local_factors(invariants):
    models = [invariants, (0, -2, 0, -8, -2), (0, -1, 0, -37, -51)]
    assert 3 - prime_trace(2, invariants) == 5
    counts = [4 - prime_trace(3, model) for model in models]
    assert counts == [6, 6, 2]
    assert Fraction(counts[2]**2, counts[0] * counts[1]) == Fraction(1, 9)

    a_389 = prime_trace(389, invariants)
    assert a_389 == 1
    assert Fraction(389 - a_389, 389 + a_389) == Fraction(194, 195)
    for model in models:
        assert gcd(8 - prime_trace(7, model), 12 - prime_trace(11, model)) == 1

    # These polynomial substitutions have degree three, so four exact values suffice.
    for x in range(4):
        x0, x1 = -2*x, -4*x - 1
        assert x0**3 - 2*x0**2 - 8*x0 - 2 == -2*cubic(x)
        assert x1**3 - x1**2 - 37*x1 - 51 == -16*cubic(x)
        assert x1**3 - x1**2 - 37*x1 - 51 == 8*(x0**3 - 2*x0**2 - 8*x0 - 2)

    for x in range(4):
        assert (x**3 - 2*x*x - 8*x - 2) % 4 == 2 or x % 2
    for x in range(64):
        value = x**3 - 4*x*x - 32*x - 16
        if x % 4 == 0:
            assert value % 64 == 48
        if x % 4 == 2:
            assert value % 16 == 8


def check_twist_signs(minus_two, minus_one):
    """Certify positivity of the reflected kernels before the Fricke endpoint."""
    for coefficients, conductor, cap, switch in [
        (minus_two, 64 * 389, Fraction(481, 500), 96),
        (minus_one, 16 * 389, Fraction(37, 40), 86),
    ]:
        q0 = exponential(decay_rate(conductor)).reciprocal()
        assert q0.high < Interval.point(cap).low
        form = coefficients[1:]
        tail_bound = Interval.point(reduced_form_tail(len(form), cap)).high
        for k in range(switch):
            tile = bounds(Fraction(k, 100), Fraction(k + 1, 100))
            assert polynomial(form, tile).low > tail_bound
        if conductor == 64 * 389:
            assert polynomial(form, bounds(Fraction(96, 100), cap)).low > tail_bound
            continue
        assert q0.low > Interval.point(Fraction(switch, 100)).high
        derivative = [k * c for k, c in enumerate(form[1:], start=1)]
        derivative_tail = Interval.point(reduced_form_derivative_tail(len(form), cap)).high
        for k in range(switch, 93):
            tile = bounds(Fraction(k, 100), min(Fraction(k + 1, 100), cap))
            assert polynomial(derivative, tile).high < -derivative_tail


def heegner_checks(minus_one, minus_two, period_e, normalized_f1):
    """Certify the integer calibrations for the split discriminant -7."""
    chi = (0, 1, 1, -1, 1, -1, -1)
    twist_b = [value * chi[k % 7] for k, value in enumerate(minus_one[:1201])]
    twist_c = [value * chi[k % 7] for k, value in enumerate(minus_two)]
    value_b = rank_zero_value(twist_b, 28**2 * 389)
    period_b = period_e * (Interval.point(2) * square_root(Interval.point(7))).reciprocal()
    ratio_b = value_b * period_b.reciprocal()
    assert ratio_b.low > Interval.point(Fraction(15, 4)).high
    assert ratio_b.high < Interval.point(Fraction(17, 4)).low

    conductor_c = 56**2 * 389
    value_c = Interval.point(2) * decay_rate(conductor_c) * moment(twist_c, conductor_c, 1, endpoint=10)
    period_c = period_e * square_root(Interval.point(14)).reciprocal()
    ratio_c = value_c * period_c.reciprocal()
    assert ratio_c.low > 0
    assert ratio_c.high < Interval.point(8).low
    assert Fraction(8, 9) < log_bounds(3)[0]
    assert [x**3 + 14*x*x - 392*x + 686 for x in range(-2, 3)] == [1518, 1091, 686, 309, -34]

    f1 = (0, -4, 0, -32, -16)
    assert [p + 1 - prime_trace(p, f1) for p in (11, 67)] == [8, 63]
    f0 = (0, -2, 0, -8, -2)
    assert [p + 1 - prime_trace(p, f0) for p in (11, 67)] == [16, 73]
    assert normalized_f1.low > Interval.point(Fraction(1, 4)).high
    assert normalized_f1.high < Interval.point(Fraction(9, 4)).low
    return ratio_b, ratio_c


def check_example():
    invariants = (0, 1, 1, -2, 0)
    check_local_factors(invariants)
    check_height_identity()
    coefficients = fourier_coefficients(invariants, {389}, 4800)
    minus_two = [value * (0, 1, 0, 1, 0, -1, 0, -1)[k % 8]
                 for k, value in enumerate(coefficients)]
    minus_one = [value * (0, 1, 0, -1)[k % 4] for k, value in enumerate(coefficients)]
    check_twist_signs(minus_two[:701], minus_one[:701])
    lead_e = decay_rate(389) * moment(coefficients[:257], 389, 2)
    lead_f0 = rank_zero_value(minus_two[:701], 64 * 389)
    lead_f1 = Interval.point(2) * decay_rate(16 * 389) * moment(minus_one[:513], 16 * 389, 1)
    assert lead_e.low > 0 and lead_f0.low > 0 and lead_f1.low > 0
    relative = lead_e * lead_f0 * power(lead_f1.reciprocal(), 2)
    height_p, height_q, height_sum = (canonical_height(x, (4, -4, 1, -3), 389) for x in (0, 1, -2))
    pairing = (height_sum - height_p - height_q).divide_integer(2)
    regulator = height_p * height_q - power(pairing, 2)
    period = real_period(cubic, [(-3, -1), (0, Fraction(1, 2)), (Fraction(1, 2), 1)])
    normalized = lead_e * (period * regulator).reciprocal()
    period_f0 = real_period(lambda x: 4*(x**3 - 2*x*x - 8*x - 2), [(-2, -1), (-1, 0), (4, 5)])
    period_f1 = period_f0 * square_root(Interval.point(2)).reciprocal()
    regulator_f1 = canonical_height(13, (-16, -64, -64, -768), 1)
    assert regulator_f1.high < Interval.point(4 * log_bounds(2)[0]).low
    assert all(value < 0 or isqrt(value)**2 != value for value in (11, -16, -51))
    normalized_f0 = lead_f0 * period_f0.reciprocal()
    normalized_f1 = lead_f1 * (period_f1 * regulator_f1).reciprocal()
    discrepancy = normalized * normalized_f0 * power(normalized_f1.reciprocal(), 2)
    ratio_b, ratio_c = heegner_checks(minus_one, minus_two, period, normalized_f1)
    for label, value in [
        ("L''(389a1,1)/2", lead_e), ("L(389a1^(-2),1)", lead_f0),
        ("L'(389a1^(-1),1)", lead_f1), ("Paper V relative value", relative),
        ("Full real period", period), ("BSD regulator", regulator),
        ("389a1 normalized without Sha", normalized), ("Twist -2 normalized without Sha", normalized_f0),
        ("Twist -1 normalized without Sha", normalized_f1),
        ("Relative discrepancy without Sha", discrepancy),
        ("Heegner twist L(389a1^(7),1)/period", ratio_b),
        ("Heegner twist L'(389a1^(14),1)/period", ratio_c),
    ]:
        print_bounds(label, value)
    assert normalized.low > Interval.point(Fraction(98, 100)).high
    assert normalized.high < Interval.point(Fraction(102, 100)).low
    assert relative.low > Interval.point(Fraction(743252, 10**7)).high
    assert relative.high < Interval.point(Fraction(743256, 10**7)).low
    assert normalized_f0.low > Interval.point(Fraction(3, 4)).high
    assert normalized_f0.high < Interval.point(Fraction(5, 4)).low


if __name__ == "__main__":
    check_example()
