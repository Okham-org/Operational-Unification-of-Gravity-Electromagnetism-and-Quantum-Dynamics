"""Certify the finite winding norm for the cyclic degree-97 base change."""

from fractions import Fraction
from math import comb, factorial, gcd, isqrt

from certificate import fourier_coefficients, prime_trace
from gaussian_box_certificate import Interval, ONE, SCALE, exponential, power
from paper_v_denominator_certificate import full_real_period, pi_enclosure

LEVEL = 389
DEGREE = 97
MODEL = (0, 1, 1, -2, 0)


def cosine(argument):
    square = power(argument, 2)
    term = total = ONE
    for k in range(1, 25):
        term = (term * square).divide_integer((2*k - 1) * (2*k))
        total = total - term if k % 2 else total + term
    tail = Interval.point(Fraction(22, 7)**50 / factorial(50)).high
    return Interval(total.low - tail, total.high + tail)


def cusp_values(pi):
    cutoff = 760
    coefficients = fourier_coefficients(MODEL, {LEVEL}, cutoff)
    q = exponential(pi * Interval.point(Fraction(2, LEVEL))).reciprocal()
    cosines = [cosine(pi * Interval.point(Fraction(2 * min(j, LEVEL-j), LEVEL)))
               for j in range(LEVEL)]
    powers = [ONE]
    for _ in range(cutoff):
        powers.append(powers[-1] * q)
    weights = [(powers[n] * Interval.point(Fraction(coefficients[n], n)), n)
               for n in range(1, cutoff + 1)]
    values = []
    for a in range(LEVEL):
        total = Interval.point(0)
        for weight, n in weights:
            total = total + weight * cosines[n * a % LEVEL]
        values.append(total)
    tail = Interval.point(4) * powers[-1] * q * (ONE - q).reciprocal()
    return values, Interval(-tail.high, tail.high)


def winding_polynomial(pi):
    values, tail = cusp_values(pi)
    inverse_half_period = full_real_period(pi).divide_integer(2).reciprocal()
    logarithms = {pow(2, j, LEVEL): j for j in range(LEVEL - 1)}
    assert len(logarithms) == LEVEL - 1
    coefficients = [0] * DEGREE
    for a, j in logarithms.items():
        other = -pow(a, -1, LEVEL) % LEVEL
        interval = (values[a] - values[other] + tail) * inverse_half_period
        minimum = -(-interval.low // SCALE)
        assert minimum == interval.high // SCALE
        coefficients[j % DEGREE] += minimum
    assert all(value % 2 == 0 for value in coefficients)
    return [value // 2 for value in coefficients]


def bareiss(matrix):
    """Fraction-free determinant, with row pivoting."""
    sign = previous = 1
    for k in range(len(matrix) - 1):
        if matrix[k][k] == 0:
            pivot_row = next((i for i in range(k + 1, len(matrix)) if matrix[i][k]), None)
            if pivot_row is None:
                return 0
            matrix[k], matrix[pivot_row] = matrix[pivot_row], matrix[k]
            sign = -sign
        pivot = matrix[k][k]
        for row in matrix[k + 1:]:
            for j in range(k + 1, len(matrix)):
                row[j], remainder = divmod(pivot * row[j] - row[k] * matrix[k][j], previous)
                assert not remainder
            row[k] = 0
        previous = pivot
    return sign * matrix[-1][-1]


def check_winding():
    coefficients = winding_polynomial(pi_enclosure())
    leading = [sum(coefficients[k] * comb(k, j) for k in range(j, DEGREE)) for j in range(5)]
    assert leading == [0, 0, 0, -5065, -238055]
    # Multiplication on Q[X]/Phi_97, reducing X^96 to -1-X-...-X^95.
    matrix = [[coefficients[(i - j) % DEGREE] - coefficients[(DEGREE - 1 - j) % DEGREE]
               for j in range(DEGREE - 1)] for i in range(DEGREE - 1)]
    square_root_of_multiplier = 187022866628199982766488387
    assert bareiss(matrix) == DEGREE**3 * square_root_of_multiplier**2
    split_primes = (2333, 3889)
    assert all(all(p % d for d in range(2, isqrt(p) + 1)) for p in split_primes)
    assert all(pow(p, 4, LEVEL) == 1 for p in split_primes)
    counts = [p + 1 - prime_trace(p, MODEL) for p in split_primes]
    assert counts == [2317, 3925] and gcd(*counts) == 1
    assert counts[0] % split_primes[1] and counts[1] % split_primes[0]
    print(f"Degree-97 winding coefficients: {leading}")
    print(f"Cyclotomic norm / 97^3: {square_root_of_multiplier}^2")
    print(f"Reduction orders at the two split primes: {counts}")


def check_quadratic_inputs():
    traces = {p: prime_trace(p, MODEL) for p in (5, 11, 19, 31)}
    split = {p: p + 1 - trace for p, trace in traces.items()}
    inert = {p: (p + 1)**2 - trace**2 for p, trace in traces.items()}
    assert (inert[5], split[11]) == (27, 16)
    assert (split[5], inert[11]) == (9, 128)
    assert (split[19], split[31]) == (15, 28)
    assert 6 * (40 * 284)**4 < 10**17 < 6 * (40 * 285)**4


if __name__ == "__main__":
    check_quadratic_inputs()
    check_winding()
