"""Rational upper bounds for analytic ranks from the secant explicit formula."""

from fractions import Fraction
from math import gcd, isqrt

from certificate import prime_trace


def small_log_bounds(value):
    """Enclose log(value) for 1 <= value <= 2 by its atanh series."""
    z = (value - 1) / (value + 1)
    partial = 2 * sum(z**k / k for k in range(1, 24, 2))
    return partial, partial + 2 * z**25 / (25 * (1 - z*z))


def log_bounds(value):
    reduced = Fraction(value)
    assert reduced >= 1
    exponent = 0
    while reduced > 2:
        reduced /= 2
        exponent += 1
    lower, upper = small_log_bounds(reduced)
    log_two_lower, log_two_upper = small_log_bounds(Fraction(2))
    return lower + exponent * log_two_lower, upper + exponent * log_two_upper


def conductor_and_root_number(invariants, bad_primes):
    a1, a2, a3, a4, a6 = invariants
    b2 = a1*a1 + 4*a2
    b4 = 2*a4 + a1*a3
    b6 = a3*a3 + 4*a6
    b8 = a1*a1*a6 + 4*a2*a6 - a1*a3*a4 + a2*a3*a3 - a4*a4
    discriminant = -b2*b2*b8 - 8*b4**3 - 27*b6*b6 + 9*b2*b4*b6
    c4 = b2*b2 - 24*b4
    assert gcd(c4, discriminant) == 1
    remaining = abs(discriminant)
    conductor, sign = 1, -1
    for p in bad_primes:
        assert p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))
        assert remaining % p == 0
        while remaining % p == 0:
            remaining //= p
        a_p = prime_trace(p, invariants)
        assert abs(a_p) == 1
        conductor *= p
        sign *= -a_p
    assert remaining == 1
    return conductor, sign


def prime_sum_lower(invariants, bad_primes, cutoff):
    total = Fraction(0)
    for p in range(2, cutoff + 1):
        if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        a_p = prime_trace(p, invariants)
        log_lower, log_upper = log_bounds(p)
        previous, current, power = 2, a_p, p
        correction = 0 if p in bad_primes else p
        while power <= cutoff:
            weight = Fraction(2 * current, power**2 + 1)
            total += weight * (log_lower if weight >= 0 else log_upper)
            previous, current = current, a_p*current - correction*previous
            power *= p
    return total


def secant_upper(invariants, bad_primes, cutoff):
    conductor, sign = conductor_and_root_number(invariants, bad_primes)
    pi_lower, pi_upper = Fraction(157, 50), Fraction(22, 7)
    gamma_lower = Fraction(1, 2)
    assert sum(Fraction(1, n) for n in range(1, 7)) - log_bounds(7)[1] > gamma_lower
    tail = 8 * (log_bounds(cutoff)[1] + 2) / isqrt(cutoff)
    bracket = (log_bounds(conductor)[1]/2 - log_bounds(2*pi_lower)[0] - gamma_lower
               + pi_upper/4 - log_bounds(2)[0]/2
               - prime_sum_lower(invariants, bad_primes, cutoff) + tail)
    assert bracket > 0
    return sign, 2 * bracket / pi_lower


if __name__ == "__main__":
    for label, invariants, bad, sign, bound in [
        ("37a1", (0, 0, 1, -1, 0), (37,), -1, 3),
        ("446d1", (1, -1, 0, -4, 4), (2, 223), 1, 4),
        ("11197a1", (1, -1, 1, -6, 0), (11197,), -1, 5),
        ("conductor 11642", (1, -1, 0, -16, 28), (2, 5821), -1, 5),
        ("conductor 12279", (0, -1, 1, -10, 12), (3, 4093), -1, 5),
        ("conductor 13766", (1, 0, 1, -23, 42), (2, 6883), -1, 5),
    ]:
        actual_sign, upper = secant_upper(invariants, bad, 1000)
        assert actual_sign == sign and upper < bound
        print(f"{label}: root number {sign:+d}, analytic rank upper bound {float(upper):.6f} (rounded).")
