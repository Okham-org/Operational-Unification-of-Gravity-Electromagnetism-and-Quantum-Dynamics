"""Exact Fourier bounds for reflected elliptic Mellin integrals."""

from fractions import Fraction
from math import comb, factorial, isqrt

def prime_trace(p, invariants):
    a1, a2, a3, a4, a6 = invariants
    if p == 2:
        return p - sum(
            (y*y + a1*x*y + a3*y - x**3 - a2*x*x - a4*x - a6) % p == 0
            for x in range(p) for y in range(p)
        )
    quadratic_symbol = [-1] * p
    quadratic_symbol[0] = 0
    for k in range(1, (p+1)//2):
        quadratic_symbol[k*k % p] = 1
    return -sum(
        quadratic_symbol[((a1*x+a3)**2 + 4*(x**3+a2*x*x+a4*x+a6)) % p]
        for x in range(p)
    )


def fourier_coefficients(invariants, bad_primes, cutoff):
    coefficients = [0, 1]
    for n in range(2, cutoff + 1):
        prime = next((p for p in range(2, isqrt(n) + 1) if n % p == 0), n)
        if prime == n:
            coefficients.append(prime_trace(n, invariants))
            continue

        quotient = n // prime
        coefficient = coefficients[prime] * coefficients[quotient]
        if prime not in bad_primes and quotient % prime == 0:
            coefficient -= prime * coefficients[quotient // prime]
        coefficients.append(coefficient)
    return coefficients


def reduced_form_tail(cutoff, q):
    return 2 * q**cutoff * ((cutoff + 1) - cutoff * q) / (1 - q) ** 2


def reduced_form_derivative_tail(cutoff, q):
    return (
        2 * cutoff * (cutoff + 1) * q ** (cutoff - 1) / (1 - q)
        + 4 * (cutoff + 1) * q**cutoff / (1 - q) ** 2
        + 4 * q ** (cutoff + 1) / (1 - q) ** 3
    )


def reduced_form_bounds(coefficients, q):
    """Enclose f(q)/q using |a_n| <= 2n and the geometric tail."""
    cutoff = len(coefficients) - 1
    partial_sum = sum(coefficients[n] * q ** (n - 1) for n in range(1, cutoff + 1))
    tail = reduced_form_tail(cutoff, q)
    return partial_sum - tail, partial_sum + tail


def reduced_form_derivative_upper_bound(coefficients, right):
    """Bound (f(q)/q)' on [0, right] using Bernstein coefficients."""
    cutoff = len(coefficients) - 1
    degree = cutoff - 2
    power_coefficients = [
        (j + 1) * coefficients[j + 2] * right**j for j in range(degree + 1)
    ]
    bernstein_maximum = max(
        sum(
            power_coefficients[j] * Fraction(comb(k, j), comb(degree, j))
            for j in range(k + 1)
        )
        for k in range(degree + 1)
    )
    return bernstein_maximum + reduced_form_derivative_tail(cutoff, right)


def polynomial_bounds(coefficients, left, right):
    """Enclose a polynomial by interval Horner evaluation for 0 <= left <= right."""
    lower = upper = 0
    for coefficient in reversed(coefficients):
        lower = coefficient + lower * (left if lower >= 0 else right)
        upper = coefficient + upper * (right if upper >= 0 else left)
    return lower, upper


def central_series_lower_bound(coefficients, left, right):
    """Bound 2 sum a_n q^n/n on [left, right] for root number +1."""
    cutoff = len(coefficients) - 1
    lower_sum = sum(
        Fraction(2 * coefficient, n) * (left if coefficient >= 0 else right) ** n
        for n, coefficient in enumerate(coefficients[1:], start=1)
    )
    return lower_sum - 4 * right ** (cutoff + 1) / (1 - right)


def check_389():
    coefficients_through_bad_prime = fourier_coefficients((0, 1, 1, -2, 0), {389}, 389)
    assert coefficients_through_bad_prime[389] == 1
    coefficients = coefficients_through_bad_prime[:65]
    assert 1 + Fraction(3, 10) + Fraction(3, 10) ** 2 / 2 > Fraction(4, 3)
    assert reduced_form_derivative_upper_bound(coefficients, Fraction(3, 4)) < -Fraction(199, 100)
    assert reduced_form_bounds(coefficients, Fraction(3, 8))[0] > Fraction(3, 100)
    assert reduced_form_bounds(coefficients, Fraction(2, 5))[1] < -Fraction(4, 100)
    print("389a1: f(q)/q is strictly decreasing to q=3/4; its zero lies in (3/8, 2/5).")


def check_990():
    coefficients = fourier_coefficients((1, -1, 0, -10734, 430740), {2, 3, 5, 11}, 96)
    assert [coefficients[p] for p in (2, 3, 5, 11)] == [-1, 0, 1, -1]
    exponent_upper_bound = Fraction(21, 100)
    assert Fraction(44, 217) < exponent_upper_bound
    assert 1 + exponent_upper_bound + exponent_upper_bound**2 / (2 * (1 - exponent_upper_bound)) < Fraction(5, 4)
    assert 1 + Fraction(3, 16) + Fraction(3, 16) ** 2 / 2 > Fraction(6, 5)
    assert reduced_form_bounds(coefficients, Fraction(4, 5))[1] < -Fraction(1, 10)
    assert central_series_lower_bound(coefficients, Fraction(4, 5), Fraction(5, 6)) > Fraction(4, 5)
    print("990b1: f(4/5)<0 even though L(E,1)>4/5.")


def check_11():
    coefficients = fourier_coefficients((0, -1, 1, -10, -20), {11}, 11)
    assert coefficients[2] == -2 and coefficients[11] == 1
    q_bound = Fraction(1, 6)
    assert Fraction(6) / Fraction(10, 3) == Fraction(9, 5)
    assert sum(Fraction(9, 5) ** k / factorial(k) for k in range(7)) > 6
    assert 2 - 4 * q_bound - 4 * q_bound**2 / (1 - q_bound) > 0
    assert 2 * q_bound + 4 * q_bound**3 / (1 - q_bound) == Fraction(16, 45)
    assert Fraction(4, 5) > Fraction(8, 9) ** 2
    print("11a1: exact rational bounds for L(E,1)<16/45 and Omega>8/9.")


def check_5077():
    conductor = 5077
    assert all(conductor % p for p in range(2, isqrt(conductor) + 1))
    squares = {y * y % conductor for y in range(1, conductor)}
    discriminants = [(1 + 4 * (x**3 - 7 * x + 6)) % conductor for x in range(conductor)]
    affine_points = sum((d == 0) + 2 * (d in squares) for d in discriminants)
    assert conductor - affine_points == -1

    coefficients = fourier_coefficients((0, 0, 1, -7, 6), {conductor}, 580)
    cutoff = 242
    form = coefficients[1:cutoff + 1]
    derivative = [k * c for k, c in enumerate(form[1:], start=1)]
    derivative_tail = reduced_form_derivative_tail(cutoff, Fraction(23, 25))
    form_tail = reduced_form_tail(cutoff, Fraction(23, 25))

    # Certify one simple zero before 2/5, then negativity up to the Fricke zero.
    for k in range(92):
        left, right = Fraction(k, 100), Fraction(k + 1, 100)
        if k < 40:
            assert polynomial_bounds(derivative, left, right)[1] + derivative_tail < 0
        elif k < 85:
            assert polynomial_bounds(form, left, right)[1] + form_tail < 0
        else:
            assert polynomial_bounds(derivative, left, right)[0] - derivative_tail > 0
    assert reduced_form_bounds(coefficients[:cutoff + 1], Fraction(3, 10))[0] > 0
    assert 71**2 < conductor < 72**2
    assert 1 + Fraction(157, 25 * 72) > Fraction(25, 23)
    assert 1 - Fraction(44, 7 * 71) > Fraction(17, 20)
    print("5077a1: f(q)/q changes sign once before the Fricke fixed point.")

    # The series for the -3 twist has coefficients a_n times the character mod 3.
    twist = [0] + [
        coefficient * (0, 1, -1)[n % 3]
        for n, coefficient in enumerate(coefficients[1:], start=1)
    ]
    assert 213**2 < 9 * conductor < 214**2
    left, right = Fraction(97, 100), Fraction(243, 250)
    assert 1 - Fraction(44, 7 * 213) > left
    assert 1 + Fraction(157, 25 * 214) > 1 / right
    twist_form = twist[1:]
    twist_tail = reduced_form_tail(len(twist_form), right)
    for k in range(97):
        lower, _ = polynomial_bounds(twist_form, Fraction(k, 100), Fraction(k + 1, 100))
        assert lower > twist_tail
    lower, _ = polynomial_bounds(twist_form, left, right)
    assert lower > twist_tail
    assert central_series_lower_bound(twist, left, right) > 6
    print("5077a1 twisted by -3: the reflected kernel is positive and L(T,1)>6.")


def check_37_twist():
    conductor = 9 * 37
    assert 18**2 < conductor < 19**2
    left, right = Fraction(69, 100), Fraction(73, 100)
    decay_lower, decay_upper = Fraction(157, 25 * 19), Fraction(44, 7 * 18)
    assert 1 + decay_lower + decay_lower**2 / 2 > 1 / right
    assert 1 + decay_upper + decay_upper**2 / (2 * (1 - decay_upper)) < 1 / left
    coefficients = fourier_coefficients((0, 0, 1, -1, 0), {37}, 100)
    twist = [coefficient * (0, 1, -1)[k % 3] for k, coefficient in enumerate(coefficients)]
    lower, _ = polynomial_bounds(twist[1:], left, right)
    assert lower - reduced_form_tail(len(twist) - 1, right) > 0
    assert central_series_lower_bound(twist, left, right) > 2
    print("37a1 twisted by -3: the Fricke sign is +1 and L(T,1)>2.")


if __name__ == "__main__":
    check_389()
    check_990()
    check_11()
    check_5077()
    check_37_twist()
