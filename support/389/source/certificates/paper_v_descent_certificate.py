"""Finite algebra checks for the common cubic-field 2-descent."""

from itertools import product


THETA = (0, 1, 0)
EPSILON_1 = (-111, 34, 15)
EPSILON_2 = (709, -218, -96)
DYADIC_UNIT = (1, -4, 2)


def multiply(left, right):
    """Multiply in Z[theta] with theta^3 = -2 theta^2 + 8 theta - 2."""
    coefficients = [0] * 5
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            coefficients[i + j] += a * b
    for degree in (4, 3):
        leading = coefficients[degree]
        coefficients[degree - 1] -= 2 * leading
        coefficients[degree - 2] += 8 * leading
        coefficients[degree - 3] -= 2 * leading
    return tuple(coefficients[:3])


def cubic(x):
    return x**3 + 2*x*x - 8*x + 2


def check_descent():
    # Factorization and principal prime checks for Minkowski's bound.
    assert 4 * (4 * 389) < 81**2
    assert cubic(0) == 2 and cubic(1) == -3
    assert [x for x in range(3) if cubic(x) % 3 == 0] == [1]
    assert all(cubic(x) % p for p in (5, 7) for x in range(p))
    for lower, upper in ((-5, -4), (0, 1), (1, 2)):
        assert cubic(lower) * cubic(upper) < 0

    theta2 = multiply(THETA, THETA)
    theta4 = multiply(theta2, theta2)
    theta6 = multiply(theta2, theta4)
    assert multiply(EPSILON_1, theta4) == (0, -2, 0)
    assert multiply(EPSILON_2, theta4) == (4, -2, 0)
    assert tuple(4*a for a in DYADIC_UNIT) == multiply(EPSILON_2, theta6)

    squares_mod4 = {tuple(x % 4 for x in multiply(v, v)) for v in product(range(4), repeat=3)}
    for unit in (EPSILON_2, DYADIC_UNIT, (13, 2, 0)):
        assert tuple(x % 4 for x in unit) not in squares_mod4
    assert 13**3 - 4*13**2 - 32*13 - 16 == 33**2

    # For F0 even integral x is impossible over Q_2.
    assert all((x**3 - 2*x*x - 8*x - 2) % 8 == 6 for x in range(0, 8, 2))
    # For v_2(x) <= -2 the ratio of the cubic to x^3 is 1 mod 8.
    assert all((1 - 2*t - 8*t*t - 2*t**3) % 8 == 1 for t in (0, 4))


def check_basis_bounds():
    def duplication(x):
        return x**4 + 4*x*x - 2*x + 3, 4*x**3 + 4*x*x - 8*x + 1

    top, bottom = duplication(0)
    assert top == 3 * bottom
    top, bottom = duplication(1)
    assert top == 6 * bottom
    assert [x for x in range(389) if duplication(x)[1] % 389 == 0
            and (12*x*x + 8*x - 8) % 389 == 0] == [299]
    assert duplication(299)[1] % 389**2 == 369 * 389
    assert 18**3 * 17**2 < 2**24
    assert [x**3 + x*x - 2*x for x in (-1, 0, 1)] == [2, 0, 0]


if __name__ == "__main__":
    check_descent()
    check_basis_bounds()
    print("Cubic-field unit identities, dyadic exclusions and saturation bounds passed.")
