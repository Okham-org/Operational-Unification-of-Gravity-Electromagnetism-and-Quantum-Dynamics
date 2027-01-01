"""Exact square-boundary arithmetic. No angle evaluation or square roots."""
from fractions import Fraction as Q
from math import comb


def square(z):
    m = max(map(abs, z))
    if m == 0:
        raise ValueError("the zero vector has no direction")
    return Q(z[0], m), Q(z[1], m)


def combine(s, t):
    x, y = s
    u, v = t
    return square((x*u - y*v, x*v + y*u))


def multiple(s, n):
    z = (1, 0)
    for _ in range(abs(n)):
        z = combine(z, s)
    return z if n >= 0 else (z[0], -z[1])


def reference(x, y, n):
    # Independent binomial expansion of (x +/- i y)^|n| over the integers.
    if n < 0:
        n, y = -n, -y
    coeffs = [comb(n, j) * x**(n-j) * y**j * (-1)**(j//2) for j in range(n+1)]
    return square((sum(coeffs[::2]), sum(coeffs[1::2])))


def check():
    count = 0
    for x in range(-3, 4):
        for y in range(-3, 4):
            if (x, y) == (0, 0):
                continue
            s = square((x, y))
            for n in range(-12, 13):
                assert multiple(s, n) == reference(x, y, n)
                count += 1
            assert combine(multiple(s, 2), (0, 1)) == square((-2*x*y, x*x - y*y))
    s = (1, Q(1, 2))
    assert multiple(s, 2) == (Q(3, 4), 1)
    assert multiple(s, 3) == (Q(2, 11), 1)
    assert combine(multiple(s, 2), (0, 1)) == (-1, Q(3, 4))
    print(count, "exact harmonic checks on 48 input vectors and 48 feedback checks")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
