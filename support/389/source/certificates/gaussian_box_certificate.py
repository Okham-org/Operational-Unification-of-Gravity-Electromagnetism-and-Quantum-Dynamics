"""Outward-rounded Mellin bounds for the rank-three Gaussian quartet."""

from dataclasses import dataclass
from fractions import Fraction
from math import factorial, isqrt

from certificate import fourier_coefficients

SCALE = 10**30


@dataclass(frozen=True)
class Interval:
    low: int
    high: int

    @classmethod
    def point(cls, value):
        scaled = Fraction(value) * SCALE
        numerator, denominator = scaled.numerator, scaled.denominator
        return cls(numerator // denominator, -(-numerator // denominator))

    def __add__(self, other):
        return Interval(self.low + other.low, self.high + other.high)

    def __sub__(self, other):
        return Interval(self.low - other.high, self.high - other.low)

    def __mul__(self, other):
        corners = (self.low * other.low, self.low * other.high,
                   self.high * other.low, self.high * other.high)
        return Interval(min(corners) // SCALE, -(-max(corners) // SCALE))

    def divide_integer(self, divisor):
        return Interval(self.low // divisor, -(-self.high // divisor))

    def reciprocal(self):
        assert self.low > 0
        return Interval(SCALE**2 // self.high, -(-SCALE**2 // self.low))


ZERO = Interval.point(0)
ONE = Interval.point(1)
PI = Interval(31415926 * (SCALE // 10**7), 31415927 * (SCALE // 10**7))


def power(interval, exponent):
    result = ONE
    while exponent:
        if exponent % 2:
            result = result * interval
        interval = interval * interval
        exponent //= 2
    return result


def exponential(interval):
    """Enclose exp on a nonnegative argument by halving and a Taylor tail."""
    assert interval.low >= 0
    halvings = 0
    while interval.high > SCALE:
        interval = interval.divide_integer(2)
        halvings += 1
    term = total = ONE
    for k in range(1, 25):
        term = (term * interval).divide_integer(k)
        total = total + term
    total = Interval(total.low, total.high + Interval.point(Fraction(2, factorial(25))).high)
    for _ in range(halvings):
        total = total * total
    return total


def modular_kernel(coefficients, exp_x, decay):
    q = exponential(decay * exp_x).reciprocal()
    polynomial = ZERO
    for coefficient in reversed(coefficients[1:]):
        polynomial = (polynomial + Interval.point(coefficient)) * q
    upper_q = Interval(q.high, q.high)
    cutoff = len(coefficients) - 1
    tail = (Interval.point(2 * (cutoff + 1)) * power(upper_q, cutoff + 1)
            * power((ONE - upper_q).reciprocal(), 2))
    return exp_x * Interval(polynomial.low - tail.high, polynomial.high + tail.high)


def decay_rate(conductor):
    root = isqrt(conductor * SCALE**2)
    return Interval.point(2) * PI * Interval(root, root + 1).reciprocal()


def moment_bounds(coefficients, conductor, order):
    radius = Fraction(3, 4)
    decay = decay_rate(conductor)
    lower_moment = upper_remainder = 0
    for k in range(1600):
        left, right = Fraction(k, 200), Fraction(k + 1, 200)
        x = Interval(Interval.point(left).low, Interval.point(right).high)
        kernel = modular_kernel(coefficients, exponential(x), decay)
        lower_moment += (power(x, order) * kernel).low
        v = radius * right
        exp_v = exponential(Interval.point(v))
        sinh_v = (exp_v - exp_v.reciprocal()).divide_integer(2)
        polynomial = sum(v**j / factorial(j) for j in range(1, order + 1, 2))
        remainder = (sinh_v - Interval.point(polynomial)).high
        absolute_kernel = max(abs(kernel.low), abs(kernel.high))
        upper_remainder += -(-(absolute_kernel * remainder) // SCALE)
    tail = Fraction(1, 10**20)
    return Fraction(lower_moment, 200 * SCALE) - tail, Fraction(upper_remainder, 200 * SCALE) + tail


def twist_lower_bound(coefficients, conductor):
    decay = decay_rate(conductor)
    total = 0
    for k in range(1600):
        left, right = Fraction(k, 200), Fraction(k + 1, 200)
        x = Interval(Interval.point(left).low, Interval.point(right).high)
        kernel = modular_kernel(coefficients, exponential(x), decay)
        v = right / 2
        exp_v = exponential(Interval.point(v))
        upper = (exp_v + exp_v.reciprocal()).divide_integer(2).high
        if right <= 6:
            cosine_lower = sum((-1)**j * v**(2*j) / factorial(2*j) for j in range(14))
            lower = Interval.point(cosine_lower).low
            lower = lower if lower >= 0 else (lower * upper) // SCALE
        else:
            lower = -upper
        total += (kernel * Interval(lower, upper)).low
    return Fraction(total, 200 * SCALE) - Fraction(1, 10**20)


def check_quartet_box():
    exp8 = exponential(Interval.point(8))
    assert exp8.low > 2900 * SCALE
    assert (decay_rate(9 * 5077) * exp8).low > 80 * SCALE
    assert exp8.low > 8**3 * SCALE
    assert Fraction(8 * SCALE, 78 * exponential(Interval.point(64)).low) < Fraction(1, 10**20)

    curve = fourier_coefficients((0, 0, 1, -7, 6), {5077}, 580)
    rank_one = fourier_coefficients((0, 0, 0, -25, 0), {2, 5}, 256)
    twist = [coefficient * (0, 1, -1)[k % 3] for k, coefficient in enumerate(curve)]
    radius = Fraction(3, 4)
    for coefficients, conductor, order in [(curve, 5077, 3), (rank_one, 800, 1)]:
        moment, remainder = moment_bounds(coefficients, conductor, order)
        assert moment > 0
        ratio = factorial(order) * remainder / (radius**order * moment)
        assert ratio < Fraction(3, 5)
        print(f"Conductor {conductor}: relative Mellin remainder bound {float(ratio):.6f} (rounded).")
    assert twist_lower_bound(twist, 9 * 5077) > 17
    print("5077a1 twisted by -3: Re(Lambda_T(1+h)) > 34 on the half-unit box.")

    # For 32a2, |f(q)/q-1| < 1/8 up to q=1/3.
    reference = fourier_coefficients((0, 0, 0, -1, 0), {2}, 5)
    assert reference[2:6] == [0, 0, 0, -2]
    c_lower = Fraction(11, 10)
    assert sum(c_lower**j / factorial(j) for j in range(6)) > 3
    q = Fraction(1, 3)
    assert 2*q**4 + 2*q**5*(6-5*q)/(1-q)**2 < Fraction(1, 8)
    assert Fraction(9, 7) / (2*c_lower) < 1
    print("32a2: relative Mellin remainder < 1 on the radius-3/4 disk.")


if __name__ == "__main__":
    check_quartet_box()
