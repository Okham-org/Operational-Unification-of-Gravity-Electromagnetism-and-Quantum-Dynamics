"""One horizontal detector and a signed, drift-free rotation actuator.

Only the test environment knows the sign s, radius r and physical state z.
The probe is a positive quarter turn in the actuator's own frame. For
X=1-Re(z), the post-probe vector in that frame is (1-X1, 1-X0).
"""
from fractions import Fraction as Q
from itertools import product
from math import asin, atan2, cos, pi, sin, sqrt


def align(x0, x1):
    """Continuous command toward minimum X. No physical orientation label."""
    u = complex(1-x1, x0-1)
    return u / abs(u) if u else None


def predict(x0, x1):
    """Readings after k=0,1,2,3 positive quarter turns from the probe."""
    return x1, 2-x0, 2-x1, x0


def choose(x0, x1):
    scores = predict(x0, x1)
    return min(range(4), key=scores.__getitem__)


def quarter(z, sign, k=1):
    a, b = z
    for _ in range(k):
        a, b = -sign*b, sign*a
    return a, b


def exact():
    # Simultaneous reflection preserves entire adaptive scalar histories.
    count = 0
    for a, b, s in product(range(-9, 10), range(-9, 10), (-1, 1)):
        if not (a or b):
            continue
        z = Q(a, 9), Q(b, 9)
        twin = z[0], -z[1]
        for _ in range(4):
            x0 = 1-z[0]
            z = quarter(z, s)
            twin = quarter(twin, -s)
            assert twin == (z[0], -z[1])
            x1 = 1-z[0]
            truth = tuple(1-quarter(z, s, k)[0] for k in range(4))
            assert predict(x0, x1) == truth
            k = choose(x0, x1)
            assert truth[k] == min(truth) <= x0
            z, twin = quarter(z, s, k), quarter(twin, -s, k)
            assert twin == (z[0], -z[1])
            count += 1
    print(count, "exact adaptive rounds on reflected pairs")


def noisy():
    count = 0
    for r, s, j in product((0.5, 1., 1.5), (-1, 1), range(128)):
        theta = j*pi/64
        initial = r*complex(cos(theta), sin(theta))
        z = initial*(s*1j)
        x0, x1 = 1-initial.real, 1-z.real
        truth = tuple(1-(z*(s*1j)**k).real for k in range(4))
        for ratio, a, b in product((0., 0.01, 0.25, 0.7), (-1, 0, 1), (-1, 0, 1)):
            eps = ratio*r
            p = x0+a*eps, x1+b*eps
            k = choose(*p)
            assert truth[k]-min(truth) <= 2*eps + 1e-13
            u = align(*p)
            after = z*(u if s == 1 else u.conjugate())
            # The direction error is bounded by the tangent to the error
            # disk of radius sqrt(2)*eps around the correct vector.
            err = abs(atan2(after.imag, after.real))
            assert err <= asin(sqrt(2)*eps/r) + 1e-13
            if eps == 0:
                assert abs(after-r) < 1e-13
            count += 1
    print(count, "synthetic cases within angular and discrete error bounds")


def boundaries():
    # z0 = (4/5, 3/5), s = +1. The tie rule favors command 2 over 3.
    x0, x1, eps = Q(1, 5), Q(8, 5), Q(1, 10)
    truth = predict(x0, x1)
    k = choose(x0+eps, x1+eps)
    assert truth[k]-min(truth) == 2*eps
    # r=sqrt(2), eps=1. Opposite states can yield the same erased input.
    for z in (1+1j, -1-1j):
        assert abs(z.real) == abs(z.imag) == 1
        assert align(1-z.real+z.real, 1+z.imag-z.imag) is None
    print("Discrete regret reaches 2 epsilon. At r/sqrt(2) the direction can vanish.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    exact()
    noisy()
    boundaries()
