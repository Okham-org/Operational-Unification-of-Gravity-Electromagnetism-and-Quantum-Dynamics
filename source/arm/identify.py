"""Exact controls for learning a planar linear exchange from three states.

The estimator sees no transition coefficients. It assumes a fixed linear
map and exact pairs in one frame. Tests use independently generated orbits.
"""
from fractions import Fraction as Q
from itertools import product


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def scale(k, v):
    return k*v[0], k*v[1]


def sub(a, b):
    return add(a, scale(-1, b))


def det(a, b):
    return a[0]*b[1] - a[1]*b[0]


def identify(v0, v1, v2):
    area = det(v0, v1)
    if not area:
        raise ValueError("unidentified off the observed line")
    d = sub(v1, v0)
    rate = Q(det(v0, sub(v2, v1)), area)
    if sub(v2, v1) != scale(rate, d):
        raise ValueError("no nonzero conserved linear form")
    if abs(rate) >= 1:
        raise ValueError("no strict contraction of the increment")

    def step(v):
        # Resolve v in the basis (v0, v1), then shift that basis to (v1, v2).
        return add(scale(Q(det(v, v1), area), v1),
                   scale(Q(det(v0, v), area), v2))

    def project(v):
        return scale(1/(1-rate), sub(step(v), scale(rate, v)))

    def conserved(v):
        return Q(det(v, d), area)

    return rate, step, project, conserved


def orbit(move, v, count=3):
    for _ in range(count):
        yield v
        v = move(v)


def plant(h, r):
    # Fixed direction (1,h), transient direction (1,-h).
    def move(v):
        x, y = v
        return ((1+r)*x + (1-r)*y/h)/2, ((1-r)*h*x + (1+r)*y)/2
    return move


def illustration():
    trace = ((4, 0), (3, 2), (Q(5, 2), 3))
    rate, step, project, conserved = identify(*trace)
    assert rate == Q(1, 2)
    assert (conserved((1, 0)), conserved((0, 1))) == (Q(1, 4), Q(1, 8))
    assert tuple(map(conserved, trace)) == (1, 1, 1)
    assert step((0, 4)) == (Q(1, 2), 3)
    assert project((4, 0)) == (2, 4) and project((0, 4)) == (1, 2)
    print("From (4,0), (3,2), (5/2,3): conserved (2x+y)/8, rate 1/2, limit (2,4)")


def transfer():
    tests = 0
    rates = (Q(-1, 2), Q(0), Q(1, 2), Q(3, 4))
    starts = ((0, 1), (5, 2), (1, 0), (2, -3), (-7, 1))
    for h, r in product((Q(1, 2), Q(2), Q(3)), rates):
        move = plant(h, r)
        history = tuple(orbit(move, (4, 0)))
        assert sum(history[0]) != sum(history[1])
        rate, step, project, conserved = identify(*history)
        assert rate == r
        for v in starts:
            assert v not in history
            end = project(v)
            assert end == scale((h*v[0] + v[1])/(2*h), (1, h))
            assert move(end) == project(end) == end
            for n, actual in enumerate(orbit(move, v, 9)):
                assert step(actual) == move(actual)
                assert actual == add(end, scale(rate**n, sub(v, end)))
                assert conserved(actual) == conserved(v)
                tests += 1
    print(tests, "exact state checks across 12 maps and 5 held-out starts each")


def reject(history, message):
    try:
        identify(*history)
    except ValueError as exc:
        assert str(exc) == message
    else:
        raise AssertionError("incorrect acceptance")
    print("Rejected:", message)


def boundaries():
    reject(orbit(lambda v: (v[0]*Q(1, 2), v[1]*Q(1, 3)), (1, 1)),
           "no nonzero conserved linear form")
    reject(orbit(lambda v: (sum(v), v[1]), (0, 1)),
           "no strict contraction of the increment")

    # The same stationary history fits different conserved forms.
    a = plant(Q(2), Q(1, 2))
    def b(v):
        return Q(3, 4)*v[0] + Q(1, 8)*v[1], Q(1, 4)*v[0] + Q(7, 8)*v[1]
    fixed = (2, 4)
    assert a(fixed) == b(fixed) == fixed
    reject(orbit(a, fixed), "unidentified off the observed line")
    def mass(v):
        return 2*v[0] + v[1]
    for e in ((1, 0), (0, 1)):
        assert mass(a(e)) == mass(e) and sum(b(e)) == sum(e)
    assert sum(a((1, 0))) != 1 and mass(b((1, 0))) != 2

    # This nonlinear perturbation vanishes along the entire training orbit.
    def nonlinear(v):
        return add(a(v), (Q((mass(v)-8)**2, 64), 0))
    train = (4, 0)
    assert mass(train) == 8
    assert list(orbit(a, train, 20)) == list(orbit(nonlinear, train, 20))
    _, model, _, conserved = identify(*orbit(nonlinear, train))
    v = (0, 4)
    assert model(v) == (Q(1, 2), 3) and nonlinear(v) == (Q(3, 4), 3)
    assert conserved(nonlinear(v)) != conserved(v)
    print("Nonlinear twin at (0,4): prediction (1/2,3), actual (3/4,3)")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    illustration()
    transfer()
    boundaries()
