"""Exact synthetic countercheck with a tighter +z reading. Standard library only."""
from fractions import Fraction as F
from itertools import product


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def response(x, y, z):
    # All ten independent tensor components, in symmetric-matrix order.
    assert x*x+y*y+z*z == 1
    return (1, 2*x, 2*y, 2*z, x*x, y*y, z*z, 2*x*y, 2*x*z, 2*y*z)


def field_fit(s):
    # Reconstruct a representative with vanishing time-time component.
    diagonal = [(p+m)/2 for p, m in zip(s[:6:2], s[1:6:2])]
    mixed = [(p-m)/4 for p, m in zip(s[:6:2], s[1:6:2])]
    axes = [(0, 1), (0, 2), (1, 2)]
    spatial = [(25*q-30*mixed[i]-40*mixed[j]-9*diagonal[i]-16*diagonal[j])/24
               for q, (i, j) in zip(s[6:], axes, strict=True)]
    return (0, *mixed, *diagonal, *spatial)


def sky():
    a, b = F(3, 5), F(4, 5)
    n = (F(2, 3), F(2, 3), F(1, 3))
    directions = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0),
                  (0, 0, 1), (0, 0, -1), (a, b, 0), (a, 0, b), (0, a, b),
                  n, tuple(-t for t in n)]
    design = [response(*d) for d in directions]
    true = (7, 1, -2, 3, 4, 5, 6, 2, -1, 1)
    y = [dot(true, row) for row in design]
    delta = F(1, 100)
    y[9] += 3*delta
    y[10] -= 3*delta
    # Contrast coefficients were derived independently from the design.
    w7 = tuple(F(x, 18) for x in (-42, 45, -30, 47, 0, 26, -50, -25, -25, 126, -72))
    w3 = tuple(F(x, 54) for x in (-24, 30, 0, 34, 30, 22, -100, -50, -50, 162, -54))
    for w in (w7, w3):
        assert all(dot(w, col) == 0 for col in zip(*design))
    assert dot(w7, y) == 33*delta and dot(w3, y) == 12*delta
    # +z has budget t times the common radius. Two contrasts give lower
    # bounds. An explicit corrected tensor attains their maximum.
    for t in (F(0), F(1, 5), F(7, 33), F(1), F(2)):
        factors = [1]*11
        factors[4] = t
        limits = [dot(map(abs, w), factors) for w in (w7, w3)]
        assert limits == [F(244, 9), (263+15*t)/27]
        lower = max(dot(w, y)/u for w, u in zip((w7, w3), limits))
        z = min(t, F(7, 33))
        pattern = (1, -1, F(29, 36)+11*z/12, -1, -z, -1, 1, 1, 1, -1, 1)
        assert all(abs(q) <= f for q, f in zip(pattern, factors))
        adjusted = [obs + q*lower for obs, q in zip(y, pattern)]
        tensor = field_fit(adjusted[:9])
        assert all(dot(row, tensor) == value for row, value in zip(design, adjusted))
        print("+z relative budget", t, "  exact joint radius / delta", lower/delta)


def clocks():
    def q(x, y):
        return (x+y-2)/2 - (x-y)**2/16  # h = 1

    for d, e in product((F(k, 4) for k in range(-24, 25)), (F(1, 4), F(1, 2), F(1))):
        x, y = 10+d, F(10)
        values = [abs(q(x+u, y+v)-q(x, y)) for u, v in product((-e, e), repeat=2)]
        exact = e*max(1, (abs(d)+e)/4)
        assert max(values) == exact
        assert (exact <= e) == (abs(d)+e <= 4)
    print("Clock corner controls passed for 147 boxes")


def receiver():
    for u, v in product(range(26), repeat=2):
        e1, e2 = F(u, 100), F(v, 100)
        lo = max(F(0), F(4, 5)-e1, (F(9, 5)-e2)/2)
        hi = min(F(4, 5)+e1, (F(9, 5)+e2)/2)
        assert (lo <= hi) == (2*e1+e2 >= F(1, 5))
    print("Receiver controls passed for 676 budget pairs")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O.")
    sky()
    clocks()
    receiver()
