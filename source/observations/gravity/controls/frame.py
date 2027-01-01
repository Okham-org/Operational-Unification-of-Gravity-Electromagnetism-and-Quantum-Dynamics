"""Independent rational check of the frame dependence of a two-sample gap."""
from fractions import Fraction as F
from itertools import product


def rotation(xy):
    x, y = xy
    return -2*y, x/2


def power(xy):
    x, y = xy
    return x*x/2 + 2*y*y


def gap(a, b):
    mean = tuple((x+y)/2 for x, y in zip(a, b))
    return (power(a)+power(b))/2 - power(mean)


grid = list(product(map(F, (-2, -1, 0, 1, 2)), repeat=2))
for a, b in product(grid, repeat=2):
    assert power(a) == power(rotation(a))
    assert gap(a, b) == power(tuple(u-v for u, v in zip(a, b)))/4
    assert gap(a, b) == gap(rotation(a), rotation(b))
a = (F(2), F(0))
assert gap(a, a) == 0 and gap(a, rotation(a)) == 1
print("PASS", len(grid)**2, "ordered pairs; rotating only the second sample changes gap 0 to 1")

