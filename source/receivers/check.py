"""Exact rational controls for Chapter.md; run with python3 -B check.py."""

from fractions import Fraction as Q


points = [(Q(2), Q(6)), (Q(6), Q(2)), (Q(3), Q(4))]


def level(p, u):
    return u * p[0] + (1 - u) * p[1]


def spread(u):
    values = [level(p, u) for p in points]
    return max(values) - min(values)


# The range of three affine functions is piecewise affine. Its minimum on
# [0,1] occurs at an endpoint or a pairwise intersection.
candidates = {Q(0), Q(1)}
for i in range(3):
    for j in range(i):
        slope_i = points[i][0] - points[i][1]
        slope_j = points[j][0] - points[j][1]
        if slope_i != slope_j:
            u = (points[j][1] - points[i][1]) / (slope_i - slope_j)
            if 0 <= u <= 1:
                candidates.add(u)
assert min(spread(u) for u in candidates) == Q(1, 2)
assert spread(Q(1, 2)) == Q(1, 2)

true_points = [(Q(7, 4), Q(23, 4)),
               (Q(23, 4), Q(7, 4)),
               (Q(13, 4), Q(17, 4))]
assert all(max(abs(x - tx), abs(y - ty)) == Q(1, 4)
           for (x, y), (tx, ty) in zip(points, true_points))
assert {x + y for x, y in true_points} == {Q(15, 2)}

E, E2 = Q(4), Q(8)
z1, z2 = points[:2]
z_other = (Q(4), Q(12))
n = (z2[1] - z1[1], z1[0] - z2[0])
delta = sum(a * (b - c) for a, b, c in zip(n, z_other, z1))
k_a = delta / ((E2 - E) * n[0])
k_b = delta / ((E2 - E) * n[1])
assert (k_a, k_b) == (Q(2), Q(2))
assert [(x / (k_a * E), y / (k_b * E)) for x, y in points[:2]] == [
    (Q(1, 4), Q(3, 4)), (Q(3, 4), Q(1, 4))]
assert (z_other[0] / (k_a * E2), z_other[1] / (k_b * E2)) == (
    Q(1, 4), Q(3, 4))

print("PASS exact threshold, witness, and second-energy inversion")
