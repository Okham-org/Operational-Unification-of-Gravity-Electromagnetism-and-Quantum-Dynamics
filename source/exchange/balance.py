"""Solve affine equations over the rationals using Gauss–Jordan elimination.

A row is (label, coefficients by variable, right side). Arithmetic is exact
for the supplied inputs. Sign constraints and observation models are separate.
"""
from fractions import Fraction as Q
from math import gcd, lcm


def require(condition, why):
    if not condition:
        raise ArithmeticError(why)


def integers(row):
    """Clear denominators and remove the common factor of a whole equation."""
    scale = lcm(*(x.denominator for x in row))
    values = [int(x * scale) for x in row]
    divisor = gcd(*values) or 1
    return [x // divisor for x in values]


def reduce_system(augmented, n):
    """Reduce [A | b], pivoting only in A. Return pivot rows and consistency."""
    a = [[Q(x) for x in row] for row in augmented]
    pivots = []
    for j in range(n):
        k = len(pivots)
        lead = next((i for i in range(k, len(a)) if a[i][j]), None)
        if lead is None:
            continue
        a[k], a[lead] = a[lead], a[k]
        factor = a[k][j]
        a[k] = [x / factor for x in a[k]]
        for i, row in enumerate(a):
            if i != k and row[j]:
                a[i] = [x - row[j] * y for x, y in zip(row, a[k], strict=True)]
        pivots.append(j)
    consistent = all(not row[-1] for row in a[len(pivots):])
    return dict(zip(pivots, a[:len(pivots)], strict=True)), consistent


def rank(rows):
    """Independent rank test with integer operations and reverse column order."""
    a = [list(row) for row in rows]
    if not a:
        return 0
    count = 0
    for j in reversed(range(len(a[0]))):
        pivot = next((row for row in a if row[j]), None)
        if pivot is None:
            continue
        a.remove(pivot)
        count += 1
        for i, row in enumerate(a):
            if row[j]:
                values = [pivot[j] * x - row[j] * y for x, y in zip(row, pivot, strict=True)]
                divisor = gcd(*values) or 1
                a[i] = [v // divisor for v in values]
    return count


class Solver:
    def __init__(self):
        self.calls = 0

    def solve(self, variables, rows, target):
        names = list(variables)
        n = len(names)
        require(len(set(names)) == n and target in names, 'unknown or duplicate variable')
        require(all(set(c) <= set(names) for _, c, _ in rows), 'unknown coefficient')
        data = [integers([Q(c.get(name, 0)) for name in names] + [Q(b)])
                for _, c, b in rows]
        result = dict(variables=names, equations=[name for name, _, _ in rows],
                      augmented=data, target=target)
        self.calls += 1
        reduced, consistent = reduce_system(data, n)
        coeff = [r[:-1] for r in data]
        r = rank(coeff)
        require(r == len(reduced) and rank(data) == r + int(not consistent), 'rank mismatch')
        if not consistent:
            return dict(result, status='inconsistent')

        # One solution with the free variables set to zero.
        point = [reduced[i][-1] if i in reduced else Q(0) for i in range(n)]
        def product(row, v):
            return sum(x*y for x, y in zip(row, v, strict=True))
        require(all(product(row[:-1], point) == row[-1] for row in data), 'invalid solution')
        result.update(dimension=n-r, point=list(map(str, point)))
        t = names.index(target)
        free = [j for j in range(n) if j not in reduced]
        if t in reduced:
            changing = next((j for j in free if reduced[t][j]), None)
        else:
            changing = t
        # The target is fixed exactly when its unit vector belongs to the row span.
        unit = [int(i == t) for i in range(n)]
        require((rank(coeff + [unit]) == r) == (changing is None), 'identifiability')
        if changing is None:
            return dict(result, status='fixed', value=str(point[t]))
        direction = [-reduced[i][changing] if i in reduced else Q(i == changing)
                     for i in range(n)]
        require(direction[t] and all(not product(row, direction) for row in coeff),
                'invalid free direction')
        return dict(result, status='free', direction=list(map(str, direction)))
