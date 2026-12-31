"""Independent finite tests and selected numerical comparisons.

The supplied trajectory summary checks aggregate values only. It cannot
reproduce the underlying simulation. All other inputs are built below.
"""
from fractions import Fraction as F
from itertools import product, combinations
from pathlib import Path
import numpy as np
from quant import N, correlations

if not __debug__:
    raise RuntimeError("Run without -O to keep every test enabled")
checks = Path(__file__).resolve().parents[1] / "checks"


def enumerate_tables():
    """Appendix C.1. Test direct sufficiency against all five partitions."""
    states = range(3)
    pairs = list(combinations(states, 2))
    systems = list(product(states, repeat=3))
    colours = list(product(range(2), repeat=3))
    partitions = [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 2)]
    count, valid, failed = 0, 0, 0
    for left, right, colour in product(systems, systems, colours):
        # A partition is stable if equal labels agree now and after either input.
        stable = [p for p in partitions if all(
            p[i] != p[j] or (colour[i] == colour[j] and
                             p[left[i]] == p[left[j]] and p[right[i]] == p[right[j]])
            for i, j in pairs)]
        for old in partitions:
            count += 1
            # Exhaust the potential refinements and find the coarsest stable one.
            refinements = [p for p in stable if all(
                p[i] != p[j] or old[i] == old[j] for i, j in pairs)]
            smallest = min(len(set(p)) for p in refinements)
            assert sum(len(set(p)) == smallest for p in refinements) == 1
            # Independently inspect same-label pairs for a direct counterexample.
            witness = next(((i, j) for i, j in pairs if old[i] == old[j] and
                            (colour[i] != colour[j] or old[left[i]] != old[left[j]] or
                             old[right[i]] != old[right[j]])), None)
            assert (smallest == len(set(old))) == (witness is None)
            if witness is None:
                valid += 1
            else:
                i, j = witness
                assert old[i] == old[j]
                assert colour[i] != colour[j] or any(old[t[i]] != old[t[j]] for t in (left, right))
                failed += 1
    assert (count, valid, failed) == (29160, 9990, 19170)
    print(f"Three-state systems. {count} comparisons, {valid} sufficient, {failed} counterexamples.")


enumerate_tables()

# Squaring the energy. The same share can occur at several total energies.
splits = [(x, E) for E in range(1, 9) for x in range(E + 1)]
assert len(splits) == len(set(splits)) == 44
assert len({x for x, E in splits}) == 9
assert len({(x, E*x) for x, E in splits}) == 37

# Two copies per split. Exchanging the shares never reveals the copy.
states = [(E, x, copy) for E in range(1, 5) for x in range(E+1) for copy in (0, 1)]
assert len(states) == 28 and len({x for E, x, c in states}) == 5
linear = [(E, x, E-x, x) for E, x, c in states]
squared = [(E*E, E*x, E*(E-x), x) for E, x, c in states]
swap = [states.index((E, E-x, c)) for E, x, c in states]
assert len(set(linear)) == len(set(squared)) == 14
for i, j in combinations(range(len(states)), 2):
    assert (linear[i] == linear[j]) == (squared[i] == squared[j])
    if linear[i] == linear[j]:
        assert linear[swap[i]] == linear[swap[j]] and squared[swap[i]] == squared[swap[j]]
print("Recomputed split classes 9 -> 37. Exchange classes 5 -> 14 on both energy scales.")


def identifies(measured, required):
    """Check all pairs without assigning artificial category labels."""
    assert len(measured) == len(required)
    return all(measured[i] != measured[j] or required[i] == required[j]
               for i, j in combinations(range(len(measured)), 2))


grid = list(product(range(-2, 3), repeat=2))
kinetic = [u*u + v*v for u, v in grid]
heat4 = [3*u*u for u, v in grid]
radial = [2*abs(u) for u, v in grid]
assert [F(heat4[grid.index(p)], 4) for p in ((2, 0), (0, 2))] == [3, 0]
assert not identifies(kinetic, heat4)
assert not identifies(list(zip(kinetic, [v != 0 for v in radial])), heat4)
assert identifies(radial, heat4)
print("Dissipation. Absolute radial speed distinguishes the heat on all 25 rows.")

lines = (checks / "p14.txt").read_text().splitlines()
start = next(i for i, line in enumerate(lines) if line.startswith("case states")) + 1
end = next(i for i, line in enumerate(lines) if line.startswith("states "))
rows = {c[0]: c[1:] for c in (line.split() for line in lines[start:end])}
assert len(rows) == 19 and sum(int(v[0]) for v in rows.values()) == 313219
peak = max(float(v[1]) for v in rows.values())
assert np.isclose(peak, float(lines[end].split()[-1]), rtol=1e-10, atol=0)
assert float(rows["elastic"][3]) == 0
assert float(rows["drop10"][2]) > 1e-3 and float(rows["drop10"][1]) < 3e-17
print(f"P14 summary checked. 19 trajectories, 313219 records, peak residual {peak:.3e}.")

rates = sorted({F(n, d) for n in range(13) for d in range(1, 5)})
assert len(rates) == 33
count = 0
for A, B, x, y, r in product(range(1, 5), range(1, 5), range(-2, 3), range(-2, 3), rates):
    mu = F(A * B, A + B)
    a = r * mu
    m = (x - y) / (1 + r / 2)
    u, v = x - a * m / A, y + a * m / B
    assert A*u + B*v == A*x + B*y and x-y + u-v == 2*m
    loss = (A*(x*x-u*u) + B*(y*y-v*v)) / 2
    assert loss == a*m*m == mu*(x-y)**2 * 4*r/(2+r)**2
    assert (x-y)*(u-v) >= 0 or r > 2
    assert x == y or ((x-y)*(u-v) >= 0) == (r <= 2)
    count += 1
assert count == 13200
for r, s in product(rates, repeat=2):
    same = 4*r/(2+r)**2 == 4*s/(2+s)**2
    half = 2*r/(2+r/2)**2 == 2*s/(2+s/2)**2
    assert same == (r == s or r*s == 4)
    assert (same and half) == (r == s)
print(f"Midpoint identities checked on {count} rational steps and {len(rates)**2} ordered rate pairs.")
assert F(5, 3)**2 * F(1, 3) == F(25, 27)

# Section 18.6.1. Four disjoint quartets. A retrospective diagnostic only.
e, total = correlations(N)
z = e.ravel() * np.array([1., -1., 1., 1.])
var = (1 - z**2) / total.ravel()
predicted = (z.sum() - z) / 3
fit_var = (var.sum() - var) / 9
residual = (z - predicted) / np.sqrt(var + fit_var)
print("Omitted, observed, count error, predicted, prediction error, standardized residual")
for i in range(4):
    print(i + 1, f"{z[i]:.6f} {np.sqrt(var[i]):.6f} {predicted[i]:.6f} "
          f"{np.sqrt(fit_var[i]):.6f} {residual[i]:+.3f}")
np.testing.assert_allclose(residual, [-5.116, 0.696, 8.004, -2.747], rtol=0, atol=0.00051)

# Six exchange controls. All values are exact fractions.
losses = [4*r/(2+r)**2 for r in rates]
repeat = [loss*(1-2*loss) for loss in losses]
half = [2*r/(2+r/2)**2 for r in rates]
order = [r <= 2 for r in rates]
assert len(set(losses)) == 27 and len(set(half)) == 30
assert not identifies(losses, rates)
assert not identifies(list(zip(losses, repeat)), rates)
assert not identifies(half, rates)
assert identifies(list(zip(losses, order)), rates)
assert identifies(list(zip(losses, half)), rates)
assert len(set(zip(losses, order))) == len(set(zip(losses, half))) == 33
print("Rate classes. Full 27, half 30, full plus order or half 33.")

# Sections 20.1 to 20.3. Reconstruct the differing physical quantities.
responses = [np.array([[6, 3], [3, 6+s]]) for s in (0, 1)]
assert np.array_equal(responses[0][:, 0], responses[1][:, 0])
assert [tuple(M @ [1, -1]) for M in responses] == [(3, -3), (3, -4)]
boost = [F(5+3*p, 4) for p in (1, -1)]
assert boost == [2, F(1, 2)]
A = np.diag([1j, -1j])
B = np.array([[0, -1], [1, 0]])
triples = [(A, B, A @ B), (A, B, B @ A)]
for group in triples:
    assert all(np.trace(x) == 0 for x in group)
    for i, j in product(range(3), repeat=2):
        assert np.trace(group[i] @ group[j]) == (-2 if i == j else 0)
assert [np.trace(a @ b @ c) for a, b, c in triples] == [-2, 2]
print("Three two-row controls. Second response, signed momentum and triple trace separate each pair.")
