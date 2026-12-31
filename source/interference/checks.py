"""Finite two-path and two-level controls in Sections 17.5 to 17.8.

All complex values here have exactly representable dyadic coordinates.
Correlations and detector outputs use rational arithmetic.
"""
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O")

here = Path(__file__).resolve().parent
results = {}


def identify(name, readings, alternatives, expected, supplemental):
    """The target distinguishes every preparation in these eight comparisons."""
    n = len(readings)
    count = len(set(readings))
    assert [count, n] == expected
    assert all(len(col) == n for col in alternatives.values())
    additions = [key for key, col in alternatives.items()
                 if len(set(zip(readings, col))) == n]
    assert additions == supplemental
    if count < n and not additions:
        assert len(set(zip(readings, *alternatives.values()))) < n
    results[name] = dict(preparations=n, distinct_readings=count,
                         single_observations_resolving_ambiguity=additions)


def signal(g, u, e):
    """Joint reading and complementary half-turn pulse."""
    F, M = g*e*(1+u)/2, g*e*(1-u)/2
    assert F + M == g*e and F-M == u*(F+M)
    return F, M


def mixed():
    f10 = signal(1j, 1j, 1)[0]
    f01, f11, determinants = [], [], []
    for contrast, t in product((6, 7), (1, 1j)):
        e = (1, 1j, -1, -1j)[contrast % 4]
        f01.append(e)
        f11.append(t*signal(1j, 1j, e)[0])
        determinants.append(f11[-1] - f10*e)
    assert f11 == [(1-1j)/2, (1+1j)/2, (1+1j)/2, (-1+1j)/2]
    assert determinants == [0, 1j, 0, -1]
    identify("mixed_only", f11, {"F10": [f10]*4, "F01": f01}, [3, 4], ["F01"])
    identify("mixed_and_flux", list(zip(f11, f01)), {}, [4, 4], [])
    print("Mixed setting. Determinants 0, i, 0, -1.")


def clock():
    x = Q(-4, 5)
    assert (1+x)/2 == Q(1, 10) and (1+x**3)/2 == Q(61, 250)
    roots = (1, 1j, -1, -1j)
    known = [signal(u, u, e) for u, e in product(roots, repeat=2)]
    F, M = zip(*known)
    extras = {"iF": [1j*f for f in F], "modulus_squared": [f.real**2+f.imag**2 for f in F]}
    identify("flux_scan", F, extras, [9, 16], [])
    identify("clock_intervention", F, dict(extras, M=M), [9, 16], ["M"])
    identify("after_pulse", known, {}, [16, 16], [])
    grid = list(product(roots, repeat=3))
    pairs = [signal(*row) for row in grid]
    g = [row[0] for row in grid]
    identify("uncalibrated", pairs, {"Re(u)": [u.real for _, u, _ in grid], "g": g},
             [16, 64], ["g"])
    identify("calibrated", list(zip(pairs, g)), {}, [64, 64], [])
    print("Detector 1/10 and 61/250. Fourth roots give 9, 16 and 64 distinct readings.")


def twice_projector(axis, sign, i, j):
    if axis == "Z":
        return int(i == j) * (1 + sign * (-1)**i)
    assert axis == "X"
    return 1 if i == j else sign


def distribution(axes, coherent):
    # At z=1 and u=-1 the amplitude of |a,b> is (-1)^(ab)/2.
    # Dephasing removes off-diagonal terms between different clock levels.
    probabilities = []
    for s, t in product((1, -1), repeat=2):
        numerator = sum(
            (-1)**(a*b+c*d) * twice_projector(axes[0], s, a, c)
            * twice_projector(axes[1], t, b, d)
            for a, b, c, d in product((0, 1), repeat=4) if coherent or b == d
        )
        probabilities.append(Q(numerator, 16))
    assert min(probabilities) >= 0 and sum(probabilities) == 1
    return tuple(probabilities)


def coherence():
    def corr(p):
        return p[0] - p[1] - p[2] + p[3]

    xz, zx = [[distribution(axis, pure) for pure in (True, False)] for axis in ("XZ", "ZX")]
    half, quarter = Q(1, 2), Q(1, 4)
    assert xz[0] == xz[1] == zx[0] == (half, 0, 0, half)
    assert zx[1] == (quarter,)*4
    assert [corr(x) + corr(z) for x, z in zip(xz, zx)] == [2, 1]
    identify("coherence", [0, 0], {"XZ": xz, "ZX": zx}, [1, 2], ["ZX"])
    print("Path and clock. The coherent and dephased states give W = 2 and W = 1.")


if __name__ == "__main__":
    mixed()
    clock()
    coherence()
    assert len(results) == 8
    assert results == json.loads((here / "cases.json").read_text(encoding="utf-8"))
    print("PASS 8 independent synthetic comparisons")
