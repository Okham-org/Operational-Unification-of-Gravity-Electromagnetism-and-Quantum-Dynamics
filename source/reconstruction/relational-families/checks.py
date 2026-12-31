"""Finite probes for several physical response families.

The calculation uses exact tables and tests alternative measurements.
A finite verdict applies only to its rows, transitions, goal and candidate candidates.
"""
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
from runpy import run_path
import json

HERE = Path(__file__).resolve().parent
API = run_path(str(HERE.parents[1] / "dynamics" / "universal-closure" / "checks.py"), run_name="reference")
Table, values, compare = (API[key] for key in ("Table", "values", "compare"))


def check(name, rows, base, goal, probes, repair=None):
    def column(keys):
        return values([tuple(row[k] for k in keys) for row in rows])

    readings, target = column(base), column(goal)
    shape = [len(set(readings)), len(set(zip(readings, target)))]
    table = Table(readings=readings, targets={"target": target},
                   candidates={key: column([key]) for key in probes}, transitions={})
    comparison = compare(name, table, shape, repair)
    comparison.update(rows=rows, base=base, target=goal)
    return comparison


def cross(m0, c, r, sign):
    # The leading responses of the supplied equatorial preparation.
    # c is the unobserved positive gain, r = B/c. Area is one.
    m, g, ell, mag = m0*c, 7*c, 2*c, r*c
    kappa, h = F(ell**2, 20), F(mag-sign, 2)
    a, z, l = F(-2*m, c), F(2*g, c), F(ell, c)
    d, share = 24*kappa*m*g/c, F(mag**2, 2*c*c)
    forward, reverse = mag-2*h, -mag-2*h
    assert 3*a*z*l*l*c**3 == -10*d and forward == sign
    assert (forward-reverse)/2 == mag and -(forward+reverse)/4 == h
    return dict(m=m, g=g, ell=ell, gain=c, kappa=kappa, B=mag, h=h, A=a, Z=z, L=l,
                D=d, share=share, forward=forward, reverse=reverse, double_side=4*forward)


def run():
    report = {}
    grid = [cross(*args) for args in product((0, 2), (1, 2, 3), (1, 2), (-1, 1))]
    inputs = ["A", "Z", "L", "share", "forward"]
    goal = ["m", "g", "ell", "kappa", "gain", "B", "h"]
    probes = ["D", "double_side", "reverse"]
    report["one_projection"] = check("one_projection", grid, inputs, goal, probes, ["reverse"])
    report["two_projections"] = check("two_projections", grid, inputs+["reverse"], goal+["D"], [])
    active = [r for r in grid if r["m"] != 0]
    report["active"] = check("active", active, inputs, goal, probes[:2], ["D"])
    zero = [r for r in grid if r["m"] == 0]
    report["singular"] = check("singular", zero, inputs+["D"], goal, ["double_side"])

    # Same observed periods, field ratios and mechanical share as gain varies.
    # Here x = link * b and B = h = 1 for every row, so link/gain is fixed.
    unknown = []
    for c in (1, 2):
        row = cross(2, c, 1, -1)
        row.update(link=c, B=1, h=1, forward=-1, reverse=-3)
        assert row["share"] == F(row["B"] * row["link"], row["gain"])**2/2
        unknown.append(row)
    assert unknown[1]["D"] == 8*unknown[0]["D"]
    report["link"] = check("link", unknown, inputs+["reverse"], ["D"],
                           ["double_side", "link"], ["link"])

    states = list(product(range(1, 5), (0, 1)))
    arcs = [dict(B=b, x=F(t, 4), share=F((b*t)**2, 32), energy=F(3, 2)) for b, t in states]
    moves = {"request_quarter": [states.index((b, 1)) for b, _ in states]}
    readings = values([(row["x"], row["share"]) for row in arcs])
    table = Table(readings=readings, targets={"share": values([r["share"] for r in arcs])},
                   transitions=moves, candidates={k: values([r[k] for r in arcs]) for k in ("energy", "B")})
    report["future"] = compare("future", table, [5, 8], ["B"])
    report["future"].update(rows=arcs, base=["x", "share"], target=["share"])
    assert readings[0] == readings[2] and arcs[1]["share"] != arcs[3]["share"]

    rates = [dict(left=x, right=y, aligned=0, norm=1, energy=0, drift=y-x)
             for x, y in product((1, 2, 3), repeat=2)]
    report["aligned"] = check("aligned", rates, ["norm", "energy", "aligned"],
                              ["drift"], ["left", "right"], ["left", "right"])
    report["rate"] = check("rate", rates, ["drift"], ["left", "right"], ["left"], ["left"])
    phases = [dict(intensity=(F(9, 25), F(16, 25)), sign=s, output=F((9+16*s)**2, 625))
              for s in (1, -1)]
    report["phase"] = check("phase", phases, ["intensity"], ["output"], ["sign"], ["sign"])
    bias = [dict(support=(0, 1), probability=F(v, 4), start=i) for i, v in enumerate([3, 1])]
    report["bias"] = check("bias", bias, ["support"], ["probability"], ["start"], ["start"])

    triples = list(product(range(2), repeat=3))
    pairs = list(combinations(range(3), 2))
    even = [t for t in triples if sum(t) % 2 == 0]
    assert all({(t[i], t[j]) for t in even} == set(product(range(2), repeat=2)) for i, j in pairs)
    rows = [dict(a=a, b=b, c=c, ab=a == b, bc=b == c, ac=a != c,
                 pair_allowed=True, even=(a, b, c) in even) for a, b, c in triples]
    assert not any(r["ab"] and r["bc"] and r["ac"] for r in rows)
    report["cycle"] = check("cycle", rows, ["ab"], ["bc", "ac"], ["bc"], ["bc"])
    report["parity"] = check("parity", rows, ["pair_allowed"], ["even"],
                             ["a", "b", "c"], ["a", "b", "c"])
    return report


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    print(json.dumps(run(), indent=2, default=str))
