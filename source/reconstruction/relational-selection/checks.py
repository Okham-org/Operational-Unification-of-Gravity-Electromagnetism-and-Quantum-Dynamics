"""Independent tests of sufficiency on exact response tables.

The public helper tests all smaller
sets of additional columns. The tables are complete only on their declared rows.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from runpy import run_path
import json

HERE = Path(__file__).resolve().parent
API = run_path(str(HERE.parents[1] / "dynamics" / "universal-closure" / "checks.py"), run_name="reference")
Table, values, compare = (API[key] for key in ("Table", "values", "compare"))


def test(name, rows, goal, base, probes, repair):
    readings = values([tuple(row[k] for k in base) for row in rows])
    answers = [tuple(row[k] for k in goal) for row in rows]
    sizes = [len(set(readings)), len(set(zip(readings, answers)))]
    table = Table(readings=readings, targets={"target": values(answers)},
                   candidates={k: values([row[k] for row in rows]) for k in probes},
                   transitions={})
    result = compare(name, table, sizes, repair)
    result.update(base=base, target=goal, rows=rows)
    return result


def equator(m, g, ell, gain):
    m, g, ell, gain = map(F, (m, g, ell, gain))
    kappa = ell**2 / 20
    a, z, l = -2*m/gain, 2*g/gain, ell/gain
    d = 24*kappa*m*g/gain
    assert 3*a*z*l*l*gain**3 == -10*d
    return dict(m=m, g=g, ell=ell, gain=gain, kappa=kappa,
                A=a, Z=z, L=l, D=d, rho=60, pressure=20, ricci=0, current=-g)


def run():
    report = {}
    magnetic = [dict(B=b, total=F(3, 2), clock=1, share=F(1, 2),
                     signed_y=-b, speed_squared=1) for b in (-1, 1)]
    report["motion"] = test("motion", magnetic, ["signed_y"],
                            ["total", "clock", "share", "speed_squared"], ["B"], ["B"])
    magnitude = [dict(B=b, total=F(3, 2), clock=F(1,4), share=F(b*b,32)) for b in (1,2)]
    report["magnitude"] = test("magnitude", magnitude, ["share"], ["total", "clock"], ["B"], ["B"])
    cross = [dict(b=b, c=c, reciprocal=b == c, energy_at_origin=1)
             for b, c in product(range(-1, 2), repeat=2)]
    report["canonical"] = test("canonical", cross, ["reciprocal"], ["energy_at_origin"],
                               ["b", "c"], ["b", "c"])
    base = ["rho", "pressure", "ricci"]
    known = [equator(m,g,l,1) for m,g,l in product((0,2,3), (0,7,9), (-2,2,4))]
    goal = ["m","g","kappa","ell"]
    report["calibrated"] = test("calibrated", known, goal, base, ["A","Z","L"], ["A","Z","L"])
    report["calibrated_full"] = test("calibrated_full", known, goal, base+["A","Z","L"], [], None)
    matched = [equator(m,7,2,1) for m in (2,3)]
    report["matched"] = test("matched", matched, ["D"], base+["current","L","Z"], ["A"], ["A"])
    # The first five rows test one independent omission each versus row 0.
    probes = ["A","Z","L","D"]
    points = [(1,1,1,1),(F(1,4),2,2,2),(2,F(1,4),2,2),
              (4,4,F(1,2),4),(2,2,2,2)]
    points += list(product((-1,2), (-2,3), (-1,3), (1,2)))
    rows = [equator(*point) for point in points]
    for i, key in enumerate(probes, start=1):
        assert [p for p in probes if rows[0][p] != rows[i][p]] == [key]
    target = goal + ["gain"]
    report["unknown_gain"] = test("unknown_gain", rows, target, base, probes, probes)
    report["unknown_full"] = test("unknown_full", rows, target, base+probes, [], None)
    singular = [equator(0,c,c,c) for c in (1,2,3)]
    report["singular"] = test("singular", singular, target, base+probes, [], None)
    assert not report["singular"]["identifiable"]
    return report


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    print(json.dumps(run(), indent=2, default=str))

