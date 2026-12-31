"""Finite controls using exact rational inputs.
The Lean theorems use real inputs and independent proofs.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from runpy import run_path
import json

HERE = Path(__file__).resolve().parent
API = run_path(str(HERE.parents[1] / "dynamics" / "universal-closure" / "checks.py"), run_name="reference")
Table, values, compare = (API[key] for key in ("Table", "values", "compare"))


def check(name, rows, base, goal, candidates, repair=None):
    def column(keys):
        return values([tuple(row[key] for key in keys) for row in rows])

    readings, target = column(base), column(goal)
    shape = [len(set(readings)), len(set(zip(readings, target)))]
    table = Table(readings=readings, targets={"target": target},
                   candidates={key: column([key]) for key in candidates}, transitions={})
    comparison = compare(name, table, shape, repair)
    comparison.update(rows=rows, base=base, target=goal)
    return comparison


def clock(a, b):
    # Local positive lapse 1 + a z + b z²/2 near z=0. Frequency times duration one.
    row = dict(A=a, B=b, U0=1, U1=0, U2=-a*a, U3=-3*a*b, S1=a, S2=b)
    if a:
        assert F(a*row["U3"], 3*row["U2"]) == b
    return row


def survey(k, l, u, v):
    d1, d2 = k*u-l, k*v-l
    assert (d2-d1)/(v-u) == k and d1+l == k*u
    return dict(kappa=k, Lambda=l, D1=d1, D2=d2, calibrated=u, U2=v)


def run():
    report = {}
    rows = [clock(a, b) for a, b in product((-2, -1, 0, 1, 2), (-2, -1, 0, 1, 2))]
    rising = [r for r in rows if r["A"] > 0]
    nonzero = [r for r in rows if r["A"]]
    report["rising"] = check("rising", rising, ["U2"], ["B"], ["U1", "U3"], ["U3"])
    report["complete"] = check("complete", rising, ["U2", "U3"], ["A", "B"], [])
    report["reflected"] = check("reflected", nonzero, ["U2", "U3"], ["A", "B"],
                                ["U0", "S1"], ["S1"])
    report["horizontal"] = check("horizontal", rows, ["U2", "U3", "S1"], ["B"], ["S2"], ["S2"])
    report["pulse"] = check("pulse", rows, ["S1", "S2"], ["A", "B"], [])
    exteriors = []
    for r, n in product((2, 4, 8, 16), (F(1, 3), F(1, 2), F(2, 3))):
        m = r*(1-n*n)/2
        a, b = m/(r*r*n), -2*m/r**3
        assert 2*a*a/(4*a*a-b) == m/r and 2*m < r
        exteriors.append(dict(clock(a, b), radius=r, length=m))
    report["exterior"] = check("exterior", exteriors, ["U2", "U3"], ["radius", "length"], [])

    sites = [survey(k, l, F(1), F(2)) for k, l in product((1, 2, 3), (0, 1, 2))]
    report["single_site"] = check("single_site", sites, ["D1"], ["kappa", "Lambda"], ["D2"], ["D2"])
    report["two_sites"] = check("two_sites", sites, ["D1", "D2"], ["kappa", "Lambda"], [])
    shifted = [survey(F(1, s), 1, F(s), F(2*s)) for s in (1, 2, 3, 4)]
    report["unknown_scale"] = check("unknown_scale", shifted, ["D1", "D2"], ["kappa"],
                                    ["calibrated"], ["calibrated"])

    # Normalize Y=Z=1 and use a nonzero transfer. Any common weight is compatible.
    choices = [dict(a=a, b=b, imbalance=a-b) for a, b in product(range(1, 5), repeat=2)]
    valid = [r for r in choices if r["imbalance"] == 0]
    report["exchange"] = check("exchange", valid, ["imbalance"], ["a", "b"], [])
    return report


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    print(json.dumps(run(), indent=2, default=str))
