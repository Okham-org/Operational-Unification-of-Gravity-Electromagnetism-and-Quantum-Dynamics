"""Exact finite controls for the specified source models.

Inputs are witnesses or consequences of the analytic models. Classification
only concerns these finite tables. No data are experimental observations.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from runpy import run_path
import json

HERE = Path(__file__).resolve().parent
check = run_path(str(HERE.parent / "relational-covariance" / "checks.py"),
                 run_name="reference")["check"]


def graph(x, y, w):
    # Unit boundary gain on both cells.
    a, d = 1+w+x, 1+w+y
    v, u = F(d+w, a*d-w*w), F(a+w, a*d-w*w)
    assert a*v-w*u == d*u-w*v == 1
    return dict(q1=x, q2=y, w=w, N1=v, N2=u, ratio=u/v)


def run():
    data = {}

    def add(name, rows, base, goals, extra=(), repair=None):
        data[name] = check(name, rows, base, goals, extra, repair)

    # Count u or u+u³, same initial derivative and same transfer.
    readings = tuple((F(1, k), 1-F(1, k)) for k in (3, 2, 1))
    rows = [dict(history=readings, initial=1, cubic=k, rate=1+k) for k in (0, 1)]
    add("history", rows, ["history", "initial"], ["rate"])
    rows = [graph(*args) for args in product(range(3), range(3), (0, 1, 3))]
    add("missing_link", rows, ["q1", "q2"], ["ratio"], ["w"], ["w"])
    add("graph", rows, ["q1", "q2", "w"], ["N1", "N2"])
    add("reverse", rows, ["N1", "N2", "w"], ["q1", "q2"])

    rows = [dict(rho=d, pressure_sum=p, active=F(d+p, 2)) for d in (1, 2) for p in (0, d)]
    add("pressure", rows, ["rho"], ["active"], ["pressure_sum"], ["pressure_sum"])
    rows = [dict(rho=2, active=2, flux=2*x-2, balanced=int(x == 1)) for x in range(3)]
    add("flux", rows, ["rho", "active"], ["balanced"], ["flux"], ["flux"])
    rows = [dict(rho_i=i**4, rho_j=j**4, rate=F(i, j))
            for i, j in product(range(1, 5), repeat=2)]
    add("paired", rows, ["rho_i", "rho_j"], ["rate"])
    loose = rows + [dict(row, rate=row["rate"]*2) for row in rows]
    add("unpaired", loose, ["rho_i", "rho_j"], ["rate"])
    # Both roots at the same reservoir density for unit gains.
    rows = [dict(reservoir=(1-n)*n**3, local=(1-n)/n, N=n)
            for n in (F(7, 15), F(14, 15))]
    assert rows[0]["reservoir"] == rows[1]["reservoir"]
    assert all(r["reservoir"] == r["local"]*r["N"]**4 for r in rows)
    add("reservoir", rows, ["reservoir"], ["N"], ["local"], ["local"])
    rows = [dict(inner=m, rho=0, p=0, a=10, b=20,
                 ratio_sq=F(1-F(2*m, 20), 1-F(2*m, 10))) for m in (1, 2, 3, 4)]
    add("vacuum", rows, ["a", "b", "rho", "p"], ["ratio_sq"], ["inner"], ["inner"])
    rows = [dict(r=r, s=s, density_ratio=F(s*s, r*r), ratio_sq=F(s, r))
            for r, s in product((1, 2, 4, 8), repeat=2)]
    assert all(r["ratio_sq"]**2 == r["density_ratio"] for r in rows)
    add("sphere", rows, ["density_ratio"], ["ratio_sq"])
    rows = [dict(energy=F(9, 4), x=(0, 0), v=(1, 0), B=2*k, radius=F(1, k))
            for k in (1, 2, 3, 4)]
    add("lagrange", rows, ["energy", "x", "v"], ["radius"], ["B"], ["B"])
    # Values at the separating pulse from QuantumGravity and QuantumWitness.
    rows = [dict(left=2, right=2, variance=v, coherence=c, visibility_sq=1-v, joint=-c)
            for v, c in ((0, 0), (1, 1), (1, 0))]
    add("mean", rows, ["left", "right"], ["visibility_sq"], ["variance"], ["variance"])
    add("local_clock", rows, ["left", "right", "visibility_sq"], ["coherence"],
        ["joint"], ["joint"])
    return data


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    print(json.dumps(run(), indent=2, default=str))
