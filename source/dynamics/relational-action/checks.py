"""Exact finite readout tests. Predictions use the stated model."""
from itertools import product
import json
from pathlib import Path
from runpy import run_path

reference = Path(__file__).resolve().parents[1] / "universal-closure" / "checks.py"
api = run_path(str(reference), run_name="finite_reference")
Table, values, compare = (api[key] for key in ("Table", "values", "compare"))


def run():
    report = {}
    # S(e,f) = r*e + s*f + e^2 + f^2, tested at (0,0).
    # All actions have the same value there. Only probes see their gradients.
    grid = list(product(range(-1, 2), repeat=2))
    r, s = zip(*grid)
    pinned = [int(x == y == 0) for x, y in grid]
    tied = values([x + y for x, y in grid])
    base = Table(readings=[0]*len(grid), transitions={},
                targets={"stationary": pinned}, candidates={"first": values(r), "second": values(s)})
    report["value"] = compare("value", base, [1, 2], ["first", "second"])
    report["tied"] = compare("tied", base._replace(readings=tied, candidates={"first": values(r)}),
                              [5, 6], ["first"])
    report["independent"] = compare("independent", base._replace(readings=values(grid)), [9, 9])

    # Exact instantaneous data at a=1, A=0, A'=0, psi=1. H=u, J=1,
    # k^2=5, h=1, Lambda=0, kappa=24. Choose accelerations and imaginary
    # velocity to solve all evolution equations. Lapse is an independent test.
    jets = list(product((0, 2, 4, 6), (0, 1, 2)))
    evolution = []
    lapse = []
    for v, u in jets:
        acc_a, acc_A, imag_vel = 4*u, -1, -u
        evolution.append((6*acc_a-24*u, acc_A+1, -imag_vel-u))
        lapse.append(3*v*v-24*u)
    assert set(evolution) == {(0, 0, 0)}
    assert [jets[i] for i, g in enumerate(lapse) if g == 0] == [(0, 0), (4, 2)]
    rates, bare = zip(*jets)
    data = Table(readings=values(evolution), transitions={},
                targets={"all_equations": [int(g == 0) for g in lapse]},
                candidates={"scale_rate": values(rates), "bare_energy": values(bare)})
    report["evolution"] = compare("evolution", data, [1, 2], ["scale_rate", "bare_energy"])
    report["lapse"] = compare("lapse", data._replace(readings=values(lapse)),
                               [len(set(lapse))]*2)

    # Same scalar A and free energy u=0 for all normalized two-state
    # preparations. J = diag(1,-1), so the real source equals the population
    # difference. The required readout is the field acceleration for a=1.
    levels = [(1, 0), (0, 1), (1/2, 1/2)]
    current = [p-q for p, q in levels]
    case = Table(readings=[0]*3, transitions={},
                targets={"field_acceleration": values([-j for j in current])},
                candidates={"source": values(current), "total": values([p+q for p, q in levels])})
    report["free_energy"] = compare("free_energy", case, [1, 3], ["source"])
    report["source"] = compare("source", case._replace(readings=values(current)), [3, 3])
    return {"grids": {"gradient": grid, "jets": jets, "constraint": lapse, "levels": levels},
            "cases": report}


if __name__ == "__main__":
    result = run()
    archived = json.loads(Path(__file__).with_name("cases.json").read_text(encoding="utf-8"))
    assert json.loads(json.dumps(result)) == archived
    print(json.dumps(result, indent=2, ensure_ascii=False))
