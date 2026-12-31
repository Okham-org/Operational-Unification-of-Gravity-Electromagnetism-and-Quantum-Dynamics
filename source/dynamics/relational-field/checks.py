"""State-dependent source diagnostics. Exact states, units hbar=1.

Every ket component has denominator 5. Pairings and slopes have denominator
25. Intensity rates have denominator 625. All observables are computed
from the states below.
"""
import json
from pathlib import Path
from runpy import run_path

reference = Path(__file__).resolve().parents[1] / "universal-closure" / "checks.py"
api = run_path(str(reference), run_name="finite_reference")
Table, values, compare = (api[key] for key in ("Table", "values", "compare"))


def run():
    # Ten physical preparations. Four global phases per preparation.
    seeds = [(5, 0, 0, 0), (0, 0, 5, 0)]
    for m, n in [(3, 4), (4, 3)]:
        seeds.extend([(m, 0, n, 0), (m, 0, 0, n), (m, 0, -n, 0), (m, 0, 0, -n)])
    rows = []
    for r, s, t, w in seeds:
        for _ in range(4):
            assert r*r + s*s + t*t + w*w == 25
            x, y = 2*(r*t+s*w), 2*(r*w-s*t)
            z = r*r + s*s - t*t - w*w
            assert x*x+y*y+z*z == 625
            # Initial field a=1,b=0,p=0,q=1 in the transverse basis.
            dx, dy, dz = -4*y, 4*x-14*z, 14*y
            assert x*dx+y*dy+z*dz == 0
            # Independent real-and-imaginary Schrodinger check.
            dr, ds = 2*s+7*w, -2*r-7*t
            dt, dw = -2*w+7*s, 2*t-7*r
            assert dx == 2*(dr*t+r*dt+ds*w+s*dw)
            assert dy == 2*(dr*w+r*dw-ds*t-s*dt)
            assert dz == 2*(r*dr+s*ds-t*dt-w*dw)
            rows.append(dict(ket=[r, s, t, w], bloch=[x, y, z], slope=[dx, dy, dz],
                             energy=2*z+7*x, work=7*y, growth=98*(x*dx+y*dy)))
            r, s, t, w = -s, r, -w, t
    current = values([d["bloch"][:2] for d in rows])
    imbalance = values([d["bloch"][2] for d in rows])
    sign = [int(d["bloch"][2] > 0) for d in rows]
    response = values([d["slope"][:2] for d in rows])
    pair = values(list(zip(current, sign)))
    assert len(set(pair)) == 10
    assert {d["growth"] for d in rows if d["bloch"][:2] == [0, 24]} == {230496, -230496}
    cases = {}
    base = Table(readings=current, transitions={}, targets={"response": response},
                candidates={"population_sign": sign, "power": values([d["work"] for d in rows])})
    cases["instant"] = compare("instant", base, [5, 10], ["population_sign"])
    plus = base._replace(readings=pair)
    cases["with_sign"] = compare("with_sign", plus, [10, 10])
    energy = values([d["energy"] for d in rows])
    cases["with_energy"] = compare("with_energy",
        base._replace(readings=values(list(zip(current, energy)))), [10, 10])
    cases["populations"] = compare("populations",
        base._replace(readings=imbalance, candidates={"u": values([d["bloch"][0] for d in rows]),
             "v": values([d["bloch"][1] for d in rows])},
             targets={"current": current}), [4, 10], ["u", "v"])
    off = values([(-4*d["bloch"][1], 4*d["bloch"][0]) for d in rows])
    cases["zero_potential"] = compare("zero_potential",
        base._replace(targets={"response": off}), [5, 5])
    cases["power_only"] = compare("power_only",
        base._replace(targets={"power": values([d["work"] for d in rows])}), [5, 5])
    cases["growth"] = compare("growth",
        base._replace(targets={"intensity_rate": values([d["growth"] for d in rows])}),
        [5, 7], ["population_sign"])
    return {"denominators": {"ket": 5, "bloch": 25, "slope": 25, "energy": 25,
            "work": 25, "growth": 625}, "rows": rows, "cases": cases}


if __name__ == "__main__":
    result = run()
    archived = json.loads(Path(__file__).with_name("cases.json").read_text(encoding="utf-8"))
    assert json.loads(json.dumps(result)) == archived
    print(json.dumps(result, indent=2, ensure_ascii=False))
