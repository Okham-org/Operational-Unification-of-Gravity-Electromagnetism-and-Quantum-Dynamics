"""Exact values for the two branches of the same Friedmann constraint.

Kets have denominator 5. Bloch vectors and their time derivatives use 25.
A radical is recorded by the sign of its coefficient and the rational
square of the speed. No floating point numbers enter the partitions.
"""
import json
from itertools import product
from pathlib import Path
from runpy import run_path

reference = Path(__file__).resolve().parents[1] / "universal-closure" / "checks.py"
api = run_path(str(reference), run_name="finite_reference")
Table, values, compare = (api[key] for key in ("Table", "values", "compare"))


def run():
    # kappa = 25/139. At eta=0, scale=1, x=1, y=0, p=0, q=1.
    rows = []
    for (m, n), sign, branch in product([(3, 4), (4, 3)], [-1, 1], [-1, 1]):
        r, s, t, w = m, 0, 0, sign*n
        for _ in range(4):
            assert r*r + s*s + t*t + w*w == 25
            u, v, z = 2*(r*t+s*w), 2*(r*w-s*t), r*r+s*s-t*t-w*w
            assert u == 0 and v*v+z*z == 625
            du, dv, dz = -4*v, -14*z, 14*v
            assert u*du+v*dv+z*dz == 0
            energy = 125 + 2*z
            speed_sq = 4*energy
            assert 3*speed_sq == 12*energy
            assert speed_sq - 2*4*z == 4*125
            # 25*u'' = 70*z - 4*v*branch*sqrt(speed_sq/139).
            curvature = [70*z, -4*v*branch, speed_sq]
            if z == 7:
                assert speed_sq == 4*139
                curvature = [70*z - 8*v*branch, 0, 0]
            else:
                assert speed_sq == 444  # 444/139 is not a rational square
                assert 444 % 3 == 0 and 444 % 9 != 0 and 139 % 3 != 0
            rows.append(dict(ket=[r, s, t, w], bloch=[u, v, z],
                             branch=branch, speed_square=speed_sq,
                             acceleration=4*z, energy=energy,
                             first=[du, dv, dz], curvature=curvature))
            r, s, t, w = -s, r, -w, t
    current = values([r["bloch"][:2] for r in rows])
    imbalance = values([r["bloch"][2] for r in rows])
    initial = values([r["bloch"] for r in rows])
    expansion = values([r["branch"] for r in rows])
    full = values(list(zip(initial, expansion)))
    acceleration = values([r["acceleration"] for r in rows])
    curvature = values([r["curvature"] for r in rows])
    assert len(set(curvature)) == 4
    first = values([r["first"] for r in rows])
    base = Table(readings=current, transitions={},
                candidates={"imbalance": imbalance, "branch": expansion},
                targets={"scale_second": acceleration})
    cases = {}
    cases["gravity"] = compare("gravity", base, [2, 4], ["imbalance"])
    cases["state"] = compare("state", base._replace(readings=initial), [4, 4])
    cases["slope"] = compare("slope", base._replace(readings=initial,
        targets={"first": first}), [4, 4])
    test = base._replace(targets={"u_second": curvature})
    cases["branch"] = compare("branch", test._replace(readings=initial), [4, 8], ["branch"])
    cases["both"] = compare("both", test, [2, 8], ["imbalance", "branch"])
    cases["complete"] = compare("complete", test._replace(readings=full), [8, 8])
    return {"denominators": {"ket": 5, "bloch": 25, "energy": 25, "first": 25,
            "speed_square": 139, "acceleration": 139},
            "curvature": "u'' = (A+B*sqrt(C/139))/25", "rows": rows, "cases": cases}


if __name__ == "__main__":
    result = run()
    archived = json.loads(Path(__file__).with_name("cases.json").read_text(encoding="utf-8"))
    assert json.loads(json.dumps(result)) == archived
    print(json.dumps(result, indent=2, ensure_ascii=False))
