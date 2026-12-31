"""Clock comparisons on exact, constructed tables."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from runpy import run_path
import json

HERE = Path(__file__).resolve().parent
REFERENCE = HERE.parent / "relational-covariance" / "checks.py"
check = run_path(str(REFERENCE), run_name="reference")["check"]


def networks():
    rates = [F(1, 2), F(1), F(2)]
    rows = []
    for u, v, w in product(rates, repeat=3):
        # The reference-to-site increments are 1, u, v, w.
        rows.append(dict(anchor=1, total=2, tick=True, ab=u, bc=v/u,
                         cd=w/v, ad=w, ac=v, bd=w/u))
    links = ["ab", "bc", "cd"]
    for row in rows:
        assert row["ad"] == row["ab"] * row["bc"] * row["cd"]
    return {
        "local": check("local", rows, ["anchor", "total", "tick"], ["ac"],
                       ["ab", "bc", "cd"], ["ab", "bc"]),
        "connected": check("connected", rows, links, ["ac", "bd", "ad"], []),
        "two_components": check("two_components", rows, ["ab", "cd"], ["ad"],
                                ["bc"], ["bc"]),
    }


def cycles():
    # The unmeasured third edge need not be the inverse of the route.
    rows = []
    for x, y, z in product((F(1, 2), F(1), F(2)), repeat=3):
        gain = 1/(x*y*z)
        rows.append(dict(ab=x, bc=y, ca=z, coherent=gain == 1, forward=gain <= 1,
                         reciprocal=1/gain <= 1, packet=gain))
    assert any(r["forward"] and not r["coherent"] for r in rows)
    assert all(r["coherent"] == (r["forward"] and r["reciprocal"]) for r in rows)
    return {
        "loss": check("loss", rows, ["forward"], ["coherent"], ["reciprocal"], ["reciprocal"]),
        "budget": check("budget", rows, ["forward", "reciprocal"], ["coherent"], []),
        "incomplete": check("incomplete", rows, ["ab", "bc"], ["coherent"], ["ca"], ["ca"]),
    }


def gradients():
    # x is a station label. L=log R, L'(0)=k, L''(0)=0. Distances
    # satisfy s'(0)=1, s''(0)=a. Tides below refer to a radial interpretation.
    rows = []
    for k, a in product(range(-2, 3), repeat=2):
        rows.append(dict(left=-k, right=k, unit=1, slope=k, scale_change=a,
                         tide=k*(k-a)))
    # Exact three-station data at -1, 0, 1 for the analytic family
    # L(x)=(x-x^3)*k+(x^2-x^4)*b/2, in signed half-echo seconds.
    sparse = []
    for k, b in product(range(-2, 3), repeat=2):
        values = [(x-x**3)*k + (x**2-x**4)*F(b, 2) for x in (-1, 0, 1)]
        assert values == [0, 0, 0]
        sparse.append(dict(samples=tuple(values), first=k, second=b, tide=b, support=k))
    return {
        "labels": check("labels", rows, ["left", "right", "unit"], ["tide"],
                        ["scale_change"], ["scale_change"]),
        "stationary": check("stationary", [r for r in rows if not r["slope"]],
                            ["left", "right", "unit"], ["tide"], []),
        "sparse": check("sparse", sparse, ["samples"], ["support", "tide"],
                        ["first", "second"], ["first", "second"]),
        "derivatives": check("derivatives", sparse, ["first", "second"],
                             ["support", "tide"], []),
    }


def echoes():
    # Squared times on a two-control plane. All the forms are positive
    # definite. The last family has identical round trips under time shear.
    rows = []
    for a, d, b in product((2, 3), (2, 3), (-1, 0, 1)):
        assert a*d > b*b
        rows.append(dict(x=a, y=d, joint=a+d+2*b, cross=b))
    timing = [dict(roundtrip=2, forward=1+t, reverse=1-t, mixed=-2*t)
              for t in (F(-1, 2), F(0), F(1, 2))]
    return {
        "axes": check("axes", rows, ["x", "y"], ["cross"], ["joint"], ["joint"]),
        "mixed": check("mixed", rows, ["x", "y", "joint"], ["cross"], []),
        "split": check("split", timing, ["roundtrip"], ["mixed"], ["forward"], ["forward"]),
    }



def sources():
    # m is the geometric source mass in an assumed Schwarzschild exterior.
    # Square both positive observables to keep every comparison rational.
    rows = []
    for m, r in product((1, 2, 3), (8, 16, 24)):
        n2 = 1 - F(2*m, r)
        a2 = F(m*m, r**4)/n2
        tide = F(-2*m, r**3)
        assert n2 > 0 and a2 > 0 and tide < 0
        rows.append(dict(source=m, radius=r, rate2=n2, support2=a2, tide=tide))
    return {
        "source_only": check("source_only", rows, ["source"], ["rate2"], ["radius"], ["radius"]),
        "rate_only": check("rate_only", rows, ["rate2"], ["support2", "tide"],
                           ["radius"], ["radius"]),
        "gradient_and_tide": check("gradient_and_tide", rows, ["support2", "tide"],
                                   ["source", "radius"], []),
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    print(json.dumps({**networks(), **cycles(), **gradients(), **echoes(), **sources()}, indent=2, default=str))
