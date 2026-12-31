"""Cross-check the Lean inputs with exact integers and rational arithmetic."""
from fractions import Fraction as Q
from pathlib import Path
from math import gcd
from ast import literal_eval
import re
import runpy
import sys

if not __debug__:
    raise RuntimeError("Enable assertions for the arithmetic controls")

root = Path(__file__).resolve().parent
prior = root / "prior"
sys.path.insert(0, str(root / "winding"))
from paper_v_base_change_certificate import winding_polynomial, pi_enclosure, bareiss


def number(path, name):
    return int(re.search("^def " + name + " : [^ ]+ := ([0-9]+)", path.read_text(), re.M)[1])


def main():
    sys.path.insert(0, str(prior))
    report = runpy.run_path(str(prior / "compare.py"), run_name="__main__")
    a, b, c, e = (number(prior / "Separation.lean", s) for s in ("Alo", "Ahi", "B0lo", "B0hi"))
    m = number(prior / "Mellin389.lean", "M")
    old = number(prior / "Mellin389.lean", "cap")
    limit = number(root / "Sharp389.lean", "bound")
    lo, hi = Q(a, e), Q(b, c)
    assert 0 < lo < 1 < hi and lo+hi < 2
    radius = 1-lo
    assert limit == (e-1)//((e-a)*m**2)
    assert limit*m*m*radius < 1 <= (limit+1)*m*m*radius
    alt = 1-Q(1,(limit+1)*m*m)
    assert lo <= alt < 1 and c <= a/alt <= e
    assert (alt*m*m).denominator == limit+1
    assert gcd(72,41*m*m)==1 and m*m % 97 == 1
    print("Sharp separation for the four reported endpoints")
    print("M =",m,"M^2 mod 97 =", m*m % 97)
    print("old cutoff",old,"new cutoff",limit)
    print("radius %.12e, improvement factor in cutoff %.8e" % (radius, Q(limit,old)))
    print("D* is in the box, D* != 1. Denominator of M^2 D* =", (alt*m*m).denominator)
    # The direct ratio is formed before display rounding. Check its
    # endpoints and the unrounded rectangles against the Lean inputs.
    full = root / "Full389.lean"
    scale = number(full, "scale")
    assert scale == report["S"] == 10**450
    fine = report["second"]
    for key in ("A", "B0", "D"):
        first, second = report["first"][key], fine[key]
        assert first.lo <= second.lo <= second.hi <= first.hi
        for side in ("lo", "hi"):
            n = getattr(second, side)
            assert f"def {key}{side} : ℝ := {n} / scale" in full.read_text()
    cap = number(full, "bound")
    rho = 1-Q(fine["A"].lo, fine["B0"].hi)
    assert 0 < Q(fine["A"].hi, fine["B0"].lo)-1 < rho
    assert cap == (rho.denominator-1)//(rho.numerator*m*m)
    new = 1-Q(1,(cap+1)*m*m)
    assert alt < Q(fine["D"].lo,scale) <= new < 1 <= Q(fine["D"].hi,scale)
    assert (new*m*m).denominator == cap+1
    for target in (new, Q(1)):
        assert fine["B0"].lo <= fine["A"].lo/target <= fine["B0"].hi
    print("Working precision, before display rounding: six Lean inputs match both calculations on mesh 1/100.")
    print("Radius %.12e, sharp cutoff" % rho, cap)
    print("Direct ratio excludes D* from the rounded box. The finer witness and 1 satisfy both meshes.")
    data = winding_polynomial(pi_enclosure())
    printed = literal_eval(re.search(r"^def winding .* := !(\[.*\])$",
                                     (root/"Cross389.lean").read_text(), re.M)[1])
    assert len(data)==97 and sum(data)==0 and data==printed
    matrix = [[data[(i-j)%97]-data[(96-j)%97] for j in range(96)] for i in range(96)]
    assert bareiss(matrix)==97**3*m*m
    print("Winding coefficients matched, sum zero, norm = 97^3 M^2")
    for D in (Q(1),alt,new):
        v = [k+D*m*m/97 for k in data]
        assert sum(v)==m*m*D and all(x-v[0]==k-data[0] for x,k in zip(v,data))
        assert all((97*x).denominator == (D*m*m).denominator for x in v)
        assert all(x.denominator>1 for x in v)
        assert Q(81)*D/(9*D)==(9*D)/D
        assert (81*D==(9*D)**2)==(D==1)
        assert 13*(3*m*m*D)+(-38*m*m*D)==m*m*D
    # Character indices of the separate 971 x 1553 calculation.
    reps = [(j,1) for j in range(97)] + [(1,0)]
    points = [(a*t%97,b*t%97) for a,b in reps for t in range(1,97)]
    assert len(set(points))==len(points)==9408 and (0,0) not in points
    print("Three scalars pass all relative checks. Only 1 passes the extra integrality condition.")
    print("98 lines cover exactly 9408 nonzero indices, each once. PASS")


if __name__ == "__main__":
    main()
