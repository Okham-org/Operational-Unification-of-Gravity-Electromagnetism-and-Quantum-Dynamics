"""Only here are the independently constructed intervals combined."""
from analytic import analytic
from arithmetic import arithmetic
from intervals import S

def show(label, x, precision=135):
    unit=S//10**precision
    print(label, x.lo//unit, -(-x.hi//unit))

def run(rate, cutoff, steps):
    print(f"Mesh 1/{rate}, {cutoff} Fourier terms, {steps} duplications. Endpoints in units of 10^-135.")
    a=analytic(rate,cutoff)
    b=arithmetic(steps)
    show("A",a)
    for k,v in b.items():
        show(k,v)
    d=a*b["B0"].inv()
    show("A/B0",d)
    delta=max(abs(d.lo-S),abs(d.hi-S))
    print("Upper bound for deviation in 1e-135 units:",-(-delta//(S//10**135)))
    print("Intervals overlap:",max(a.lo,b["B0"].lo)<=min(a.hi,b["B0"].hi))
    return {'A':a,**b,'D':d}

if __name__=="__main__":
    first=run(92,960,205)
    second=run(100,1024,220)
    for k,u in first.items():
        v=second[k]
        assert max(u.lo,v.lo)<=min(u.hi,v.hi)
    print("Both discretizations agree on all reported intervals.")

    assert second["D"].lo <= S <= second["D"].hi
    assert max(S-second["D"].lo,second["D"].hi-S)*10**132<3*S
    print("Strict test on unrounded endpoints: |A/B0 - 1| < 3 x 10^-132.")
    assert 4*second["A"].hi < 5*second["B0"].lo
    assert 2*second["A"].lo > second["B0"].hi
    print("Controls: doubling the real period or the heights breaks agreement.")
    # The intervals just computed must coincide with the hypotheses of Separation.lean.
    from pathlib import Path
    source=Path(__file__).with_name("Separation.lean").read_text()
    unit=S//10**135
    for key in ["A","B0"]:
        lo=second[key].lo//unit
        hi=-(-second[key].hi//unit)
        for side,endpoint in [("lo",lo),("hi",hi)]:
            assert f"def {key}{side} : ℝ := {endpoint} / 10^135" in source
    print("The four endpoints agree exactly with Separation.lean.")
