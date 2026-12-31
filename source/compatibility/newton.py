"""Synthetic SI clock inversions in the assumed Schwarzschild exterior.
Python 3 standard library only. High precision isolates mathematical conditioning.
The synthetic source and the illustrative value of G are not observations."""
from decimal import Decimal as D, localcontext

def run():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    with localcontext() as ctx:
        ctx.prec = 100
        c = D("299792458")
        truth = D("6.7e-11")
        M = D(1000)
        a,b = D(".30"),D(".60")
        E = D("1e9")
        def ratio(mass, strength=truth, inner=a, outer=b):
            m = strength * mass / c**2
            assert 0 < 2*m < inner < outer
            return (1-2*m/outer).sqrt() / (1-2*m/inner).sqrt()

        def length(q, inner=a, outer=b):
            d=q*q-1
            return inner*outer*d / (2*(outer-inner+outer*d))

        def agrees(x,y):
            return abs(x/y-1) < D('1e-52')

        q0=ratio(M)
        m0=length(q0)
        inferred=c**2*m0/M
        assert agrees(inferred,truth)
        assert q0==ratio(M/2,2*truth)==ratio(2*M,truth,2*a,2*b)
        assert float(q0)==1.0
        # A third site tests the assumed spatial profile with no new fit.
        outside=D("1.2")
        q2=ratio(M,outer=outside)
        assert agrees(length(q2,outer=outside),m0)
        assert abs(length(q2+D("1e-24"),outer=outside)/m0-1)>D("0.1")
        # A net transfer changes total mass including all binding and losses.
        q1=ratio(M+E/c**2)
        recovered=c**4*(length(q1)-m0)/E
        assert agrees(recovered,truth)
        assert length(q0)-m0==0
        # A separate static shell trial, proper mass P and areal radius R.
        P,R = D(1000),D(".25")
        total = P - truth*P*P/(2*R*c**2)
        shell_length = length(ratio(total))
        fitted = 2*c**2*shell_length/(P*(1+(1-2*shell_length/R).sqrt()))
        naive = c**2*shell_length/P
        assert agrees(fitted,truth) and naive < truth
        # A scale for comparison, not a noise model or a sensitivity record.
        bothwell = D("7.6e-21")
        print("Synthetic Schwarzschild source. SI units.")
        print(f"Input G={truth:.8E}, M={M}, radii={a},{b}, net input={E} J")
        print(f"Outer/inner rate minus one = {q0-1:.9E}")
        print(f"Mass-calibrated G = {inferred:.8E}")
        print(f"Rate change after net energy transfer = {q1-q0:.9E}")
        print(f"Transfer-calibrated G = {recovered:.8E}")
        print(f"Thin shell, proper mass calibration: G={fitted:.8E}, ignoring binding gives relative bias {naive/truth-1:.9E}")
        print(f"Bothwell 2022 uncertainty divided by first shift = {bothwell/(q0-1):.5E}")
        print("PASS. Synthetic consistency, degeneracy and perturbed third-site control.")

if __name__=="__main__":
    run()
