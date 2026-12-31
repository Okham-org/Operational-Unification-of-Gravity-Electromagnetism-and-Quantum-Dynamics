"""Cross the internal-clock reconstruction with a simulated geometric reading.
Runs the 0.14 simulator. No sampling of actual gravitational signals."""
from pathlib import Path
import math
from decimal import Decimal as D, localcontext
import io, contextlib, runpy
from itertools import product

here=Path(__file__).resolve().parent
prior=here.parent

def boulder():
    # BACON, Nature 591 (2021), p.566; PDF page 3, central rounded ratios.
    with localcontext() as ctx:
        ctx.prec=52
        ay=D("2.162887127516663703")
        ys=D("1.2075070393433378482")
        ar=D("2.611701431781463025")
        expected=ay*ys
        err=expected/ar-1
        print("BACON, Al+/Sr via Yb:",expected,"printed:",ar)
        print("signed fractional difference in this orientation:", f"{err:.7E}")
        assert D('-6.1E-19')<err<D('-6E-19') and abs(expected-ar)<D('21E-18')

def test():
    if not __debug__: raise RuntimeError("Enable assertions")
    boulder()
    with contextlib.redirect_stdout(io.StringIO()):
        advance=runpy.run_path(str(prior/'geometry/check.py'))['advance']
    # Unlabelled values passed to the estimator. Only the simulator knows
    # the conformal parameter, its warp, and the parameters used for generation.
    def invert(table,h):
        def d(col):
            a,b,_,c,d=(row[col] for row in table)
            return (a-8*b+8*c-d)/(12*h)
        w=d(0)
        x=[r[1] for r in table]
        X=-(-x[0]+16*x[1]-30*x[2]+16*x[3]-x[4])/(12*h*h*w*w)
        U,Z,H=-d(2)/(2*w),d(3)/(2*w),d(4)/w
        Q=3/math.sqrt(X)
        k=H*H/(2*(1+X))
        return Q,Q*U,Q*Z,Q*H,k,24*k*Q*U*Z,d(5)/w
    def trial(args,warp,h):
        Q,L,m,g=args
        k=L*L/(2*(9+Q*Q))
        t0=(1.,0.,0.,Q,1.,L,0.,1.,0.,1.,0.,0.,0.)
        def evolved(state,t,N):
            return advance(state,t,m,g,k,"conformal",N)
        def record(s):
            state=evolved(t0,warp(s),24)
            # Approximate r³ R = 6 r'' by differencing scale velocity in
            # conformal units. Do not substitute z or the trace prediction.
            delta=2.**-10
            a,b,c,d=[evolved(state,i*delta,8)[5] for i in (-2,-1,1,2)]
            geo=6*(a-8*b+8*c-d)/(12*delta)
            return math.atan2(state[1],state[0]),state[0],state[6],state[8],state[4],geo
        table=[record(h*i) for i in range(-2,3)]
        *pred,y,z=invert(table,h)
        return max(abs(u-v) for u,v in zip(pred,[Q,m,g,L,k],strict=True)),abs(y-z)
    cases=list(product((.75,1.,1.7),(-1.,1.),(.5,1.3),(0.,1.,-.7)))
    warps=[lambda s:s, lambda s:1.75*s+.6*s*s-.15*s**3, lambda s:math.expm1(.8*s)]
    for h in (2**-7, 2**-8, 2**-9):
        err=[trial(args,warp,h) for args in cases for warp in warps]
        param,geo=map(max,zip(*err))
        print(f"n={len(err)} h={h:g}, max absolute parameter error={param:.4g}, max curvature residual={geo:.4g}")
    assert param<2e-6 and geo<2e-6
    print("PASS. Internal checks of the same reduced dynamics, three parameterizations.")
if __name__=="__main__":
    test()
