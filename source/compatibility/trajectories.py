"""Forward checks using the v0.14 simulator. No fitting of the withheld readings."""
from pathlib import Path
import math
import io
import contextlib
import runpy
import sys

here = Path(__file__).resolve().parent
def sources():
    return here.parent

def orbital(s):
    return s[0]*s[3] - s[1]*s[2]

def omega(s):
    return orbital(s)/(s[0]**2+s[1]**2)

def test():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    with contextlib.redirect_stdout(io.StringIO()):
        advance = runpy.run_path(str(sources() / "geometry/check.py"))["advance"]
    # A=1. The two orientations of the electromagnetic angular velocity
    # are distinct from the signs of the initial scale velocity.
    m,g,K=0.5,1.0,0.05
    def step(state,h,N=1):
        return advance(state,h,m,g,K,"conformal",N)
    def rho_geom(state,h):
        # 6 r'' by a centred derivative of the independently evolved scale speed.
        return 6*(step(state,-2*h,8)[5]-8*step(state,-h,4)[5]+
                  8*step(state,h,4)[5]-step(state,2*h,8)[5])/(12*h)
    def growth(state,h):
        p,n=step(state,h,16),step(state,-h,16)
        E=lambda s:(s[2]**2+s[3]**2+9*(s[0]**2+s[1]**2))/2
        return (-12*(E(p)-E(n))/(2*h),6*(p[5]+n[5]-2*state[5])/h**2)
    print("Synthetic FLRW model. k^2=9, m=1/2, g=1, kappa=1/20.")
    print("Q  L0   end    phase    x zeros    min |orbital|    charge err    phase err    J0     R'(0)")
    samples=[]
    for Q,L in ((1,1),(-1,1),(1,-1),(-1,-1)):
        initial=(1.,0.,0.,float(Q),1.,float(L),0.,1.,0.,1.,0.,0.,0.)
        j,d=growth(initial,2**-10)
        assert abs(j-12*Q)<1e-4 and abs(d-.6)<1e-5
        end=4.0 if L>0 else .75
        for n in (2048,4096):
            state=initial
            h=end/n
            phase=acc=0.
            gap=defect=0.
            minL=abs(Q)
            poles=0
            held=[]
            for i in range(1,n+1):
                mid=step(state,h/2)
                later=step(mid,h/2)
                arg=math.atan2(state[0]*later[1]-state[1]*later[0],
                               state[0]*later[0]+state[1]*later[1])
                assert 0 < Q*arg < math.pi/4
                phase+=arg
                acc+=h*(omega(state)+4*omega(mid)+omega(later))/6
                poles+=int(state[0]*later[0] < 0)
                state=later
                minL=min(minL,abs(orbital(state)))
                defect=max(defect,abs(orbital(state)+state[8]/2-Q))
                gap=max(gap,abs(phase-acc))
                if i%(n//8)==0:
                    held.append((orbital(state)-Q,rho_geom(state,2**-10)-rho_geom(initial,2**-10)))
            assert minL>.499999 and gap<1e-6 and defect<1e-7 and poles>=1
            if n==2048:
                coarse=phase
            else:
                assert abs(coarse-phase)<2e-6
                samples.extend(held)
                print(f"{Q:+} {L:+}  {end:.2f} {phase:9.5f} {poles:6}        {minL:.7f}       {defect:.1e}      {gap:.1e}   {j:6.2f}  {d:.7f}")
    # Fix one contrast in the first trajectory. Never re-fit on a second sign/branch.
    x,y=samples[0]
    assert abs(x)>1e-3
    c=-y/(24*x)
    residual=max(abs(v+24*c*u) for u,v in samples[1:])
    print(f"One calibration c={c:.10f}. Withheld contrasts={len(samples)-1}, largest absolute residual={residual:.3g}.")
    assert abs(c-K*m)<1e-8 and residual<1e-7
    # Negative control. One incorrect geometric reading, same calibration.
    u,v=samples[-1]
    assert abs(v+.01+24*c*u)>.0099
    print("PASS. The same reduced equations generated all the synthetic data.")
if __name__=="__main__":
    test()
