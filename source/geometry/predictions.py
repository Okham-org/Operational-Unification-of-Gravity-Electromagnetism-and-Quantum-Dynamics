"""Independent scans on the phase torus and an unscaled ratio in the evolving model."""
import cmath
import contextlib
import io
import math
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError("Run without -O")

def scan(T,flux,weight=0.5):
    # Synthetic probability comparisons, a=2, b=3, w=5.
    def port(phi,upper):
        low=3*flux-2*T
        high=3*flux-7*T+upper
        return (1 + weight*math.cos(phi+low)+(1-weight)*math.cos(phi+high))/2
    return tuple(complex(2*port(0,u)-1,2*port(-math.pi/2,u)-1) for u in (0,math.pi))

def controls(u,v):
    T=(u-v)/5
    return T,(u+2*T)/3

grid=[(m/5,n/7) for m in range(-3,4) for n in range(-3,4)]
worst=0.
for x,y in grid:
    f,h=scan(x,y)
    for s,t in grid:
        g,k=scan(s,t)
        A,B=scan(x+s,y+t)
        worst=max(worst,abs(A-(f*g+h*k)),abs(B-(f*k+h*g)))
assert worst<1e-12
print('Full complex scan composition, %d pairs, max error %.3e'%(len(grid)**2,worst))

def curvature(u,v,p,h):
    vals=[scan(*controls(t*u,t*v),p)[0].real for t in (h,0,-h)]
    return (2*vals[1]-vals[0]-vals[2])/h**2
for p,expected in [(0.5,1j),(0.2,2j)]:
    A,B,C=[curvature(u,v,p,0.001) for u,v in [(1,0),(0,1),(1,1)]]
    x=(C/A-1-B/A)/2
    mod=complex(x,math.sqrt(B/A-x*x))
    assert abs(mod-expected)<1e-7
    print('Population %.2f. Relative lengths recover %.9f%+.9fi'%(p,mod.real,mod.imag))
with contextlib.redirect_stdout(io.StringIO()):
    lib=runpy.run_path(str(Path(__file__).with_name('check.py')))
advance,mult=lib['advance'],lib['mult']

def raw(step):
    initial=(1.,0.,0.,1.,1.,2.,0.,1.,0.)
    identity=(1.,0.,0.,0.)
    first=advance(initial+identity,step,2,7,0.2,'beta',32)
    second=advance(first[:9]+identity,step,2,7,0.2,'beta',32)
    a,b=first[9:],second[9:]
    ab,ba=mult(a,b),mult(b,a)
    return abs(complex(ab[0]-ba[0],ba[2]-ab[2])/2)**2

print('Halving in beta at m=2, g=7, kappa=1/5, expanding. Unscaled joint probabilities.')
print('n    P(2^-n)        P(2^(-n-1))    ratio')
for n in (10,12,14,16,18):
    p,q=raw(2.**-n),raw(2.**(-n-1))
    ratio=q/p
    print('%2d   %.7e   %.7e   %.10f'%(n,p,q,ratio))
assert abs(ratio-1/64)<2e-6
print('PASS: two reconstructed moduli and five step comparisons.')

