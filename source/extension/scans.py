"""Synthetic response tests. Inputs chosen for diagnostics, with no imported data."""
from itertools import product
from math import cos,sin,log2,sqrt,pi
from cmath import exp as phase
from fractions import Fraction as F

if not __debug__: raise RuntimeError("Enable assertions")
def curve(w): return (7+2*w+3*w*w)/(1+3*w*w)
def alpha(w): return 2*w/(1+w)
first, second = F(1,30), F(1,13)
assert curve(first)==curve(second)==F(303,43)
assert alpha(first)==F(2,31) and alpha(second)==F(1,7)
# Different slopes including two independent response directions.
channels=((0.2,1.3,1.),(0.5,-0.6,1.),(0.3,0.8,1.))
def measure(t,f,d,gain,shear,fluxscale=1.):
    return gain*sum(p*(1-cos(b*(fluxscale*f+shear*t)-a*d*t)) for p,a,b in channels)+0.01*t-0.007*f
def normalized(d,gain,shear,h,fluxscale=1.):
    def q(t,f):
        return sum(measure(sign*t*h,sign*f*h,d,gain,shear,fluxscale)
                   for sign in (-1,1))/h**2
    A,C=q(1.,0.),q(0.,1.)
    B=(q(1.,1.)-A-C)/2
    return (A*C-B*B)/(C*C)
def predict(w,h,f=1.):
    r=4**float(alpha(w))
    # Independent radii b and b^2. The same coordinate duration gives
    # delay proportional to the difference of the two lapse values.
    d1=4**float(alpha(w))-1
    d2=16**float(alpha(w))-1
    a=normalized(d1,.6,-.3,h)
    b=normalized(d2,1.1,.4,h,f)
    return sqrt(b/a)-1,r
for w in (first,second,F(1,3),F(2,3)):
    estimates=[]
    for h in (0.01,0.001,0.0001):
        p,r=predict(w,h)
        estimates.append(p)
    assert abs(p-r)<2e-6
    print('w=%s  I=%s  target=%.9f  scans'% (w,curve(w),r),*(f'{p:.9f}' for p in estimates))
bias,r=predict(F(1,3),.0001,1.1)
assert abs(bias-((1+r)/1.1-1))<2e-6
print('10%% flux-axis drift in second scan: estimated %.9f, target %.9f'%(bias,r))
# Reconstruct the dark probability from brightness minus darkness at
# analyzer settings 0 and -pi/2, plus an identical-operation reference.
def read(x,y,g):
    s=(abs(x)**2+abs(y)**2)/2
    def ports(phaseangle):
        c=(phase(1j*phaseangle)*g*x.conjugate()*y).real
        return (s+c)/2,(s-c)/2
    b,d=ports(0)
    p,m=ports(-pi/2)
    return b+d, complex(b-d,p-m)
def corrected(x,y,g,cal):
    s,z=read(x,y,g)
    _,ref=read(1,1,cal)
    if abs(ref)==0: raise ValueError('No contrast')
    return (s-(z/ref).real)/2
tests=0;worst=0.
# Both arms use the same pair of SU(2) rotations about X and a tilted
# axis in the XZ plane, prepared and selected along Y.
for r,angle,v,t in product((0.,.6,pi/2),(0.,.5,pi/2,pi),(.15,.83,1.),(-.6,.2,pi/2)):
    X=complex(cos(r)**2-sin(r)**2*cos(angle),sin(r)**2*sin(angle))
    Y=X.conjugate()
    g=v*phase(1j*t)
    err=abs(corrected(X,Y,g,g)-abs(X-Y)**2/4)
    worst=max(err,worst)
    tests+=1
assert worst<2e-15
print('Phase and contrast recovery: %d cases, max absolute error %.3g'%(tests,worst))
drift=corrected(1,1,phase(.01j),1)
assert abs(drift-sin(.005)**2)<1e-14
print('Identical operations, unmatched phase drift 0.01 rad: false positive %.9g'%drift)
# Exact Pauli products for two prescribed rotations.
def mult(a,b):
    s,x,y,z=a
    t,u,v,w=b
    return (s*t-x*u-y*v-z*w,s*u+t*x+y*w-z*v,s*v+t*y+z*u-x*w,s*w+t*z+x*v-y*u)
def gate(t,offset):
    A=(cos(t),sin(t),0.,0.)
    B=(cos(t),sin(t)*cos(t+offset),0.,sin(t)*sin(t+offset))
    ab,ba=mult(A,B),mult(B,A)
    return abs(complex(ab[0]-ba[0],ba[2]-ab[2])/2)**2
print('t   P(t)   P(t/2)/P(t)   expected events per million')
for t in (.3,.15,.075,.0375):
    p=gate(t,0)
    ratio=gate(t/2,0)/p
    assert abs(p/sin(t)**6-1)<1e-13
    assert abs(ratio-1/(64*cos(t/2)**6))<1e-13
    print(f'{t:.4f}   {p:.8g}   {ratio:.9g}   {1e6*p:.8g}')
for d in (0.,.01):
    t=1e-8
    slope=log2(gate(t,d)/gate(t/2,d))
    assert abs(slope-(4 if d else 6))<2e-6
    print('Gate offset',d,'local log2 slope',round(slope,7))
print('PASS. Calibrated idealizations and deliberate negative controls only.')

