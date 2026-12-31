"""Dimensionless construction. No material, experimental or fitted data."""
from math import pi, sin, sqrt, log1p, expm1, acos, ceil, isclose
from fractions import Fraction as Q
def check(ok):
    if not ok: raise ArithmeticError('failed control')
def chance(n,q):
    return -expm1(n*log1p(-q))
def run():
    # Detector reads the gain between x and x/2. Reference L stays fixed.
    for j in range(1,21):
        for i in range(1,21):
            x,L=Q(1,2**i),Q(j,10)
            delta=L/(L+x/2)-L/(L+x)
            check(0<delta==L*x/((L+x)*(2*L+x))<x/L)
            check(x/(x+x/2)-x/(x+x)==Q(1,6))
    print('400 rational detector checks. Retuned gain 1/6.')
    # Unit hbar, c, G. Compare single shot at a specified target
    # to the isolated compactness condition at the first successful phase.
    for p,k,f,b in [(0.5,1,1,1),(1,1,1,1),(0.5,pi,1,1),(0.5,4,1,1)]:
        a=acos(1-2*p)/k
        cutoff=sqrt(2*f*a/b)
        for t in (0.99,1.01):
            x=t*cutoff
            e=a/x
            check((2*f*e<b*x)==(t>1))
            check(isclose(sin(k*e*x/2)**2,p))
        print('p %.2f k %.6f cutoff %.8f in Planck lengths'%(p,k,cutoff))
    # Equal pulses, half the exterior cap, unit geometry, no false clicks.
    print('length    E   single-click   minimum N   exposure   N*x^4    W*x^3')
    for j in range(7):
        x=2.**(-j)
        e=x/4
        theta=e*x
        q=sin(theta/2)**2
        n=ceil(log1p(-0.5)/log1p(-q))
        w=n*e
        check(chance(n-1,q)<0.5<=chance(n,q))
        check(n<=ceil((pi/theta)**2))
        check(2*e<x and w*x**3>4)
        print('%7.5f %9.7f %.9g %10d %12.5f %9.5f %9.5f'%(x,e,q,n,w,n*x**4,w*x**3))
    # One common false-click rate per trial erodes the ideal guarantee.
    false_rate=1e-6
    print('If independent false-click probability is 1e-6 at zero displacement:')
    for n in (45,710,11357,181705,2907270):
        print('N',n,'false-positive probability %.7f'%chance(n,false_rate))
if __name__=='__main__':run()
