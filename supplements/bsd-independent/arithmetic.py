# Adapted from the conductor-389 study v0.3, DOI 10.5281/zenodo.25727719.
# No BSD input. Assertions must stay enabled.
"""Real period, height matrix, regulator. No analytic input."""
from fractions import Fraction
from intervals import S, ONE, Box, num, log_pos, machin_pi

def period(pi):
    def root(a,b):
        def f(x):
            return 4*x**3+4*x*x-8*x+1
        a,b = Fraction(a), Fraction(b)
        assert f(a)*f(b)<0
        for _ in range(480):
            u=(a+b)/2
            if f(u)*f(a)>0:
                a=u
            else:
                b=u
        return Box(num(a.numerator,a.denominator).lo, num(b.numerator,b.denominator).hi)
    x,y,z = root(-3,-1),root(0,Fraction(1,2)),root(Fraction(3,4),1)
    a,b = (z-x).sqrt(),(z-y).sqrt()
    for _ in range(10):
        a,b=(a+b).div(2),(a*b).sqrt()
    return num(2)*pi*Box(b.lo,a.hi).inv()


def height(x, steps):
    top=x**4+4*x*x-2*x+3
    r=num(4*x**3+4*x*x-8*x+1,top)
    h=log_pos(num(top)).div(4)
    for j in range(1,steps):
        r=Box(max(0,r.lo),min(r.hi,num(4,3).hi))
        f=ONE+r*r*(num(4)+r*(num(-2)+num(3)*r))
        f=Box(max(S,f.lo),f.hi)
        h=h+log_pos(f).div(4**(j+1))
        r=r*(num(4)+r*(num(4)+r*(num(-8)+r)))*f.inv()
    return Box(h.lo,h.hi+log_pos(num(54)).div(3*4**steps).hi)



def arithmetic(steps):
    # P=(0,0), Q=(1,0) and P+Q=(-2,-1).
    # Duplication and period use the minimal equation, with both real components.
    p, q, plus = [height(x,steps) for x in (0,1,-2)]
    mix = (plus-p-q).div(2)
    reg = p*q - mix*mix
    assert reg.lo>0
    omega = period(machin_pi())
    # I_1 and trivial torsion are arithmetic inputs. Sha is not included.
    return dict(hP=p, hQ=q, hSum=plus, reg=reg, period=omega, B0=omega*reg)

if __name__ == "__main__":
    for key,v in arithmetic(220).items():
        print(key, v.lo, v.hi)
