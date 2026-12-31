"""An integer interval test for the degree-97 integrality obstruction at 389a1."""
from fractions import Fraction
from math import factorial, isqrt

from certificate import fourier_coefficients

if not __debug__:
    raise RuntimeError("The interval guards require assertions")
S = 10**240
M = 187022866628199982766488387


class Box:
    def __init__(self, lo, hi=None):
        self.lo = lo
        self.hi = lo if hi is None else hi
        assert self.lo <= self.hi

    def __add__(self, b):
        return Box(self.lo + b.lo, self.hi + b.hi)

    def __sub__(self, b):
        return Box(self.lo - b.hi, self.hi - b.lo)

    def __mul__(self, b):
        p = (self.lo*b.lo, self.lo*b.hi, self.hi*b.lo, self.hi*b.hi)
        return Box(min(p)//S, -(-max(p)//S))

    def div(self, n):
        assert n > 0
        return Box(self.lo//n, -(-self.hi//n))

    def inv(self):
        assert self.lo > 0
        return Box(S*S//self.hi, -(-S*S//self.lo))

    def sqrt(self):
        assert self.lo > 0
        return Box(isqrt(S*self.lo), isqrt(S*self.hi)+1)

    def widen(self, amount):
        return Box(self.lo-amount, self.hi+amount)


def num(n, d=1):
    return Box(n*S).div(d)


ONE = num(1)


def exp_pos(x):
    assert 0 <= x.lo <= x.hi <= 512*S
    a = x.div(512)
    term = total = ONE
    for j in range(1, 81):
        term = (term*a).div(j)
        total = total+term
    total = Box(total.lo, total.hi+num(2, factorial(81)).hi)
    for _ in range(9):
        total = total*total
    return total


def machin_pi():
    def atan(q):
        z = sum(Fraction((-1)**k, (2*k+1)*q**(2*k+1)) for k in range(80))
        return num(z.numerator, z.denominator).widen(num(1,161*q**161).hi)
    return num(16)*atan(5)-num(4)*atan(239)


def log_pos(x):
    # log(x) = 32 atanh((x^(1/16)-1)/(x^(1/16)+1)).
    assert x.lo >= S
    for _ in range(4):
        x = x.sqrt()
    z = (x-ONE)*(x+ONE).inv()
    assert 0 <= z.lo <= z.hi <= S//4
    t, z2, total = z, z*z, num(0)
    for j in range(64):
        total = total+t.div(2*j+1)
        t = t*z2
    return num(32)*Box(total.lo, total.hi+2*t.hi)

def period(pi):
    def root(a,b):
        def f(x):
            return 4*x**3+4*x*x-8*x+1
        a,b = Fraction(a), Fraction(b)
        assert f(a)*f(b)<0
        for _ in range(320):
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


def area(pi, rate, count):
    c=num(2)*pi*num(389).sqrt().inv()
    assert c.lo*7 > 2*S and exp_pos(num(7)).lo > 1000*S
    coeff=fourier_coefficients((0,1,1,-2,0),{389},count)
    total=num(0)
    for j in range(1,7*rate+1):
        t=num(j,rate)
        et=exp_pos(t)
        q=exp_pos(c*et).inv()
        assert 4*q.hi < 3*S
        # The omitted tail is <= 2*(N+1)*q^(N+1)/(1-q)^2.
        bound=num(32*(count+1))
        v=num(0)
        for a in reversed(coeff[1:]):
            v=(v+num(a))*q
            bound=bound*q
        total=total+t*t*et*v.widen((bound*q).hi)
    trap=num(3200)*(exp_pos(pi*num(rate))-ONE).inv()
    tail=num(401600)*exp_pos(num(250)).inv()
    return c*total.div(rate).widen(trap.hi+tail.hi)


def run(rate, count, steps):
    pi=machin_pi()
    p,q,pq=[height(x,steps) for x in (0,1,-2)]
    off=(pq-p-q).div(2)
    reg=p*q-off*off
    a=area(pi,rate,count)
    omega=period(pi)
    d=a*(omega*reg).inv()
    print("Grid, Fourier cutoff, height steps:",rate,count,steps)
    for name,value in [('area',a),('period',omega),('regulator',reg),('D',d)]:
        print(name, value.lo//10**168, -(-value.hi//10**168), "in units of 10^-72")
    radius=max(abs(d.lo-S),abs(d.hi-S))
    assert d.lo<=S<=d.hi and radius*10**63<S
    assert 2*M*M*radius<S
    assert -(-d.lo*M*M//S)==d.hi*M*M//S==M*M
    print("Only possible integral M^2 D:", M*M)
    return d


if __name__=="__main__":
    first=run(56,560,110)
    second=run(64,640,120)
    assert max(first.lo,second.lo)<=min(first.hi,second.hi)

    radius = max(S-second.lo, second.hi-S)
    assert radius*10**72 < 4*S
    assert 10**18*M*M*radius < S
    assert (40*10**16)**4*radius < S
    print("Verified |D-1| < 4e-72 and separation for denominators up to 10^18 of M^2 D.")
