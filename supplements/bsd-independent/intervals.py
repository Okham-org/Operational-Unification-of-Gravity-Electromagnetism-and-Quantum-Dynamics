# Adapted from the conductor-389 study v0.3, DOI 10.5281/zenodo.25727719.
# No BSD input. Assertions must stay enabled.
from fractions import Fraction
from math import factorial, isqrt



if not __debug__:
    raise RuntimeError("The interval guards require assertions")
S = 10**450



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
    for j in range(1, 121):
        term = (term*a).div(j)
        total = total+term
    total = Box(total.lo, total.hi+num(2, factorial(121)).hi)
    for _ in range(9):
        total = total*total
    return total


def machin_pi():
    def atan(q):
        z = sum(Fraction((-1)**k, (2*k+1)*q**(2*k+1)) for k in range(115))
        return num(z.numerator, z.denominator).widen(num(1,231*q**231).hi)
    return num(16)*atan(5)-num(4)*atan(239)


def log_pos(x):
    # log(x) = 32 atanh((x^(1/16)-1)/(x^(1/16)+1)).
    assert x.lo >= S
    for _ in range(4):
        x = x.sqrt()
    z = (x-ONE)*(x+ONE).inv()
    assert 0 <= z.lo <= z.hi <= S//4
    t, z2, total = z, z*z, num(0)
    for j in range(120):
        total = total+t.div(2*j+1)
        t = t*z2
    return num(32)*Box(total.lo, total.hi+2*t.hi)
