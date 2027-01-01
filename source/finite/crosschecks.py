"""Synthetic consistency tests. All except the sinc evaluations are rational."""
from fractions import Fraction as F
import math
if not __debug__:
    raise SystemExit("Run Python without -O.")

pos = [F(x,54) for x in (-6,3,-18,1,-24,-2,50,25,25)]
neg = [F(x,54) for x in (-42,39,-54,37,-42,16,50,25,25)]
assert sum(pos) == sum(neg) == 1
assert sum(pos[:6]) == sum(neg[:6]) == F(-23,27)
assert sum(pos[6:]) == sum(neg[6:]) == F(50,27)
assert sum(abs(p-m) for p,m in zip(pos,neg)) + 2 == F(16,3)
assert sum(abs(7*p-4*m) for p,m in zip(pos,neg)) + 11 == F(244,9)
for delta in [F(0), F(1,100), F(1), F(3,2)]:
    for i in range(49):
        b = delta*i/24
        d = max(9*delta/8, (297*delta-27*b)/244)
        c = (244*d-297*delta)/27
        z = 18*delta-15*d
        assert abs(z) <= d and abs(c) <= b
        a = (d,-d,d,-d,z,-d,d,d,d)
        assert sum(p*q for p,q in zip(pos,a)) == 3*delta+c-d
        assert sum(m*q for m,q in zip(neg,a)) == -3*delta+c+d
print("Shared bias. Two contrasts and 196 feasible boundary constructions.")

r = 7
q0, q1 = F(297,34300), F(303,34300)
h0, h1 = F(399,34300), F(401,34300)
L = max(0,q0,3*h0/4)
U = min(q1,3*h1/4)
a, b = 2*r*r*L, 2*r*r*U
assert (a,b) == (F(1197,1400),F(1203,1400))
assert 4*(b-a) == 2*r*r*(q1-q0)
assert a <= F(6,7) <= b
assert 2*r*r*q0 <= F(298,350) < F(299,350) < a
print("Surface range [1197,1203]/1400. The proposed [298,299]/350 fails.")

def sinc(x):
    return 1.0 if x == 0 else math.sin(x)/x

def missing(x):
    return 2*(1-sinc(x)**2)

for x in (0, math.pi/4, math.pi/2, math.pi, 1.7*math.pi, 4):
    gain = 2*sinc(x)**2*math.sin(x)**2
    assert abs(missing(2*x)-missing(x)-gain)<1e-14 and gain >= 0
assert missing(1.5*math.pi) < missing(math.pi)

def power(x,y):
    return x*x/2+2*y*y

a,b = (F(2),F(0)),(F(0),F(1))
mean = tuple((x+y)/2 for x,y in zip(a,b))
assert power(*a) == power(*b) == 2
assert (power(*a)+power(*b))/2-power(*mean) == 1
print("Six window checks. A 45-degree physical rotation can give a false variance of 1.")
