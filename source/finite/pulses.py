"""Exact controls for two pulses. Run with python3 -B pulses.py."""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise SystemExit("Run Python without -O.")

E, Y = (1, 2), (F(4,5), F(9,5))
eps = F(3,100)


def intervals(e):
    return [(max(F(0), (y-e)/w), (y+e)/w) for y,w in zip(Y,E)]


def box(k,d,e=eps):
    I = intervals(e)
    M = max(l for l,u in I)
    g = max(0,M-min(u for l,u in I))
    return k >= M and k*d >= g


def bias(k,d):
    return k >= F(177,200) and k*d >= F(17,200) and k*(1+d) >= 1


def polygon(k,d,shared=False):
    # Independent check by intersecting the boundary lines in product space.
    p = [(1,0,k),(0,1,k),(1,-1,k*d),(-1,1,k*d)]
    for (l,u),(a,b) in zip(intervals(eps),[(1,0),(0,1)]):
        p.extend([(a,b,u),(-a,-b,-l)])
    if shared:  # y1-x1 = y2-2*x2
        p.extend([(1,-2,Y[0]-Y[1]),(-1,2,Y[1]-Y[0])])
    out = set()
    for (a,b,c),(r,s,t) in product(p,repeat=2):
        det = a*s-b*r
        if det:
            x,y = F(c*s-b*t,det), F(a*t-c*r,det)
            if all(A*x+B*y <= C for A,B,C in p):
                out.add((x,y))
    return out


assert intervals(eps) == [(F(77,100),F(83,100)),(F(177,200),F(183,200))]
assert (Y[1]-2*Y[0])/3 == F(1,15)
assert all(abs(y-F(13,15)*w)==F(1,15) for w,y in zip(E,Y))
assert box(1,0,F(1,15)) and not box(1,0)
d0 = F(1,20)
pulses = polygon(F(11,10), d0)
assert pulses == {(F(83,100),F(177,200))}
p = next(iter(pulses))
eta = tuple(t/F(11,10) for t in p)
assert eta == (F(83,110),F(177,220)) and eta[1]-eta[0] == d0
assert all(F(11,5)*(v/2)==t for v,t in zip(eta,p))
assert not box(1,d0)
assert box(1,F(3,50)) and not bias(1,F(3,50))
assert box(F(177,200),F(1,10)) and not bias(F(177,200),F(1,10))
assert bias(F(10,11),F(1,10))
assert (F(177,200)/F(83,100),F(183,200)/F(77,100)) == (F(177,166),F(183,154))
checks = 0
for k,d in product([F(4,5),F(177,200),F(9,10),F(10,11),F(183,200),
                    F(1),F(11,10),F(17,10),F(11,5)],
                   [F(0),F(1,20),F(11,200),F(3,50),F(11,177),
                    F(17,200),F(1,10),F(1)]):
    for shared,test in [(False,box),(True,bias)]:
        assert bool(polygon(k,d,shared)) == test(k,d), (k,d,shared)
        checks += 1
print("PASS", checks, "exact polygon comparisons")
print("d=1/20: lower k=11/10, efficiencies", *eta)
print("k=1, d=3/50: box accepts, common bias rejects")
