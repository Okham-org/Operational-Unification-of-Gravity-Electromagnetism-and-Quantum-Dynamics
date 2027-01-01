"""Synthetic calibration tests. G_REF is confined to forward signal sizing."""
from fractions import Fraction as F
from itertools import product
from math import pi, sqrt, isclose

c = 299792458
h = 6.62607015e-34
k = 1.380649e-23
G_REF = 6.67430e-11
a = 8*pi**5*k**4/(15*h**3*c**3)
du = a*(600**4-300**4)
dQ = 8*pi*G_REF*du/c**4
print(f"Blackbody contrast J/m^3 {du:.8e}, forecast dQ m^-2 {dQ:.8e}")
print(f"Squared-ratio threshold for one metre {dQ/6:.8e}")
assert 3.18e-48 < dQ/6 < 3.19e-48
nu = k*300/h
W = (nu/0.5)**4 - (nu/1.0)**4
assert isclose(du,8*pi**5*h*W/(15*c**3),rel_tol=1e-14)
# Basis of symmetric four by four matrices. Verify each component.
tetra = [(1,i/sqrt(3),j/sqrt(3),i*j/sqrt(3)) for i,j in product((-1,1), repeat=2)]
six = [(1,*(s*int(j==i) for j in range(3))) for s in (-1,1) for i in range(3)]
for i in range(4):
    for j in range(i,4):
        for dirs in (tetra,six):
            moment = sum(x[i]*x[j] for x in dirs)/len(dirs)
            assert isclose(moment, (1 if i==0 else 1/3)*int(i==j), abs_tol=1e-15)
print("PASS tetrahedral and axial rules on all ten components")

def read(u,t,kappa):
    return (kappa*(4*u+t)/3 + 17, kappa*(u+t/2)-5-13)

for K, u, t in product(map(F,(1,3,7)),map(F,(-2,1,6)),map(F,(-7,0,9))):
    H1,Q1 = read(10,0,K)
    H2,Q2 = read(10+u,t,K)
    H,Q = H2-H1,Q2-Q1
    assert (3*H/2-Q)/u == K
    assert (3*H/4-Q) == -K*t/4
    assert (3*H/(4*u)==K) == (t==0)
print("PASS 27 contrasts with shared offsets and varying trace")

f1,f2,f3 = 1-4/pi**2,1,1-4/(9*pi**2)
for m,b in product((-2,0,5),repeat=2):
    X,Y,Z = (m+f*b for f in (f1,f2,f3))
    assert isclose((f2*X-f1*Y)/(f2-f1),m,abs_tol=1e-12)
    assert isclose(9*Z,X+8*Y,abs_tol=1e-12)
    assert abs(9*(Z+1)-X-8*Y) > 8.99
print("PASS three windows, including deliberate failures")
count = 0
for A,B in product(map(F,(1,2,3)), repeat=2):
    for i,j,l in product(range(11), repeat=3):
        if i==j:
            continue
        x,y = A*i,B*(10-i)
        u,v = A*j,B*(10-j)
        d = x*v-u*y
        assert A == d/(10*(v-y)) and B == d/(10*(x-u))
        assert (x+y==u+v) == (A==B)
        assert A*l*(v-y)+B*(10-l)*(x-u)==d
        assert (A*l+1)*(v-y)+B*(10-l)*(x-u)!=d
        count += 1
assert count == 10890
print("PASS",count,"two-receiver triples and negative controls")
