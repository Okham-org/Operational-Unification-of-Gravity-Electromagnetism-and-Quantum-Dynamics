"""Contract the static spherical metric with an arbitrary isotropic pressure profile.

Take Lambda=0 and G=c=1, without a barotropic law. Einstein's temporal and
radial components and the hydrostatic equation are inputs. Units are set by
the areal radius at the event. Based on measures/linear_metric.py.
"""
from functools import cache
from itertools import product
import sympy as sp

t, r, theta, phi = coords = sp.symbols("t r theta phi", real=True)
x, y, z = sp.symbols("x y z", real=True)
N, f = (sp.Function(name)(r) for name in ("N", "f"))
g = [-N**2, 1/f, r**2, r**2*sp.sin(theta)**2]
I = range(4)

@cache
def partial(i,j,k):
    return sp.diff(g[i], coords[k]) if i == j else sp.S.Zero

@cache
def gamma(i,j,k):
    return (partial(i,k,j) + partial(i,j,k) - partial(j,k,i))/(2*g[i])

def riemann(i,j,k,l):
    value = sp.diff(gamma(i,l,j),coords[k]) - sp.diff(gamma(i,k,j),coords[l])
    value += sum(gamma(i,k,h)*gamma(h,l,j)-gamma(i,l,h)*gamma(h,k,j) for h in I)
    return sp.simplify(sp.trigsimp(value, method='fu'))

# D=r*d/dr, x=2m/r, y=8*pi*r^2*rho, z=8*pi*r^2*p, L=D log N.
# In particular no derivative of y and no constant w are required.
L = (x+z)/(2*(1-x))
Dx = y-x
Dz = 2*z-(y+z)*L
DL = L.diff(x)*Dx + L.diff(z)*Dz
subs = {N.diff(r,2): N*(DL+L**2-L)/r**2, N.diff(r): N*L/r,
        f.diff(r): -Dx/r, f: 1-x}

def reduced(expr):
    return sp.factor(sp.trigsimp(expr.xreplace(subs), method='fu'))

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
Riem = {(i,j,k,l):reduced(riemann(i,j,k,l)) for i,j,k,l in product(I,repeat=4)}
Ric = {(j,l):sum(Riem[i,j,i,l] for i in I) for j,l in product(I,repeat=2)}
assert all(Ric[i,j] == 0 for i,j in product(I,repeat=2) if i!=j)
diag = [reduced(r**2*Ric[i,i]/g[i]) for i in I]
assert all(sp.expand(a-b)==0 for a,b in zip(diag,[-(y+3*z)/2]+[(y-z)/2]*3))
R = sp.factor(sum(diag))
J = sp.factor(sum(a**2 for a in diag))
K = reduced(r**4 * sum(g[i]*a**2/(g[j]*g[k]*g[l]) for (i,j,k,l),a in Riem.items()))
assert sp.expand(R-y+3*z) == 0
assert sp.expand(J-y**2-3*z**2) == 0
assert sp.expand(K-(12*x**2-8*x*y+3*y**2+2*y*z+3*z**2)) == 0
assert sp.factor(4*J-R**2-3*(y+z)**2) == 0
assert sp.factor(3*K-6*J+R**2-4*(3*x-y)**2) == 0
assert sp.factor((1+2*L)*x - (2*L-z)) == 0
print("SymPy",sp.__version__)
print("r^2 Ricci mixed diagonal",diag)
print("r^2 R",R)
print("r^4 J",J)
print("r^4 K",K)
print("PASS: arbitrary isotropic pressure. Static spherical reduced equations supplied.")
