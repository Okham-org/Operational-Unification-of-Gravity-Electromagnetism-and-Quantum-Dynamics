"""Static spherical p=w*rho, G=c=1, Lambda=0; no external data.

Run python3 linear_metric.py with SymPy. The TOV system is supplied. Compute
the curvature directly in a spherical chart, away from the polar axis.
"""
from functools import cache
from itertools import product
import sympy as sp

t, r, th, ph = coords = sp.symbols("t r theta phi", real=True)
u,v = sp.symbols("u v", real=True)
N, f = (sp.Function(name)(r) for name in ("N","f"))
g = [-N**2, 1/f, r**2, r**2*sp.sin(th)**2]
I = range(4)

@cache
def partial(i,j,k):
    return sp.diff(g[i], coords[k]) if i == j else sp.S.Zero

@cache
def gamma(i,j,k):
    return (partial(i,k,j) + partial(i,j,k) - partial(j,k,i))/(2*g[i])

@cache
def riemann(i,j,k,l):
    value = sp.diff(gamma(i,l,j),coords[k]) - sp.diff(gamma(i,k,j),coords[l])
    value += sum(gamma(i,k,h)*gamma(h,l,j)-gamma(i,l,h)*gamma(h,k,j) for h in I)
    return sp.simplify(sp.trigsimp(value, method='fu'))

# t_log = log(r/r0), u=2m/r, v=8*pi*r^2*rho. D=r*d/dr.
w=sp.symbols("w", positive=True)
L = (u+w*v)/(2*(1-u))   # D log N
Du, Dv = v-u, v*(2-(1+w)*L/w)
DL = L.diff(u)*Du + L.diff(v)*Dv
substitutions = {
    N.diff(r,2): N*(DL+L**2-L)/r**2, N.diff(r): N*L/r,
    f.diff(r): -Du/r, f: 1-u
}
def reduce(expr):
    return sp.factor(sp.trigsimp(expr.xreplace(substitutions),method='fu'))

# Contract R^i_jkl directly. Include the signs of the metric.
R = {(i,j,k,l):reduce(riemann(i,j,k,l)) for i,j,k,l in product(I,repeat=4)}
Ric = {(j,l):sum(R[i,j,i,l] for i in I) for j,l in product(I,repeat=2)}
assert all(Ric[i,j]==0 for i,j in product(I,repeat=2) if i!=j)
diag = [reduce(Ric[i,i]/g[i]) for i in I]
target = [-(1+3*w)*v/(2*r**2)] + [(1-w)*v/(2*r**2)]*3
assert all(sp.factor(x-y)==0 for x,y in zip(diag,target))
Ric2 = reduce(sum(x**2 for x in diag))
K = reduce(sum(g[i]*a**2/(g[j]*g[k]*g[l]) for (i,j,k,l),a in R.items()))
ratio = sp.factor(K/Ric2)
formula=(3+3*w**2+2*w-8*u/v+12*(u/v)**2)/(1+3*w**2)
assert sp.factor(ratio-formula)==0
dv_reduced = v*(4*w-(1+5*w)*u-w*(1+w)*v)/(2*w*(1-u))
assert sp.factor(Dv-dv_reduced)==0
print("SymPy",sp.__version__)
print("mixed Ricci",diag)
print("Ricci^2",Ric2)
print("Riemann^2",K)
print("ratio",ratio)
print("PASSED reduced dv and ratio for arbitrary constant w>0")
