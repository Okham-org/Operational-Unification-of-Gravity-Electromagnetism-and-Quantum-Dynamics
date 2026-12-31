"""Static spherical radiation, G=c=1, Lambda=0; no external data.

Run python3 curvature.py with SymPy. The TOV system is supplied. Compute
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
L = (u+v/3)/(2*(1-u))   # D log N
Du, Dv = v-u, v*(2-4*L)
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
assert diag == [-v/r**2]+[v/(3*r**2)]*3, diag
assert sp.simplify(sum(diag))==0
Ric2 = reduce(sum(x**2 for x in diag))
K = reduce(sum(g[i]*w**2/(g[j]*g[k]*g[l]) for (i,j,k,l),w in R.items()))
ratio = sp.factor(K/Ric2)
assert sp.factor(ratio-2-(3*u/v-1)**2)==0
print("SymPy",sp.__version__)
print("mixed Ricci",diag)
print("Ricci^2",Ric2)
print("Riemann^2",K)
print("ratio",ratio,"= 2+(3*u/v-1)^2")
fixed = {u:sp.Rational(3,7), v:sp.Rational(3,7)}
assert [sp.simplify(expr.subs(fixed)) for expr in (Du,Dv,L,ratio,r**4*K,r**4*Ric2)] == [
    0,0,sp.Rational(1,2),6,sp.Rational(72,49),sp.Rational(12,49)]
print("fixed point: u=v=3/7, D log N=1/2, Riemann^2/Ricci^2=6")
print("r^4 Riemann^2 = 72/49, r^4 Ricci^2 = 12/49")
# A point with ratio 6, not an equilibrium of the dimensionless flow.
sample = {u:sp.Rational(1,4), v:sp.Rational(1,4)}
vals = [sp.simplify(expr.subs(sample)) for expr in (ratio,Du,Dv)]
assert vals==[6,0,sp.Rational(5,18)]
print("one-point control u=v=1/4: ratio,Du,Dv =",vals)

# Lyapunov function and spectrum of the dimensionless radius flow.
a=sp.Rational(3,7)
V=4*((1-a)*sp.log((1-a)/(1-u)) - (u-a)) + v-a-a*sp.log(v/a)
dV=sp.factor(V.diff(u)*Du+V.diff(v)*Dv)
assert sp.factor(dV+(4*(u-a)**2+sp.Rational(2,3)*(v-a)**2)/(1-u))==0
J=sp.Matrix([Du,Dv]).jacobian([u,v]).subs(fixed)
assert J == sp.Matrix([[-1,1],[-3,-sp.Rational(1,2)]])
print("Lyapunov derivative",dV)
print("Jacobian",J)
print("eigenvalues",list(J.eigenvals()))
print("linear mode ratios",sp.exp(8*sp.pi/sp.sqrt(47)).evalf(10),sp.exp(-6*sp.pi/sp.sqrt(47)).evalf(10))
