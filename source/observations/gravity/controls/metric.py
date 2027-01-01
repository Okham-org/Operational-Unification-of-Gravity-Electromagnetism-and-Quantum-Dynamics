"""Direct metric cross-check. Exact fractions, no field equations or symbolic dependencies."""
from fractions import Fraction as Q
from functools import lru_cache

axes = range(4)


def curvature(r, w, u, t, b, v, z):
    # Diagonal metric and its first and second partials at theta = pi/2.
    # Only d/d r and d²/d theta² survive there.
    g = (-w, 1/b, r*r, r*r)
    radial = (-u, -v/b**2, 2*r, 2*r)
    radial2 = (-t, 2*v*v/b**3-z/b**2, 2, 2)

    def dg(i, a, c):
        return radial[i] if i == a and c == 1 else Q(0)

    def ddg(i, a, c, d):
        if i == a and c == d == 1:
            return radial2[i]
        if i == a == 3 and c == d == 2:
            return -2*r*r
        return Q(0)

    @lru_cache(None)
    def gamma(i, j, k):
        return (dg(i, k, j)+dg(i, j, k)-dg(j, k, i))/(2*g[i])

    @lru_cache(None)
    def dgamma(i, j, k, a):
        return ((ddg(i, k, j, a)+ddg(i, j, k, a)-ddg(j, k, i, a))/(2*g[i])
                - dg(i, i, a)*gamma(i, j, k)/g[i])

    def ric(j, k):
        return sum(dgamma(i, j, k, i) - dgamma(i, i, j, k)
                   + sum(gamma(i, i, a)*gamma(a, j, k) - gamma(i, k, a)*gamma(a, i, j)
                         for a in axes) for i in axes)

    assert all(ric(i, j) == 0 for i in axes for j in axes if i != j)
    tt, rr, hh, pp = [r*r*ric(i, i)/g[i] for i in axes]
    assert pp == hh
    return (tt+rr+hh+pp)/2-tt, rr-tt, hh-tt, -2*tt


def profile(d, e, r):
    return 1-e/r+d*e/r**2, e/r**2-2*d*e/r**3, -2*e/r**3+6*d*e/r**4


def check(d, b, e, r):
    w, u, t = profile(d, e, r)
    f, v, z = profile(b, e, r)
    a = r*u/(2*w)
    rho = 1-f-r*v
    pr = 2*f*a-1+f
    pt = f*(r*r*t/(2*w)-a*a+a)+r*v/2*(a+1)
    direct = curvature(r, w, u, t, f, v, z)
    assert direct == (rho, rho+pr, rho+pt, rho+pr+2*pt)
    return direct


print('d b | rescaled rho, radial, angular, active at E=1 r=3 | shell contrast')
pairs = [(Q(0), Q(0)), (Q(0), Q(1)), (Q(1,4), Q(1,4)), (Q(1,4), Q(1,8))]
for d, b in pairs:
    contrast = sum(a*profile(d, Q(1), Q(r))[0] for a,r in [(1,3), (-4,6), (3,9)])
    assert contrast == d/27
    print(d, b, '|', *check(d, b, Q(1), Q(3)), '|', contrast)
count = 0
for d in map(Q, ['0','1/4','1/3','1']):
    for b in map(Q, ['0','1/8','1/4','1']):
        for e in map(Q, ['0','1/3','1/2','1']):
            for r in map(Q, ['201/100','3','6','9','1000']):
                check(d, b, e, r)
                count += 1
trial = curvature(Q(3), *profile(Q(1,4), Q(1), Q(3)), Q(1), Q(0), Q(0))
assert trial == (0, Q(2,5), Q(-1,5), 0)
print('One load with B=1 at E=1, r=3 |', *trial)
print('PASS', count, 'exact evaluations plus single-load check')
