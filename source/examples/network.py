"""Interaction work and the two-site consistency test, Sections 16.7–16.10.

Pure Python 3, no fitted data. Rational checks are exact. Decimal checks
are numerical illustrations of the analytic result in Section 16.10.
"""
from fractions import Fraction as F
from decimal import Decimal as D, localcontext


def triangle(p, u, v):
    return -u-p*v, -v-p*u


def energy(p, u, v):
    x, y = triangle(p, u, v)
    return (u*x + v*y)/2


def check_linear():
    for p in (F(1, 4), F(1, 2), F(3, 4)):
        w, t = 1/(1+p), p/(1-p*p)
        for s in (F(0), F(1, 4), F(1, 2), F(1)):
            a, b = s, 1-s
            x, y = triangle(p, a, b)
            assert w*x + t*(x-y) == -a and w*y + t*(y-x) == -b
            assert -w*(x+y) == a+b
            assert x-y == (1-p)*(1-2*s)
            q = F(2, 5)
            assert energy(p, a+q, b)-energy(p, a, b) == q*x-q*q/2
            def work(a, b):
                return energy(p, a, b+q)-energy(p, a+q, b)
            assert work(a, b)-work(F(0), F(0)) == q*(y-x)
        x, y = triangle(p, F(0), F(1))
        print("p", p, "d12", 2*(1-p), "u", 0, x, y)

    # exp(-a) = 1/4 and exp(-b) = 1/16 at p=1/2.
    # Omit the same additive term -a-b in both paths.
    first = (1-F(1, 4)) + F(1, 2)*(1-F(1, 16))
    second = (1-F(1, 16)) + F(1, 4)*(1-F(1, 4))
    assert first-second == F(3, 32)
    print("Work in order 12 minus order 21 under the mixed prescription", first-second)


def minimum(a, b):
    # Reduced inverse response L = [[4,-2],[-2,4]] / 3.
    # Newton solve of Lu + E exp(u) = 0 for the two specified loads.
    x = y = D(0)
    for _ in range(20):
        q, r = a*x.exp(), b*y.exp()
        f, g = 4*x-2*y+3*q, 4*y-2*x+3*r
        if max(abs(f), abs(g)) < D("1e-49"):
            break
        A, B = 4+3*q, 4+3*r
        det = A*B-4
        x, y = x-(B*f+2*g)/det, y-(A*g+2*f)/det
    else:
        raise ArithmeticError("Stationarity residual too large")
    lx, ly = triangle(D("0.5"), a, b)
    assert lx <= x <= 0 and ly <= y <= 0
    val = (2*x*x-2*x*y+2*y*y)/3 + a*(x.exp()-1) + b*(y.exp()-1)
    assert abs(val - (-(x*q+y*r)/2 + q+r-a-b)) < D("1e-47")
    return val, x, y


def check_weighted():
    with localcontext() as ctx:
        ctx.prec = 70
        a, b = 2*D(2).ln(), 4*D(2).ln()
        val, x, y = minimum(a, b)
        print("Weighted model. Minimum, u1, u2", *(f"{v:.12f}" for v in (val, x, y)))
        # Check the derivative by differencing independent minimizations.
        h = D("1e-11")
        for i, z in enumerate([x, y]):
            dx, dy = (h, D(0)) if i == 0 else (D(0), h)
            fd = (minimum(a+dx, b+dy)[0]-minimum(a-dx, b-dy)[0])/(2*h)
            assert abs(fd-(z.exp()-1)) < D("1e-21")
            print("Site", i+1, "marginal by central difference", f"{fd:.12f}")
        # Interchange source and rate at fixed background. The common
        # reservoir remains pinned. Do not equate time with energy.
        cross = []
        for i in [1, 2]:
            dx, dy = (D(0), h) if i == 1 else (h, D(0))
            cross.append((minimum(a+dx,b+dy)[i].exp() -
                          minimum(a-dx,b-dy)[i].exp())/(2*h))
        assert abs(cross[0]-cross[1]) < D("1e-21")
        A, B = 4+3*a*x.exp(), 4+3*b*y.exp()
        exact = -6*x.exp()*y.exp()/(A*B-4)
        assert abs(cross[0]-exact) < D("1e-21")
        print("Weighted cross derivatives", *(f"{v:.12f}" for v in cross))
        u, v = triangle(D("0.5"), a, b)
        pair = (-u.exp()/2, -v.exp()/2)
        assert abs(pair[0]-pair[1]) > D("0.01")
        print("Linear cross derivatives", *(f"{v:.12f}" for v in pair))
        assert minimum(D(0), D(0))[0] == 0
        # The leading correction to the linear field is quadratic.
        def remainder(s):
            _, x, y = minimum(s*a, s*b)
            r, t = triangle(D("0.5"), s*a, s*b)
            return max(abs(x-r), abs(y-t))
        ratio = remainder(D("1e-8"))/remainder(D("5e-9"))
        assert abs(ratio-4) < D("1e-5")
        print("Remainder ratio on halving small loads", f"{ratio:.8f}")


if __name__ == "__main__":
    check_linear()
    check_weighted()
    print("PASS. Internal model checks only.")
