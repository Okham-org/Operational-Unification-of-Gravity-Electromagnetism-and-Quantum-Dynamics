"""Independent check of PhaseResponse via the complex spinor and local arctangent.
Python >= 3.10, standard library. All calculations up to display are exact.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial, isqrt

DEG = 5
SIGNS = tuple(product((1, -1), repeat=2))


def mul(u, v, n):
    """Coefficient of t**n in an ordinary (not factorial-scaled) product."""
    return sum(u[i] * v[n-i] for i in range(n+1))


def flow(Q, L, m, g, kappa, a, s):
    """Generate s*Theta(a*t) directly from the scaled spinor (A+iB,C+iD)/sqrt(2)."""
    state = [[F(v)] for v in (1, 0, 0, Q, 1, L, 1, 0, 0, 1)]
    x, y, p, q, r, vel, A, B, C, D = state
    for n in range(DEG+1):
        def at(u, v):
            return mul(u, v, n)

        u = at(A, C) + at(B, D)
        v = at(A, D) - at(B, C)
        z = (at(A, A) + at(B, B) - at(C, C) - at(D, D)) / 2
        # Coefficient by coefficient, check spinor normalization and angular charge.
        assert at(A, A) + at(B, B) + at(C, C) + at(D, D) == 2*(n == 0)
        assert at(x, q) - at(y, p) + z/2 == Q*(n == 0)
        if n == DEG:
            break
        # Schrodinger equation on amplitudes, directly in the observation variable.
        rhs = (p[n], q[n], -9*x[n]-g*u, -9*y[n]-g*v, vel[n], 2*kappa*m*z,
               m*at(r,B) + g*(at(x,D)-at(y,C)),
               -m*at(r,A) - g*(at(x,C)+at(y,D)),
               -m*at(r,D) + g*(at(x,B)+at(y,A)),
               m*at(r,C) - g*(at(x,A)-at(y,B)))
        for series, value in zip(state, rhs, strict=True):
            series.append(a*value/(n+1))

    # Near x=1,y=0 the continuous phase is arctan(y/x). Compute via series
    # division and multiplication, independently of the angular velocity formula.
    w = []
    for n in range(DEG+1):
        w.append((y[n]-sum(x[i]*w[n-i] for i in range(1, n+1)))/x[0])
    assert w[0] == 0
    square = [mul(w,w,n) for n in range(DEG+1)]
    cube = [mul(w,square,n) for n in range(DEG+1)]
    return tuple(s*factorial(n)*(w[n] - cube[n]/3 + mul(square,cube,n)/5)
                 for n in range(1, DEG+1))


def prediction(Q, L, m, g, a, s):
    """Independent target copied from PhaseResponse.lean only for comparison."""
    jets = (Q, -g, 2*Q*(9-Q**2),
            g*(4*m**2-8*m*Q+4*g**2+12*Q**2-45),
            g*m*(12*m-10*Q)*L + 20*m*g**2-30*g**2*Q
            + 72*Q*(Q**2-9)+24*Q*(Q**2-9)**2)
    return tuple(s*a**n*d for n,d in enumerate(jets, start=1))


def four(Q, L, m, g, a, s):
    Q, L, m, g, a, s = map(F, (Q, L, m, g, a, s))
    assert Q > F(1,2) and L > 0 and a > 0 and s > 0
    kappa = L**2/(2*(9+Q**2))
    results = {}
    for i, j in SIGNS:
        obs = flow(i*Q, j*L, m, g, kappa, a, s)
        assert obs == prediction(i*Q, j*L, m, g, a, s)
        results[i,j] = obs
    return results


def invert(records):
    """Only labelled derivatives are given. Return rational combinations."""
    pp, pn, np, nn = [records[sign] for sign in SIGNS]
    j, ell, n = pp[:3]
    C = np[3]-pp[3]
    bp = pp[4]-pn[4]
    bm = np[4]-nn[4]
    if j <= 0 or ell == 0 or C == 0 or bm == bp:
        raise ValueError("degenerate contrasts")
    M = F(5,6)*(bm+bp)/(bm-bp)
    if M == 0:
        raise ValueError("degenerate M")
    P = -C/(16*ell*M)
    A = (n/(2*j)+P)/9
    V = 2*(bm-bp)/(5*C)
    if min(P, A, V) <= 0:
        raise ValueError("inconsistent signs")
    return M, P, A, V, V**2/(2*(9*A+P))


def root(u):
    v = F(isqrt(u.numerator), isqrt(u.denominator))
    assert v*v == u
    return v


def recover(records):
    M, P, A, V, kappa = invert(records)
    j, ell = records[1,1][:2]
    a, s = root(A), j/root(P)
    Q, L = root(P)/a, V/a
    return Q, L, M*Q, -ell/(s*A), a, s, kappa


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    example = (F(1), F(1), F(1,2), F(1), F(2), F(3,2))
    records = four(*example)
    print("q l   d1 d2 d3 d4 d5")
    for signs, vals in records.items():
        print(*signs, *vals)
    print("Recovered Q L m g a s kappa:", *recover(records))
    cases = 0
    for raw in product((F(3,5), 1, 3, F(17,4)), (1, F(8,9)),
                       (F(1,2), F(5,6), F(-7,5)), (1, F(-2,7)),
                       (F(2), F(7,8)), (F(3,2), F(11,13))):
        args = tuple(map(F,raw))
        Q,L = args[:2]
        assert recover(four(*args)) == args + (L**2/(2*(9+Q**2)),)
        cases += 1
    print(f"{cases} exact inversions, {4*cases} trajectories, {20*cases} derivatives.")
    for m, g in [(0,1),(1,0)]:
        r = four(3,1,m,g,2,1)
        assert r == four(3,2,m if g else 2,g,2,1)
        try:
            recover(r)
        except ValueError:
            pass
        else:
            raise AssertionError("an unidentifiable case was accepted")
    print("Matched degenerate jets for g=0 or m=0. Both inversions refused.")
    print("Rounded to six decimals. g, inferred kappa, relative error")
    for h in (1,100,10000,100000,1000000,10000000):
        Q,L,m,g,a,s = F(7,5), F(8,9), F(5,7), F(1,h), F(9,10), F(7,6)
        kappa = L**2/(2*(9+Q**2))
        r = four(Q,L,m,g,a,s)
        assert recover(r) == (Q,L,m,g,a,s,kappa)
        rounded = {key: tuple(round(x,6) for x in vals) for key, vals in r.items()}
        try:
            estimate = invert(rounded)[4]
        except ValueError as err:
            print(g,err)
            assert h == 10000000
        else:
            error = abs(estimate/kappa-1)
            print(g, f"{float(estimate):.10g}", f"{float(error):.5g}")
            if h == 1:
                assert error < F(1,10000)
            if h == 1000000:
                assert error > F(1,10000)
    print("PASS. Synthetic data only.")


if __name__ == "__main__":
    check()
