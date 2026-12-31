"""Independent exact check of the four phase records with free frequency.
Python >= 3.10, standard library. Fractions until final display.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial, isqrt
from typing import NamedTuple

SIGNS = tuple(product((1, -1), repeat=2))


class Model(NamedTuple):
    Q: F
    L: F
    m: F
    g: F
    K: F   # squared frequency
    d: F   # coupling acting on the field
    kappa: F
    a: F   # scale of the argument
    s: F   # scale of the phase


def prepare(Q, L, m, g, K, d, a, s):
    Q, L, m, g, K, d, a, s = map(F, (Q, L, m, g, K, d, a, s))
    assert min(Q, L, g, K, d, a, s) > 0 and m != 0
    assert Q > d/(2*g)
    return Model(Q, L, m, g, K, d, L*L*d/(2*g*(K+Q*Q)), a, s)


def rescale(model, b):
    Q, L, m, g, K, d, kappa, a, s = model
    assert b > 0 and b != 1
    alt = prepare(b*Q, b*L, b*m, b*g, b*b*K, b*b*d, a/b, s)
    assert alt.kappa == b*kappa != kappa
    return alt


def mul(x, y, n):
    """Ordinary polynomial multiplication at degree n."""
    return sum(x[i]*y[n-i] for i in range(n+1))


def spinor_series(model, signs, degree):
    """Solve the ODE in instrument time. The spinor is (A+iB,C+iD)/sqrt(2)."""
    Q, L, m, g, K, d, kappa, a, s = model
    Q, L = signs[0]*Q, signs[1]*L
    state = [[F(value)] for value in (1, 0, 0, Q, 1, L, 1, 0, 0, 1)]
    x, y, p, q, r, vel, A, B, C, D = state
    u, v, z = [], [], []
    for n in range(degree+1):
        def at(X, Y):
            return mul(X, Y, n)

        u.append(at(A,C) + at(B,D))
        v.append(at(A,D) - at(B,C))
        z.append((at(A,A)+at(B,B)-at(C,C)-at(D,D))/2)

        # Check three invariants coefficient by coefficient.
        assert at(A,A)+at(B,B)+at(C,C)+at(D,D) == 2*(n == 0)
        assert at(x,q)-at(y,p)+d*z[n]/(2*g) == Q*(n == 0)
        field = (at(p,p)+at(q,q)+K*(at(x,x)+at(y,y)))/2
        energy = (g/d)*field + m*at(r,z) + g*(at(x,u)+at(y,v))
        assert at(vel,vel) == 4*kappa*energy
        if n == degree:
            break

        # No formula for a phase derivative enters the evolution.
        rhs = (p[n], q[n], -K*x[n]-d*u[n], -K*y[n]-d*v[n], vel[n], 2*kappa*m*z[n],
               m*at(r,B) + g*(at(x,D)-at(y,C)),
               -m*at(r,A) - g*(at(x,C)+at(y,D)),
               -m*at(r,D) + g*(at(x,B)+at(y,A)),
               m*at(r,C) - g*(at(x,A)-at(y,B)))
        for series, value in zip(state, rhs, strict=True):
            series.append(a*value/(n+1))

    # Unwrapped phase at the initial event via arctan(y/x), with x(0)=1.
    w = []
    for n in range(degree+1):
        w.append(y[n]-sum(x[i]*w[n-i] for i in range(1, n+1)))
    assert not w[0] and x[0] == 1
    seq = range(degree+1)
    square = [mul(w,w,n) for n in seq]
    power = w[:]
    angle = [F(0)]*(degree+1)
    for k in range(1, degree+1, 2):
        for n in range(k, degree+1):
            angle[n] += (-1)**(k//2)*power[n]/k
        if k+2 <= degree:
            power = [mul(power,square,n) for n in seq]
    return tuple(s*factorial(n)*angle[n] for n in range(1, degree+1))


def formula(model, signs):
    """Proposed target, used only after the independent spinor calculation."""
    Q, L, m, g, K, d, _, a, s = model
    Q, L = signs[0]*Q, signs[1]*L
    u = Q*Q-K
    raw = (Q, -d, -2*Q*u,
           d*(4*m*m-8*m*Q+4*g*g+12*Q*Q-5*K),
           d*m*(12*m-10*Q)*L + 20*m*d*d-30*Q*d*d+8*K*Q*u+24*Q*u*u)
    return tuple(s*a**n*r for n,r in enumerate(raw,1))


def observe(model, degree=5):
    assert degree >= 5
    readings = {}
    for signs in SIGNS:
        readings[signs] = spinor_series(model,signs,degree)
        assert readings[signs][:5] == formula(model,signs)
    return readings


class Data(NamedTuple):
    M: F      # m/Q
    P: F      # (aQ)^2
    W: F      # a^2 K
    V: F      # aL
    T2: F     # (ag)^2
    D2: F     # (a^2 d)^2
    s2: F     # s^2
    H: F      # kappa g/d


def invert(readings):
    """No model inputs, only the four labelled records. No g=d assumption."""
    pp, pn, np, nn = [readings[key] for key in SIGNS]
    j, ell, n = pp[:3]
    C = np[3]-pp[3]
    bp = pp[4]-pn[4]
    bm = np[4]-nn[4]
    if j <= 0 or ell >= 0 or C == 0 or bm == bp or bm == -bp:
        raise ValueError("degenerate contrasts")
    M = F(5,6)*(bm+bp)/(bm-bp)
    P = -C/(16*ell*M)
    W = n/(2*j)+P
    V = 2*(bm-bp)/(5*C)
    if min(P,W,V) <= 0:
        raise ValueError("invalid P,W,V")
    T2 = ((pp[3]+np[3])/(-2*ell)-4*M*M*P-12*P+5*W)/4
    if T2 <= 0:
        raise ValueError("nonpositive (ag)^2")
    s2 = j*j/P
    D2 = ell*ell/s2
    return Data(M,P,W,V,T2,D2,s2,V*V/(2*(W+P)))


def root(u):
    v = F(isqrt(u.numerator), isqrt(u.denominator))
    assert v*v == u
    return v


def representative(data):
    """Impose d=g only at this stage. Exact roots for synthetic rational cases."""
    M, P, W, V, T2, D2, s2, H = data
    a = root(D2/T2)
    Q, L, g = root(P)/a, V/a, root(T2)/a
    return Model(Q, L, M*Q, g, W/(a*a), g, H, a, root(s2))


def compare(model, obs):
    Q, L, m, g, K, d, kappa, a, s = model
    data = invert(obs)
    assert data == Data(m/Q, (a*Q)**2, a*a*K, a*L, (a*g)**2, (a*a*d)**2,
                        s*s, kappa*g/d)
    assert data.H*root(data.D2/data.T2) == a*kappa
    canonical = representative(data)
    if d == g:
        assert canonical == model
    else:
        assert canonical == rescale(model,g/d)


def rounding_demo():
    print("Fixed six decimal places, per derivative, before contrasts.")
    print("K  g=d    rel. error K    rel. error kappa    rel. error (ag)^2")
    for K, g in [(9,F(1)), (9,F(1,10)), (9,F(1,100)), (9,F(1,1000)),
                 (9,F(1,10000)), (9,F(1,10000000)), (F(1,10**6),F(1)), (10**6,F(1))]:
        model = prepare(F(7,5), F(8,9), F(5,7), g, K, g, F(9,10), F(7,6))
        obs = observe(model)
        compare(model,obs)
        rounded = {key: tuple(round(x,6) for x in values) for key,values in obs.items()}
        try:
            estimate = invert(rounded)
        except ValueError as err:
            print(K, g, err)
            continue
        inferred_K = estimate.W * estimate.T2 / estimate.D2
        errors = [abs(inferred_K/model.K-1), abs(estimate.H/model.kappa-1),
                  abs(estimate.T2/(model.a*g)**2-1)]
        print(K, g, *(f"{float(e):.5g}" for e in errors))


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    count = 0
    for K, Q, m, g, (a,s) in product((F(1,10**6), F(9,4), 9, 10**6),
             (1,F(3,2),F(17,9)), (F(5,6), F(-7,5)), (1,F(2,7)),
             ((1,1), (F(7,8), F(11,13)))):
        model = prepare(Q,F(8,9),m,g,K,g,a,s)
        compare(model,observe(model))
        count += 1
    print(count, "exact inversions with d=g,", 4*count, "trajectories,", 20*count, "derivatives.")

    degree, pairs = 11, 0
    for K, ratio, b in product((F(1,10**6),9,10**6), (F(1),F(4,3)), (F(2),F(5,7))):
        base = prepare(F(7,5),F(8,9),F(5,7),F(3,5),K,F(3,5)*ratio,F(9,10),F(7,6))
        alt = rescale(base,b)
        assert alt.d != alt.g
        first, second = observe(base,degree), observe(alt,degree)
        compare(base,first)
        compare(alt,second)
        assert first == second and base.kappa != alt.kappa
        pairs += 1
    print(pairs, "rescaled pairs, 4 signs each, all", pairs*4*degree,
          "paired derivatives identical through order", degree)

    sample = prepare(1,1,F(1,2),1,9,1,2,F(3,2))
    twin = rescale(sample,F(2))
    print("Two models with identical records:", sample, twin, sep="\n")
    obs = observe(sample,degree)
    assert obs == observe(twin,degree)
    print("Invariants:",invert(obs))
    rounding_demo()
    print("PASS. Synthetic rational Taylor series only.")


if __name__ == "__main__":
    main()
