"""Synthetic tests for a real two-level control and phase sampling.
No measured phase, coupling or length is used. Python standard library only.
"""
import cmath
from fractions import Fraction as F
import math


def principal(x):
    return x - math.floor(x + F(1, 2))


def points(n, m, errors):
    return [principal(-F(n*j, m) + errors[j]) for j in range(m + 1)]


def inferred(y):
    turns = -sum(principal(b-a) for a, b in zip(y, y[1:]))
    return turns, round(turns)


def rhs(t, w, s):
    # Hermitian H - tr(H)(Id-P), with P the projector of the prescribed ray.
    a = 2*math.pi*s
    b = 2*math.pi*(s-1)
    v = (math.sqrt(1-s), math.sqrt(s)*cmath.exp(2j*math.pi*t))
    dot = sum(z.conjugate()*u for z, u in zip(v, w))
    return tuple(-1j*(h*u-(a+b)*(u-z*dot)) for h,u,z in zip((a,b),w,v))


def integrate(s, steps):
    dt = 1.0/steps
    w = reference = (math.sqrt(1-s), math.sqrt(s))
    for j in range(steps):
        t = j*dt
        def add(f, scale):
            return tuple(z + scale*dz for z,dz in zip(w,f))
        k1 = rhs(t,w,s)
        k2 = rhs(t+dt/2,add(k1,dt/2),s)
        k3 = rhs(t+dt/2,add(k2,dt/2),s)
        k4 = rhs(t+dt,add(k3,dt),s)
        w = add(tuple(a+2*b+2*c+d for a,b,c,d in zip(k1,k2,k3,k4)),dt/6)
    return sum(a*b for a,b in zip(reference,w))


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    m, cap, eta = 20, 8, F(1,50)
    assert F(cap,m)+2*eta < F(1,2)
    # Includes different endpoint errors. No stochastic model.
    tests = 0
    for n in range(1,cap+1):
        for j in range(m+1):
            errors = [(-eta if i<j else eta) for i in range(m+1)]
            y = points(n,m,errors)
            total, decoded = inferred(y)
            assert abs(total-n) <= 2*eta and decoded == n
            assert y == points(n+m,m,errors)
            tests += 1
    print(tests, "bounded-error scans passed. Counts 4 and 24 agree on the grid.")
    # Reconstruct a synthetic parameter set from the spin response.
    phase_samples = [integrate(j/m,256) for j in range(m+1)]
    err = max(abs(z-cmath.exp(-2j*math.pi*j/m)) for j,z in enumerate(phase_samples))
    assert err < 1e-8
    print("Maximum complex overlap error (RK4, 256 steps):", format(err,'.3g'))
    y = [cmath.phase(z**4)/(2*math.pi) for z in phase_samples]
    _, N = inferred(y)
    assert N == 4
    cell, chi, B, c, h = F(8), F(1,20), F(36), F(3), F(3)
    area = cell/N
    I2 = 2*B*h/(c**3*area)
    assert I2 == 4
    I = F(math.isqrt(I2.numerator),math.isqrt(I2.denominator))
    assert c**2*chi/I == F(9,40)
    print("Single-preparation example from collective phase: N=4, I=2, 8*pi*G=9/40.")
    print("The collective fourth power is simulated, not a physical observation.")


if __name__ == '__main__':
    main()
