# Adapted from the conductor-389 study v0.3, DOI 10.5281/zenodo.25727719.
# No BSD input. Assertions must stay enabled.
"""Fourier coefficients by elementary counts, reflected Mellin moment."""
from math import isqrt
from intervals import S, ONE, num, exp_pos, machin_pi

def prime_trace(p, invariants):
    a1, a2, a3, a4, a6 = invariants
    if p == 2:
        return p - sum(
            (y*y + a1*x*y + a3*y - x**3 - a2*x*x - a4*x - a6) % p == 0
            for x in range(p) for y in range(p)
        )
    quadratic_symbol = [-1] * p
    quadratic_symbol[0] = 0
    for k in range(1, (p+1)//2):
        quadratic_symbol[k*k % p] = 1
    return -sum(
        quadratic_symbol[((a1*x+a3)**2 + 4*(x**3+a2*x*x+a4*x+a6)) % p]
        for x in range(p)
    )


def fourier_coefficients(invariants, bad_primes, cutoff):
    coefficients = [0, 1]
    for n in range(2, cutoff + 1):
        prime = next((p for p in range(2, isqrt(n) + 1) if n % p == 0), n)
        if prime == n:
            coefficients.append(prime_trace(n, invariants))
            continue

        quotient = n // prime
        coefficient = coefficients[prime] * coefficients[quotient]
        if prime not in bad_primes and quotient % prime == 0:
            coefficient -= prime * coefficients[quotient // prime]
        coefficients.append(coefficient)
    return coefficients


def area(pi, rate, count):
    c=num(2)*pi*num(389).sqrt().inv()
    assert c.lo*7 > 2*S and exp_pos(num(29,4)).lo > 1400*S and rate % 4 == 0
    coeff=fourier_coefficients((0,1,1,-2,0),{389},count)
    assert coeff[2]==-2 and coeff[389]==1
    total=num(0)
    for j in range(1,29*rate//4+1):
        t=num(j,rate)
        et=exp_pos(t)
        q=exp_pos(c*et).inv()
        assert 4*q.hi < 3*S
        # The omitted tail is <= 2*(N+1)*q^(N+1)/(1-q)^2.
        bound=num(32*(count+1))
        v=num(0)
        for a in reversed(coeff[1:]):
            v=(v+num(a))*q
            bound=bound*q
        total=total+t*t*et*v.widen((bound*q).hi)
    trap=num(3200)*(exp_pos(pi*num(rate))-ONE).inv()
    tail=num(561600)*exp_pos(num(350)).inv()
    return c*total.div(rate).widen(trap.hi+tail.hi)



def analytic(rate, count):
    # J(h)=c^(-h) Gamma(1+h) L(1+h), J(0)=L(1). The coefficient
    # at degree two of J is c*M2. The independent central proof is needed
    # to identify it with the degree-two coefficient of L.
    v = area(machin_pi(), rate, count)
    assert v.lo > 0
    return v

if __name__ == "__main__":
    a = analytic(100,1024)
    print("A", a.lo, a.hi)
