"""Numerical controls for a square direction and a height, using Python 3.

For s = sigma + i t and sigma > 0, encode n^(-s) as a point on the
side of [-1,1]^2 x [0,1]. Decode the direction with the Euclidean norm.
The sign in eta is separate. All coordinates are binary64 before optional
rounding to a spatial grid. No zero search or physical data are involved.
"""
from cmath import rect
from math import fsum, log, pi

try:
    import mpmath as mp
except ImportError:
    mp = None


def square(z):
    return z / max(abs(z.real), abs(z.imag))


def encode(n, s):
    if n < 1 or s.real <= 0:
        raise ValueError("Require n >= 1 and positive real part")
    return square(rect(1, -s.imag * log(n))), n**(-s.real)


def decode(u, h):
    return h * (u / abs(u))


def combine(first, second):
    u, h = first
    v, k = second
    return square(u*v), h*k


def sum_complex(terms):
    terms = list(terms)
    return complex(fsum(z.real for z in terms), fsum(z.imag for z in terms))


def divisor(s):
    d = 1 - 2**(1-s)
    if abs(d) < 1e-9:
        raise ValueError("Singular or ill-conditioned eta-to-zeta conversion")
    return d


def reference(s, n=96):
    """Independent zeta benchmark. Euler-Maclaurin is a floating estimate."""
    if mp is not None:
        with mp.workdps(55):
            return complex(mp.zeta(mp.mpc(s.real, s.imag)))
    # Six Bernoulli corrections to the nonalternating sum through n-1.
    z = sum_complex(k**(-s) for k in range(1, n))
    z += n**(1-s)/(s-1) + n**(-s)/2
    rising = s
    for j, c in enumerate((1/12, -1/720, 1/30240, -1/1209600,
                           1/47900160, -691/1307674368000)):
        z += c * rising * n**(-s-2*j-1)
        rising *= (s+2*j+1)*(s+2*j+2)
    return z


def eta_tail_bound(s, n):
    """Lean even_tail_tighter, evaluated here with floating point."""
    assert n >= 2 and n % 2 == 0
    return abs(s)/(2*s.real)*(n-1)**(-s.real)


def nested():
    """Compute (eta_64(s) + A) * (B + C) without intermediate readout."""
    s = 0.5 + 3j
    a, b, c = rect(2., 0.3), rect(0.7, -0.5), rect(1.2, 0.8)
    def port(z):
        return square(z), abs(z)
    bank = []
    for i in range(1, 65):
        u, h = encode(i, s)
        bank.append((u, h if i % 2 else -h))
    left, right = bank + [port(a)], [port(b), port(c)]
    result = sum_complex(decode(*combine(p, q)) for p in left for q in right)
    direct = sum_complex((-1)**(n-1) * n**(-s) for n in range(1, 65))
    diff = abs(result - (direct+a)*(b+c))
    assert diff < 1e-12
    print(f"Nested product, 130 arms, final discrepancy {diff:.3g}")


def check(s, sizes=(64, 1024, 16384)):
    d = divisor(s)
    ref = reference(s)
    if mp is None:
        assert abs(ref - reference(s, 192)) < 1e-12
    if s == 2:
        assert abs(ref - pi*pi/6) < 1e-14
    terms, direct = [], []
    worst_step = 0.
    two = encode(2, s)
    for k in range(1, max(sizes)+1):
        p = encode(k, s)
        u, h = p
        assert max(abs(u.real), abs(u.imag)) == 1 and 0 < h <= 1
        v, j = combine(p, two)
        a, b = encode(2*k, s)
        worst_step = max(worst_step, abs(v-a), abs(j-b))
        sign = 1 if k % 2 else -1
        terms.append(sign*decode(u, h))
        direct.append(sign*k**(-s))
        if k in sizes:
            value = sum_complex(terms)
            discrepancy = abs(value - sum_complex(direct))
            error = abs(value/d - ref)
            limit = eta_tail_bound(s, k) / abs(d)
            assert discrepancy < 1e-12 and error <= limit + 1e-12
            print(f"{s!s:>10} {k:6d} {discrepancy:10.3g} {error:11.4g} {limit:11.4g}")
    assert worst_step < 1e-12
    return worst_step


def spatial(s, bits, n=4096):
    """Round each coordinate to a multiple of 2^-bits with ties to even."""
    scale = 2**bits
    def grid(x):
        return round(x*scale)/scale
    original, direction, height, both = [], [], [], []
    erased = 0
    for k in range(1, n+1):
        u, h = encode(k, s)
        v, j = complex(grid(u.real), grid(u.imag)), grid(h)
        erased += j == 0
        # The clipped square face coordinate is always exactly +/-1.
        # Both norms are >=1. Squaring gives |u/|u|-v/|v|| <= |u-v|.
        assert abs(decode(u, 1)-decode(v, 1)) <= 0.5/scale + 1e-15
        sign = 1 if k % 2 else -1
        for seq, point, level in ((original,u,h), (direction,v,h),
                                  (height,u,j), (both,v,j)):
            seq.append(sign*decode(point, level))
    base = sum_complex(original)
    errors = [abs(sum_complex(seq)-base) for seq in (direction, height, both)]
    print(f"{s!s:>10} {bits:4d}", *(f"{e:11.4g}" for e in errors), f"{erased:6d}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    nested()
    for excluded in (1, 1+2j*pi/log(2)):
        try:
            divisor(excluded)
        except ValueError:
            continue
        raise AssertionError("Unsafe conversion")
    print("Zeta benchmark:", "mpmath" if mp else "Euler-Maclaurin, 96 and 192")
    print("         s      N  eta-diff   zeta-err  tail-bound")
    worst = max(check(s) for s in (2, 2+3j, 0.5+3j, 0.5+10j))
    print(f"Maximum n to 2n point discrepancy: {worst:.3g}")
    print("Extra absolute error relative to unrounded eta_N at N=4096")
    print("         s bits   direction      height        both erased")
    for s in (0.5+3j, 2+3j):
        for bits in (8, 12, 16):
            spatial(s, bits)
