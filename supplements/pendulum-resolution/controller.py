"""Adaptive arm resolution. Python 3 standard library only.

A sensor returns the snapped height, decoded unsigned term and (for n=2)
the snapped unwrapped phase. Only the simulator knows the input exponent.
All decisions in the real-integer examples use exact rational arithmetic.
The optional complex examples illustrate the same rule with binary64.
"""
from fractions import Fraction as Q
from heapq import heappop, heappush
from math import floor, fsum, log
from cmath import rect
from typing import NamedTuple


class Reading(NamedTuple):
    height: object
    term: object
    phase: object


class Result(NamedTuple):
    arms: int
    bits: int
    value: object
    radius: object
    tail: object
    grid: object
    ratio: object

    @property
    def cost(self):
        return self.arms * (self.bits + 1)


def snapped(x, b):
    """Round ties upwards, as in Grid.lean. Preserve rational inputs."""
    m = 1 << b
    if isinstance(x, (int, Q)):
        return Q(floor(m*x + Q(1, 2)), m)
    return floor(m*x + .5)/m


def real_sensor(power):
    if not isinstance(power, int) or power < 1:
        raise ValueError("This simulator takes positive integral exponents")

    def read(n, b):
        h = snapped(Q(1, n**power), b)
        return Reading(h, h, Q(0))
    return read


def complex_sensor(s):
    def read(n, b):
        phase = -s.imag * log(n)
        z = rect(1, phase)
        u = z / max(abs(z.real), abs(z.imag))
        w = complex(snapped(u.real, b), snapped(u.imag, b))
        h = snapped(n**(-s.real), b)
        return Reading(h, h * w / abs(w), snapped(phase, b) if n == 2 else None)
    return read


def trial(read, m, b, eps, *, skip=True):
    """FinitePilot.Pass. No unrounded reference, target exponent or zeta input."""
    q = Q(1, 1 << b)
    second = read(2, b)
    H, P = second.height + q/2, abs(second.phase) + q/2
    v, delta = 1-2*second.term, 2*q
    margin = abs(v) - delta
    if H >= 1 or margin <= 0:
        return None
    L = read(m-1, b).height + q/2
    tail = (1 + P/(1-H)) * L / 2
    grid = m*q
    if skip and tail + grid > eps * margin:
        return None
    y = sum(read(n, b).term * (1 if n % 2 else -1) for n in range(1, m+1))
    value = y / v
    ratio = delta * abs(value)
    radius = (tail + grid + ratio) / margin
    return Result(m, b, value, radius, tail/margin, grid/margin, ratio/margin)


def choose(read, eps, max_arms=1 << 16, max_bits=48, trace=None):
    """Visit candidates by final cost. A pilot at depth r screens whole rows.
    Caps are resource limits. Exhaustion returns None, never a false success.
    """
    if eps <= 0 or max_arms < 2 or max_bits < 0:
        raise ValueError("Require positive tolerance and a valid resource budget")
    r = 0
    while r < max_bits and Q(1, 1 << r) > eps/8:
        r += 1
    step = Q(1, 1 << r)
    dmax = abs(1 - 2*read(2, r).term) + 2*step
    # b=-1 opens a new arm count at its cheapest possible cost.
    queue = [(2, 2, -1)]
    while queue:
        _, m, b = heappop(queue)
        if b == -1:
            if 2*m <= max_arms:
                heappush(queue, (2*m, 2*m, -1))
            low = read(m-1, r).height - step/2
            remaining = eps*dmax - low/2
            if remaining <= 0:
                if trace is not None:
                    trace.append((m, 'excluded by tail'))
                continue
            b = 0
            while b <= max_bits and Q(m, 1 << b) > remaining:
                b += 1
        else:
            result = trial(read, m, b, eps)
            if trace is not None:
                trace.append((m, b, result.radius if result else None))
            if result and result.radius <= eps:
                return result
            b += 1
        if b <= max_bits:
            heappush(queue, (m*(b+1), m, b))
    return None


def exhaustive(read, eps, max_arms, max_bits):
    """Independent enumeration with no screening, early rejection or heap."""
    results = []
    m = 2
    while m <= max_arms:
        for b in range(max_bits+1):
            result = trial(read, m, b, eps, skip=False)
            if result and result.radius <= eps:
                results.append(result)
        m *= 2
    return min(results, default=None, key=lambda a: (a.cost, a.arms))

def reference_interval(power, n=20000, unit=10**20):
    """Independent integral-test enclosure for the nonalternating real series.
    Floor each partial term in units of 1/unit, then include all rounding losses.
    """
    assert power > 1
    total = sum(unit // (i**power) for i in range(1, n+1))
    lo = Q(total, unit) + Q(1, (power-1)*(n+1)**(power-1))
    hi = Q(total+n, unit) + Q(1, (power-1)*n**(power-1))
    return lo, hi


def floating_reference(s, n=96):
    """Nonalternating Euler-Maclaurin comparison as in the v0.30 controls."""
    terms = [k**(-s) for k in range(1, n)]
    z = complex(fsum(t.real for t in terms), fsum(t.imag for t in terms))
    z += n**(1-s)/(s-1) + n**(-s)/2
    rising = s
    for j, c in enumerate((1/12, -1/720, 1/30240, -1/1209600,
                           1/47900160, -691/1307674368000)):
        z += c * rising * n**(-s-2*j-1)
        rising *= (s+2*j+1)*(s+2*j+2)
    return z


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert snapped(Q(-3,4), 1) == Q(-1,2) and snapped(Q(3,4), 1) == 1
    cases = 0
    for p in (1, 2, 3, 4):
        for e in (Q(1,2), Q(1,10), Q(1,100), Q(1,1000), Q(1,10000)):
            a = choose(real_sensor(p), e, 64, 18)
            assert a == exhaustive(real_sensor(p), e, 64, 18)
            cases += 1
    assert choose(real_sensor(1), Q(1,100)) is None
    assert choose(real_sensor(2), Q(1,10000), max_bits=12) is None
    assert choose(real_sensor(2), Q(1,10000), max_arms=32) is None
    print(f"PASS {cases} exhaustive comparisons, ties and three refusals")
    # At, below and above exact certificate thresholds, independently of
    # whether the rounded estimates happen to be close to the true value.
    boundaries = 0
    for p in (2, 3, 4):
        read = real_sensor(p)
        for m in (2, 4, 8, 16, 32):
            for b in (6, 10, 14):
                r = trial(read, m, b, Q(1), skip=False)
                assert r is not None
                for factor in (Q(9999,10000), Q(1), Q(10001,10000)):
                    e = r.radius*factor
                    assert choose(read,e,32,14) == exhaustive(read,e,32,14)
                    boundaries += 1
    print(f"PASS {boundaries} additional exhaustive comparisons near thresholds")
    for cap, pair in ((15,(32,15)), (24,(16,17))):
        a = choose(real_sensor(2), Q(1,200), 128, cap)
        assert a is not None and (a.arms, a.bits) == pair
        assert a == exhaustive(real_sensor(2), Q(1,200), 128, cap)
        print(f"eps=1/200, cap={cap}: {a.arms} arms, {a.bits} bits, cost={a.cost}")
    for b in (22,23):
        a = trial(real_sensor(2),128,b,Q(1,10000),skip=False)
        assert (a.radius <= Q(1,10000)) == (b == 23)
        print(f"128 terms, b={b}: tail={float(a.tail):.10g}, grid={float(a.grid):.10g}, "
              f"ratio={float(a.ratio):.10g}, total={float(a.radius):.10g}")
    print("Exact rational runs. Last column bounds error by a separate integral test.")
    print("p  eps    arms bits cost    value            certificate   check")
    for p in (2, 3, 4):
        for e in (Q(1,100), Q(1,10000), Q(1,1000000)):
            a = choose(real_sensor(p), e)
            assert a is not None
            assert isinstance(a.value, Q) and isinstance(a.radius, Q)
            assert a.tail + a.grid + a.ratio == a.radius <= e
            lo, hi = reference_interval(p)
            error = max(abs(a.value-lo), abs(a.value-hi))
            assert error <= a.radius
            print(f"{p}  {float(e):.0e}  {a.arms:4} {a.bits:3} {a.cost:6}  "
                  f"{float(a.value):.12f}   {float(a.radius):.6g}   {float(error):.6g}")
    print("Complex binary64 diagnostics only. Last column is a numerical difference.")
    for s, e in ((2+3j, 1e-4), (.5+3j, .05)):
        a = choose(complex_sensor(s), e)
        assert a is not None
        err = abs(a.value - floating_reference(s))
        assert err < a.radius <= e
        print(f"{s} {e:g}  {a.arms} arms, {a.bits} bits, {a.value:.9g}, "
              f"{a.radius:.8g}, {err:.6g}")
    print("PASS adaptive arm checks")


if __name__ == "__main__":
    main()
