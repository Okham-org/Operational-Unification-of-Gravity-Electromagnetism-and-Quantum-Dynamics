"""Independent finite calculations for the response and comparison chapters."""
from fractions import Fraction as F
from decimal import Decimal as D, localcontext


def pair(u, q, a, b):
    return u(q+a+b) - u(q+a) - u(q+b) + u(q)


def checks():
    # Normalized synthetic energies. Grid checks supplement the real proofs.
    def cubic(t):
        return t - t**2 / 4 + t**3 / 24

    def hidden(t):
        return t - t**2 / 4 + t**2 * (1-t)**2 / 16

    def linear(t):
        return t - t**2 / 4

    n = 16
    count = 0
    for i in range(n+1):
        for j in range(n-i+1):
            for k in range(n-i-j+1):
                q, a, b = [F(x, n) for x in (i, j, k)]
                assert pair(linear, q, a, b) == -a*b/2
                assert pair(cubic, q, a, b) - pair(cubic, F(0), a, b) == q*a*b/4
                d = pair(hidden, q, a, b) - pair(hidden, F(0), a, b)
                assert d == 3*q*a*b*(q+a+b-1)/4
                if i+j+k == n:
                    assert d == 0
                count += 1
    t = F(1, 4)
    assert pair(hidden, t,t,t)-pair(hidden,F(0),t,t) == -F(3,1024)
    print(f"PASS {count} local load triples for each of three profiles")

    # An independent numerical solve at equal increments. Exact inequalities
    # are proved in ExponentialSite and ExponentialInteraction.
    with localcontext() as ctx:
        ctx.prec = 60
        h = D(4)/3*(D(4)/3).ln()
        def rate(q):
            lo, hi = D(0), D(1)
            for _ in range(175):
                mid = (lo+hi)/2
                if mid.ln()+q*mid < 0:
                    lo = mid
                else:
                    hi = mid
            return (lo+hi)/2
        def energy(q):
            x = q*rate(q)
            return x+x*x/2
        assert abs(rate(h)-D("0.75")) < D("1e-49")
        assert rate(2*h) > D(9)/16
        diff = pair(energy,h,h,h)-pair(energy,D(0),h,h)
        assert diff > 0
        print(f"Exponential site: N(2h) = {rate(2*h):.12f}, D(0,h) = {diff:.12f}")

    # Conditional conductor-389 enclosure. The reported intervals are inputs.
    def reg(a, c, d):
        return a*c-(a+c-d)**2/4
    lo = reg(F(324,1000), F(468,1000), F(677,1000))
    hi = reg(F(36,100), F(52,100), F(74,100))
    assert lo == F(14832575,10**8) and hi == F(1823,10**4)
    bench = F(667430,10**16)*10**9/299792458**4
    assert F(8262,10**39) < bench < F(8263,10**39)
    print(f"PASS regulator endpoints and illustrative compactness step {float(bench):.6g}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Disable Python optimization to run the checks.")
    checks()
