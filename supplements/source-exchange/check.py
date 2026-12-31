"""Synthetic, dimensionless controls. No fitted or measured data."""
from math import sqrt, pi, isclose
from fractions import Fraction as Q


def check(value, target):
    if not isclose(value, target, rel_tol=2e-12, abs_tol=2e-12):
        raise ArithmeticError((value, target))


def radiation():
    # A non-axial rational unit vector and the 12 rotated covectors.
    n = Q(2, 3), Q(2, 3), Q(-1, 3)
    turns = [n[i:] + n[:i] for i in range(3)]
    signs = ((1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1))
    rays = [(1,)+(a*i,b*j,c*k) for a,b,c in turns for i,j,k in signs]
    for i in range(4):
        for j in range(4):
            observed = sum(w[i]*w[j] for w in rays)
            if observed != ((12 if i == 0 else 4) if i == j else 0):
                raise ArithmeticError("rotation average")
    print("12 rays, density 12, exact second moment diag(12,4,4,4)")
    # Response H(T) = p*T00 + a*|T0i|^2/T00 with p=a=1.
    def response(energy, current):
        return energy + current**2 / energy
    check(response(12,0)/12, 1)
    check(response(2,2)/2, 2)
    gap = response(2,2) + response(2,-2) - response(4,0)
    check(gap, 4)
    print(f"Nonadditive response, isotropic slope 1, beam slope 2, opposite-pair gap {gap:.0f}")


def spacing(z):
    return 1/(sqrt((1-z)/(1-2*z))-1)


def invert(s):
    u = (1 + 1/s)**(-2)
    return (1-u)/(2-u)


def pulse(k, efficiency, T=128.0):
    # k is the receiver coupling. The field scale p=1 is a fixed input.
    mu, R, A, p, sent = 1., 8., 10., 1., 1.
    E = efficiency*sent
    final = mu + k*E
    if not 25*final < 12*R:
        raise ArithmeticError("inadmissible")
    def lapse(m):
        return sqrt(1-2*m/R)
    n1, n2 = lapse(mu), lapse(final)
    cap = n2**2*(1-n1)*(5*n2-1)/2
    if 3*k*E/(2*T) > cap:
        raise ArithmeticError("duration")
    defect, smallest = 0., 1.
    for i in range(-1, 1002):
        u = max(0, min(1, i/1000))
        m = mu + k*E*(3*u**2-2*u**3)
        L = 6*E*u*(1-u)/T
        w = k*L
        N = lapse(m)
        geom = (2*w/R**2)/(8*pi*N**2)
        dust = L/(4*pi*R**2*N**2)
        check(geom,k*dust)
        check((w/(4*pi*k*R**2*N))/N,dust)
        # Compare with the response calibrated independently on the field side.
        defect = max(defect,abs(geom-p*dust))
        density = (1-N)/(4*pi*k*R)
        stress = ((1-N)**2/(4*N) + w/(2*N**3))/(4*pi*k*R)
        smallest = min(smallest,density-abs(stress))
    if smallest <= 0 or ((defect < 1e-14) != (k == p)):
        raise ArithmeticError("local test")
    s1, s2 = spacing(mu/A), spacing(final/A)
    delta = A*(invert(s2)-invert(s1))
    check(delta/E,k)
    check(delta/sent,k*efficiency)
    def cost(q):
        return q-k*q*q/(2*R)
    a, b = 0.1, 0.2
    pair = -R*(cost(a+b)-cost(a)-cost(b)+cost(0))/(a*b)
    check(pair,k)
    print(f"{k:4.1f} {efficiency:4.1f} {pair:6.3f} {delta/sent:9.3f} {delta/E:8.3f} "
          f"{s2:10.6f} {defect:11.4e} {smallest:11.4e}")
    return s2


if __name__ == "__main__":
    radiation()
    print("Synthetic pulse, 1001 points on [0,T] and two exterior points, T=128")
    print("   k  eta   pair  clk/sent clk/recv    spacing  max|H-px|  min(s-|P|)")
    ideal = pulse(1, 1)
    mismatch = pulse(2, 1)
    hidden = pulse(2, 0.5)
    check(ideal,hidden)
    if isclose(mismatch, ideal):
        raise ArithmeticError("unresolved mismatch")
    print("Identical clock scans can conceal different pair responses. PASS")
