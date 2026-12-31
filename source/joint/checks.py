"""Numerical controls in illustrative units. No measured fluxes or clock scans."""
from cmath import exp
from math import cos, isclose, pi, sqrt


def check(got, expected):
    if abs(got - expected) > 2e-10 * max(1.0, abs(expected)):
        raise ArithmeticError((got, expected))


def matter(f, g, length, eps):
    if f == 0 or f == g or length <= 0 or eps <= 0:
        raise ValueError("Degenerate strip record")
    return eps * abs(f)**4 / (length * abs(g - f))**2


def chi_from_history(f, df, ddf, u1, u2, z1, z2):
    y1, x2 = (df / f).imag, (ddf / f).real
    return (u2/u1 - z2/z1)**2 / (2 * (y1**2 - x2))


def strips():
    n = 0
    for amplitude in (0.25, 1, 7):
        for phase in (-2.23, 0.0, 0.27, 1.5):
            for pitch in (-7.15, -pi/2, -0.07, 0.15, pi/3, pi, 7.23):
                for length in (0.3, 1, 5):
                    p = amplitude * exp(1j*phase)
                    A = [p*exp(1j*j*pitch) for j in range(4)]
                    f, g, withheld = [length*(b-a) for a,b in zip(A, A[1:])]
                    check(matter(f, g, length, 1.3), 1.3*amplitude**2)
                    check(abs(f), abs(g))
                    check(g*g/f, withheld)
                    # Reject a changed third strip with the same norm.
                    if abs(g*g/f - 1j*withheld) < abs(f):
                        raise ArithmeticError("Withheld strip failed to discriminate")
                    check(matter(2*f, 2*g, length, 1.3), 4*1.3*amplitude**2)
                    n += 1
    for f, g in [(0,0), (1,1)]:
        try:
            matter(f, g, 1, 1)
        except ValueError:
            continue
        raise ArithmeticError("Blind record accepted")
    print(f"PASS {n} helical profiles, third-strip prediction, gain and blind controls")


def compactness(b, ratio):
    return b * (ratio**2 - 1) / (2*(b * ratio**2 - 1))


def static(c, A, B, omega, mu):
    ratio = sqrt((1-2*mu/B)/(1-2*mu/A))
    spacing = 2*pi / (omega*(ratio-1))
    for j in (0, 1):
        check(cos(omega*(ratio-1)*(j+0.5)*spacing/2), 0)
    return compactness(B/A, 1+2*pi/(omega*spacing))


def synthetic():
    # Extend the two illustrative rows in 0.23 §19.2.2 with hypothetical
    # quarter-turn strips. The signed spatial pitch is independent of scan time.
    c, hbar, eps, length = 3, 3, 1, 1
    f, g, third = -2+0j, -2j, 2+0j
    check(g*g/f, third)
    I = matter(f, g, length, eps)
    check(I, 2)
    for a, b in [(1,0), (0.4,2.1), (2,-0.5), (-1,3)]:
        # Apply the same retiming to all first and second derivatives.
        df, ddf = 1j*a*f, ((-9-1j)*a*a + 1j*b)*f
        chi = chi_from_history(f, df, ddf, -a, -a*a-b, 2*a, 2*b)
        check(chi, 1/20)
    Gflux = c*c*chi/(8*pi*I)
    check(8*pi*Gflux, 9/40)
    check(c*c*chi / (8*pi*matter(2*f,2*g,length,eps)), Gflux/4)
    for D, nu, q, count, C, W in [(1,24,3,4,4/15,8), (0.5,60,6,5,2/15,4)]:
        X, U = 9, 0.5
        a_star, S = nu/(q*count), 24*chi*D*U/X
        # The observed C is withheld when calibrating via flux.
        k2 = I*c*a_star/hbar
        magnetic = I*c*c*k2/2
        check(k2, 4)
        check(magnetic, 36)
        check(2*magnetic*D/X, W)
        check(k2*S, C)
        check(c**3*chi*a_star*S/(8*pi*hbar*C), Gflux)
        check(c**4*C/(192*pi*U*W), Gflux)
        check(c**2*chi/(8*pi)*sqrt(c**3*a_star/(2*hbar*magnetic)), Gflux)
        # Recheck the seven simultaneous equations at four other scales.
        for r in (0.25, 0.7, 2, 7):
            k, t, v = 2*r, q/(c*2*r), nu/(2*r)**3
            i, newG, B, w, slope = I*r*r, Gflux/r**2, magnetic*r**4, W*r**4, C*r*r
            check(c*k*t, q)
            check(k**3*v, nu)
            check(i*v, hbar*count*t)
            check(8*pi*newG*i, c*c*chi)
            check(2*B, i*c*c*k**2)
            check(X*w, 2*B*D)
            check(192*pi*newG*U*w, c**4*slope)
    print("PASS both synthetic rows, retimings and eight alternative calibrations")
    print(f"Illustrative I={I:g}, chi={chi:g}, 8*pi*G={8*pi*Gflux:g}, G={Gflux:.10f}")
    # Deliberately generated under the common coupling. Change E to falsify it.
    A, B, omega = 10, 25, 2.7
    zeta1, zeta2 = [static(c, A, B, omega, mu) for mu in (1, 1.7)]
    check(zeta1, 0.10)
    check(zeta2, 0.17)
    energy = c**4 * 0.7 / Gflux
    Gclock = c**4 * A * (zeta2 - zeta1) / energy
    check(Gclock, Gflux)
    if isclose(Gclock/1.1, Gflux, rel_tol=1e-6):
        raise ArithmeticError("Mismatched energy accepted")
    print("PASS simulated static inversion and rejection of a 10% energy mismatch")
    print("The synthetic agreement is imposed by construction, not experimental evidence.")


if __name__ == "__main__":
    strips()
    synthetic()
