"""Finite interval tests for the arbitrary-axis order law. Python 3.10+, standard library."""
from decimal import Decimal as Real, getcontext

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
getcontext().prec = 50


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def cross(x, y):
    a, b, c = x
    d, e, f = y
    return (b*f - c*e, c*d - a*f, a*e - b*d)


def plus(x, y, k=1):
    return tuple(a + k*b for a, b in zip(x, y))


def times(k, x):
    return tuple(k*a for a in x)


def product(A, B):
    """Pauli multiplication in the convention U = u I - i v . sigma."""
    u, v = A[0], A[1:]
    w, z = B[0], B[1:]
    return (u*w - dot(v, z),) + plus(plus(times(u, z), v, w), cross(v, z))


def step(gen, start, stop, state, rhs, count=32):
    """Classical RK4, prescribed generator evaluated at each stage."""
    dt = (stop - start)/count
    for j in range(count):
        t = start + j*dt
        k1 = rhs(gen(t), state)
        k2 = rhs(gen(t + dt/2), plus(state, k1, dt/2))
        k3 = rhs(gen(t + dt/2), plus(state, k2, dt/2))
        k4 = rhs(gen(t + dt), plus(state, k3, dt))
        state = plus(state, plus(plus(k1, k4), plus(k2, k3), 2), dt/6)
    assert abs(dot(state, state) - 1) < Real("1e-19")
    return state


def read(n, x, y, a, b, delta):
    gen = lambda t: plus(x, y, t)
    G = lambda h, U: product((Real(0),) + h, U)
    unit = (Real(1), Real(0), Real(0), Real(0))
    mid, end = a*delta, (a+b)*delta
    A = step(gen, 0, mid, unit, G)
    B = step(gen, mid, end, unit, G)
    # Order comparison from the two complete products, before any rescaling.
    d = plus(product(A, B), product(B, A), -1)
    probability = (d[0]**2 + dot(n, d[1:])**2)/4

    def area(sign):
        # Integrate the Bloch equation directly without using A or B.
        flow = lambda h, state: times(2*sign, cross(h, state))
        first = step(gen, 0, mid, n, flow)
        second = step(gen, mid, end, first, flow)
        return dot(n, cross(plus(first, n, -1), plus(second, n, -1)))

    return probability, area(1), area(-1)


def check(name, n, x, y, a, b):
    # No Taylor coefficients enter the integrations.
    assert abs(dot(n, n) - 1) < Real("1e-45")
    points = []
    for exp in (16, 18, 20):
        t = Real(2)**(-exp)
        raw, pos, neg = read(n, x, y, a, b, t)
        points.append((raw/t**6, pos/t**3, neg/t**3))
    # Extrapolate the three rescaled signals separately.
    J, M, N = ((64*last - 20*middle + first)/45 for first, middle, last in zip(*points))
    pair = ((M+N)/8)**2
    print(name, "a =", a, "b =", b)
    print("  raw P, areas at 2^-20:", *(f"{float(z):.9e}" for z in (raw, pos, neg)))
    print("  J, M+, M-, paired J:", *(f"{float(z):.9f}" for z in (J, M, N, pair)))
    C = Real(a*b*(a+b))/2
    S = dot(n, cross(x, y))
    D = dot(n, x)*dot(cross(x, n), cross(x, n))
    expected = ((C*S)**2, C*(4*S+8*D), C*(4*S-8*D))
    assert max(abs(p-q) for p, q in zip((J, M, N), expected)) < Real("1e-8")
    assert abs(J - pair) < Real("1e-8")
    assert abs(J - (M/4 - 2*C*D)**2) < Real("1e-8")
    if name in ("constant", "tilted"):
        assert abs(J - (M/4)**2) > 1


def vec(*xs):
    return tuple(map(Real, xs))


if __name__ == "__main__":
    check("constant", vec(0, 0, 1), vec(1, 0, 1), vec(0, 0, 0), 1, 1)
    check("tilted", times(Real(1)/3, vec(1, 2, 2)), vec(1, 1, 0), vec(2, 0, 1), 1, 2)
    check("equatorial", vec(0, 1, 0), vec(7, 0, 2), vec(0, 7, 4), 1, 1)
    print("PASS. Three linear generators at three scales. Synthetic comparisons only.")
