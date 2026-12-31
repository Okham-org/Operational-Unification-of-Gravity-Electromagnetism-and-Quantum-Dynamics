"""Noise-free synthetic test. Only use the v0.11 reduced equations as the simulator."""
from decimal import Decimal as D, localcontext
import json

CASES = (("2", "7", "2"), ("1.25", "0.5", "1.5"), ("0.25", "2.75", "0.8"))
WINDOWS = (7, 10, 13, 16, 19, 22)


def rhs(state, parameters):
    m, g, k = parameters
    x, b, p, q, u, v, z, r, rate = state
    return (p, q, -9*x-g*u, -9*b-g*v, 2*(g*b*z-m*r*v), 2*(m*r*u-g*x*z),
            2*g*(x*v-b*u), rate, 2*k*m*z)


def advance(y, par, h):
    def offset(v, f):
        return tuple(a + f*b for a, b in zip(y, v))

    k1 = rhs(y, par)
    k2 = rhs(offset(k1, h/2), par)
    k3 = rhs(offset(k2, h/2), par)
    k4 = rhs(offset(k3, h), par)
    return offset([a + 2*b + 2*c + d for a, b, c, d in zip(k1, k2, k3, k4)], h/6)


def evolve(inputs, duration, n):
    m, g, rate = map(D, inputs)
    par = (m, g, rate**2/20)
    h = duration / n
    y = tuple(map(D, (1, 0, 0, 1, 0, 1, 0, 1, rate)))
    for _ in range(n-1):
        y = advance(y, par, h)
    final = advance(y, par, h)
    after = advance(final, par, h)
    # A withheld geometric reading. Estimate curvature using the scale
    # at neighboring events, without feeding any acceleration to the fit.
    r = final[7]
    observed = 6 * (y[7] - 2*r + after[7]) / (h**2*r**3)
    return final, observed


def turn(before, after):
    # Unknown rotation with cos = 3/5 and sin = 4/5. Gains also change.
    def rotate(pair, gain):
        x, y = pair
        return gain*(3*x+4*y)/5, gain*(3*y-4*x)/5

    a, b = rotate(before, D("0.7"))
    c, d = rotate(after, D("4.1"))
    return (a*d-b*c)/(a*c+b*d)


def infer(y, distortion):
    x, b, p, q, u, _, z, r, _ = y
    # The negative control multiplies the second magnetic component before rotation.
    beta = turn((3, 0), (3*x, 3*b*distortion))
    electric = -turn((0, -1), (-p, -q))
    a, v, l = u/beta, z/beta, (r-1)/beta
    return -a/2, v/2, l*l/20, electric/beta


def errors(inputs, exponent, hold, distortion):
    m, g, rate = map(D, inputs)
    k = rate**2/20
    state, _ = evolve(inputs, D(2)**(-exponent), 32)
    mass, coupling, gravity, ratio = infer(state, distortion)
    later, curvature = hold
    prediction = 12*gravity*mass*later[6]/later[7]**3
    return dict(m=abs(mass/m-1), g=abs(coupling/g-1), kappa=abs(gravity/k-1),
                electric=abs(ratio/(-9)-1), curvature=abs(prediction/curvature-1))


def evaluate(inputs):
    time = D(1)/16
    rough = evolve(inputs, time, 1024)[1]
    hold = evolve(inputs, time, 2048)
    refinement = abs(rough/hold[1]-1)
    assert refinement < D("1e-6")
    rows = {str(n): errors(inputs, n, hold, 1) for n in WINDOWS}
    last = rows[str(WINDOWS[-1])]
    assert max(last.values()) < D("1e-5")
    assert all(last[k] < rows[str(WINDOWS[0])][k] for k in last)
    bias = errors(inputs, WINDOWS[-1], hold, D("1.25"))
    assert abs(bias["curvature"] - D("0.488")) < D("1e-5")
    return dict(inputs_m_g_rate=inputs, refinement=refinement, relative_errors=rows,
                unequal_axes_relative_errors=bias)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    with localcontext() as ctx:
        ctx.prec = 48
        print(json.dumps([evaluate(params) for params in CASES], indent=2, default=float))
