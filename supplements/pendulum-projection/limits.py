"""Controles exactos del ejemplo de controls.py y las extensiones de limits.md."""
from fractions import Fraction as Q
from itertools import product


def rotate(state, step):
    a, b = state
    c, s = step
    assert c*c + s*s == 1
    return a*c - b*s, a*s + b*c


def series(state, step):
    for _ in range(5):
        yield state
        state = rotate(state, step)


def prob(state):
    return (1 + state[0]) / 2


def calibration(sign):
    step = Q(3, 5), sign*Q(4, 5)
    history = list(series((Q(4, 5), sign*Q(2, 5)), step))
    x, y, z, w, withheld = [s[0] for s in history]
    c = (y*(x+z)+z*(y+w))/(2*(y*y+z*z))
    assert c == step[0] and 2*c*w-z == withheld
    B = history[3][1]
    assert z-c*w == B*step[1] and B == -sign*Q(58, 625)
    ps = tuple(map(prob, history))
    assert ps == (Q(9,10), Q(29,50), Q(49,250), Q(69,1250), Q(1689,6250))
    quarter = tuple(prob(rotate(history[3], (0, k))) for k in (1, -1))
    assert quarter[0]-quarter[1] == -B
    assert max(quarter) == (1+abs(B))/2 == Q(683,1250)
    own = tuple(prob(rotate(history[3], (c, k*step[1]))) for k in (1, -1))
    assert own == (ps[4], ps[2]) and own[0]-own[1] == c*w-z
    print("Historia", sign, "cuartos calibrados", *quarter, "repetir/deshacer", *own)
    return ps, quarter, own


def linear_filter():
    c1, c2 = Q(3, 5), Q(5, 13)
    steps = ((c1, Q(4, 5)), (c2, Q(12, 13)), (Q(0), Q(1)))
    initial = ((Q(1), Q(0)), (Q(0), Q(1)), (Q(4, 5), Q(2, 5)))
    for (c, s), state, sign in product(steps, initial, (1, -1)):
        x, y, z, w, withheld = (v[0] for v in series(state, (c, sign*s)))
        pred = 2*(c1+c2)*(w+y)-(2+4*c1*c2)*z-x
        assert withheld - pred == 4*(c-c1)*(c-c2)*z
        if c in (c1, c2):
            assert pred == withheld
        elif state == initial[0]:
            assert pred != withheld
    print("Filtro lineal con dos cosenos y contraejemplo con un tercero, verificados.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("No desactivar las aserciones.")
    pa, qa, oa = calibration(1)
    pb, qb, ob = calibration(-1)
    assert pa == pb and oa == ob and qa == qb[::-1] and qa != qb
    print("Probabilidades comunes", *pa)
    linear_filter()
    for r in (Q(3,5), Q(4,5)):
        states = ((1-r, Q(1)), (Q(1), 1+r), (1+r, Q(1)))
        assert [(1 + (xp-x)/r)/2 for x, xp in states] == [1, 1, 0]
    print("Etiquetas NAND con dos cuadraturas y radio conocido, verificadas.")
