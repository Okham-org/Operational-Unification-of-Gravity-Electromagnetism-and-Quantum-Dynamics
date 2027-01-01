"""Prueba exacta con dos realizaciones independientes de la dinámica."""
from fractions import Fraction as Q
from itertools import product


def phase(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def record(r, z):
    c, s = z
    return 1-r*c, 1+r*s


def turn(p):
    x, y = p
    return y, 2-x


def echo_from_pair(p, r):
    # La orden es la orientación que tendría un cuarto de giro, sin ejecutarlo.
    x, y = p
    nx, ny = turn(p)
    u, v = (1-nx)/r, (ny-1)/r
    assert u*u + v*v == 1
    return (1+(x-1)*u+(y-1)*v, 1+(y-1)*u-(x-1)*v)


def direct(z):
    # i z² en coordenadas cartesianas.
    c, s = z
    return -2*c*s, c*c-s*s


def check():
    if not __debug__:
        raise RuntimeError("Ejecutar sin -O.")
    phases = {phase(Q(i, j)) for i in range(-9, 10) for j in range(1, 10)}
    phases.add((Q(-1), Q(0)))
    trials = 0
    worst = 0
    level = Q(5, 4)
    for r, z in product((Q(1, 2), Q(3, 5), Q(1)), sorted(phases)):
        c, s = z
        previous = 1-r*s
        current = 1-r*c
        p = current, 2-previous
        assert p == record(r, z)
        u = p
        for steps in range(4):
            if u[1] >= level:
                break
            u = turn(u)
        assert u[1] >= level
        worst = max(worst, steps)
        for _ in range(6):
            p, z = echo_from_pair(p, r), direct(z)
            assert p == record(r, z)
            assert sum((v-1)**2 for v in p) == r*r
            trials += 1
    assert worst == 3
    for r in (Q(1, 2), Q(3, 5), Q(1)):
        p = (1-r, Q(1))
        history = []
        for _ in range(3):
            history.append(p)
            p = turn(p) if p[1] < level else turn(turn(p))
        assert history == [(1-r, 1), (1, 1+r), (1, 1-r)] and p == history[0]
    print(f"{len(phases)} fases, 3 radios. {trials} pasos exactos de composición.")
    print("Radio invariable, parada en tres giros como máximo y ciclo de tres mandos.")


if __name__ == "__main__":
    check()
