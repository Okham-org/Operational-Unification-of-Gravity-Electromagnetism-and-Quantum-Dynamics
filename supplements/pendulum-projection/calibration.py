"""Synthetic tests of calibration, transfer, orientation noise and revision.

Positions are measured in turns in the exact tests. The controller sees
observations only. Each independent environment supplies its own responses.
"""
from fractions import Fraction as Q
from itertools import product
from cmath import rect
from math import pi

def wrap(x):
    return (x + Q(1,2)) % 1 - Q(1,2)


def environment(offset, sign):
    def apply(state, cmd):
        return (state + offset + sign*cmd) % 1
    return apply


def learn(x, y, w):
    bias = (y-x) % 1
    test = wrap(x - 2*y + w)
    sign = 1 if test > 0 else -1
    return lambda z, target: (sign*(target-z-bias)) % 1


def calibrate(apply, initial):
    y = apply(initial, 0)
    w = apply(y, Q(1,4))
    return learn(initial, y, w), w


def trials():
    count = 0
    for b, s, x in product((Q(j,11) for j in range(11)), (-1,1),
                            (Q(j,7) for j in range(7))):
        apply = environment(b,s)
        put, w = calibrate(apply, x)
        # Reuse one policy on states and targets withheld during calibration.
        for z, target in product((w, Q(5,17), Q(11,17)), (Q(j,13) for j in range(13))):
            assert apply(z,put(z,target)) == target
            count += 1
    print(count, "exact target transfers from 154 independent calibrations")


def revise():
    a, b = environment(Q(1,10),1), environment(Q(1,5),-1)
    put, z = calibrate(a,Q(2,7))
    z = a(z,put(z,Q(1,3)))
    assert z == Q(1,3)
    target = Q(1,7)
    miss = b(z,put(z,target))
    assert miss != target
    # Declared supervisor rule: after an exact mismatch, probe again.
    put, w = calibrate(b,miss)
    assert b(w,put(w,target)) == target
    assert b(Q(1,9),put(Q(1,9),Q(1,23))) == Q(1,23)
    print("Switched actuator: old policy missed by",wrap(miss-target),
          "turns. Two new probes restored exact transfer.")


def errors():
    eps = Q(1,16) - Q(1,1024)
    count = 0
    worst = 0
    for s, off, x in product((-1,1),(Q(1,7),Q(3,8)),(Q(1,5),Q(7,9))):
        apply = environment(off,s)
        y = apply(x,0)
        w = apply(y,Q(1,4))
        for a,b,c,d in product((-eps,0,eps), repeat=4):
            z, target = Q(1,3), Q(2,11)
            put = learn((x+a)%1, (y+b)%1, (w+c)%1)
            err = abs(wrap(apply(z,put((z+d)%1,target))-target))
            worst = max(worst,err)
            assert err <= 3*eps
            count += 1
    assert worst == 3*eps
    print(count, "bounded-error transfers. Maximum reached three times the error bound.")
    # At exactly pi/8, opposite actuators can give the same three readings.
    for s in (-1,1):
        a = s*Q(1,16)
        apply = environment(-2*a,s)
        y = apply(a,0)
        w = apply(y,Q(1,4))
        assert tuple(wrap(t) for t in (a,y,w)) == (a,-a,a)
        assert tuple((t+err)%1 for t,err in zip((a,y,w),(-a,a,-a))) == (0,0,0)
    print("Both orientations fit identical observations at exactly 1/16 turn.")


def intervene():
    # Keep state fixed and perturb only the forecast wire.
    # A direct formula without this wire agrees until intervention.
    tests = 0
    for n, delta in product(range(53), (0.25,-0.5,1.3)):
        z = rect(1,2*pi*n/53)
        q = 1j*z
        original = q*z
        changed = (rect(1,delta)*q)*z
        assert abs(original-1j*z*z) < 1e-14
        assert abs(changed-original) > 0.1
        assert abs(changed-rect(1,delta)*original) < 1e-14
        tests += 1
    print(tests,"interventions in code. Physical access to the channel is untested.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    trials()
    revise()
    errors()
    intervene()
