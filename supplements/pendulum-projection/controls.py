"""Independent finite controls for the first two arms. Python standard library."""
from math import cos, log, pi
from itertools import product
from fractions import Fraction as Q


def horizontal(sigma, theta):
    s = complex(sigma, theta / log(2))
    return (1 - 2**(-s)).real


def estimate(x, y, z, w):
    return (y*(x+z)+z*(y+w))/(2*(y*y+z*z))


def invariant(c, x, y):
    return x*x + y*y - 2*c*x*y


def sampling():
    worst = scale = 0.0
    count = 0
    for sigma, angle, step in product((0.01, 0.25, 0.5, 0.8, 0.99),
                                     (0, 0.328, pi/2, pi, 1.65*pi),
                                     (pi/10, pi/4, pi/2, 0.65*pi, -0.8*pi)):
        x, y, z, w, withheld = [horizontal(sigma, angle+i*step)-1 for i in range(5)]
        c = estimate(x, y, z, w)
        prediction = 2*c*w-z
        r2 = invariant(c, x, y)/(1-c*c)
        worst = max(worst, abs(withheld-prediction))
        scale = max(scale, abs(r2-2**(-2*sigma)))
        assert abs(c-cos(step)) < 1e-12
        count += 1
    assert worst < 1e-12 and scale < 1e-12
    print(f"{count} synthetic five-sample sequences, first four used for identification.")
    print(f"Maximum absolute residuals: withheld coordinate {worst:.3g}, squared radius {scale:.3g}.")

    # The same three readings admit two different fourth readings.
    for delta, expected in ((pi/2, 0), (pi/3, -0.6)):
        r = 0.6/cos(pi/2-delta)
        sigma = -log(r)/log(2)
        assert 0 < sigma < 1
        seq = [horizontal(sigma, 1.5*pi+(k-1)*delta)-1 for k in range(4)]
        assert all(abs(a-b) < 1e-12 for a,b in zip(seq, (0.6, 0, -0.6, expected)))
    print("Three-sample ambiguity verified. The fourth centered readings are 0 and -0.6.")


def fringe():
    # z=1, clock phase 3/5+4i/5. F=z(1+clock)/2. Each step multiplies by
    # a phase with the same rational coordinates. Generate all five without
    # consulting the recurrence. The identification sees the first four only.
    a,b = Q(4,5), Q(2,5)
    prob = []
    for _ in range(5):
        prob.append((1+a)/2)
        a,b = (3*a-4*b)/5,(4*a+3*b)/5
    x,y,z,w = (2*p-1 for p in prob[:4])
    c = estimate(x,y,z,w)
    r2 = invariant(c,x,y)/(1-c*c)
    predicted = (1+2*c*w-z)/2
    assert (c,r2,predicted) == (Q(3,5),Q(4,5),Q(1689,6250))
    assert predicted == prob[-1]
    print("Synthetic balanced port. Exact first four:", *prob[:4])
    print("Identified cosine, visibility squared and withheld probability:", c,r2,predicted)


def logic():
    # The threshold condition is strict. This checks exact rational limiting cases.
    for r, err, a, b in product((Q(1,2), Q(3,5), Q(1)), (Q(249,1000), -Q(249,1000)),
                                range(2), range(2)):
        x = [1-r, Q(1), 1+r][a+b]
        assert (x+err < Q(5,4)) == (not (a and b))
    assert not (Q(1)+Q(1,4) < Q(5,4))

    # Truth tables use input order 000, 001, ..., 111. Each gate is freshly reset.
    def gate(a,b):
        return horizontal(0.61, (int(a)+int(b))*pi/2) < 1.25

    def evaluate(table, bits):
        if not bits:
            return True if table[0] else gate(True,True)
        half = len(table)//2
        a = evaluate(table[half:],bits[1:])
        b = evaluate(table[:half],bits[1:])
        s = bits[0]
        return gate(gate(s,a),gate(gate(s,s),b))

    for table in product((False, True), repeat=8):
        for k,bits in enumerate(product((False, True),repeat=3)):
            assert evaluate(table,bits) == table[k]
    print("256 three-input Boolean functions, 2048 evaluations, all correct.")
    print("A single two-pulse sum cannot distinguish input order 01 from 10.")
    assert horizontal(0.61, 0+pi/2) == horizontal(0.61, pi/2+0)


if __name__ == "__main__":
    sampling()
    fringe()
    logic()
