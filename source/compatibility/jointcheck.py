"""Exact synthetic replay of Sections 17.27 and 17.31–17.34.
All values use illustrative units. Keep 8*pi symbolic by checking 8*pi*G
and 8*pi*alpha_k. No reference value for Newton's constant is supplied.
"""
from fractions import Fraction as F
from math import isqrt


def decode(raw):
    x2, y1, y2, u1, u2, z1, z2 = map(F, raw)
    X = -x2 / y1**2
    Z = z1 / (2*y1)
    D = (z2/z1 - y2/y1) / y1
    H = (u2/u1 - z2/z1) / y1
    chi = H**2 / (2*(1+X))
    root = F(isqrt(X.numerator), isqrt(X.denominator))
    assert root > 0 and root**2 == X  # these examples have rational sqrt(X)
    return X, D, root*Z/D, chi


def trial(scale=1, magnetic_bias=0, volume_bias=0, work_bias=0):
    # A two-preparation fixture. The first seven derivatives match Sec. 17.27.
    # The second y acceleration differs. A one-count increment is assumed.
    c, hbar, k = F(3), F(3), F(2, scale)
    rows = [((-36,2,-1,-2,-7,4,6), F(3), 8),
            ((-36,2, 1,-2,-7,4,6), F(15,2)+volume_bias, 4+work_bias)]
    uB, uE = F(36+magnetic_bias, scale**4), F(4, scale**4)
    ratios, volumes_per_time, work_I, chis = [], [], [], []
    for readings, volume, work in rows:
        X, D, reduced_time, chi = decode(readings)
        V, W = volume*scale**3, F(work, scale**4)
        T = reduced_time/(c*k)
        ratios.append(k**3*V/reduced_time)
        volumes_per_time.append(V/T)
        if uB != X*uE or X*W != 2*uB*D:
            raise ValueError("field/work mismatch")
        work_I.append(W*X/(c**2*k**2*D))
        chis.append(chi)
    delta = ratios[1]-ratios[0]
    if delta <= 0 or 2*uB*delta != hbar*c*k**4:
        raise ValueError("field/count mismatch")
    # Only after the independent matter checks do we fit gravity.
    I = 2*uB/(c**2*k**2)
    I_count = hbar/(volumes_per_time[1]-volumes_per_time[0])
    assert work_I == [I, I] and I_count == I
    assert delta == hbar*k**2/(c*I)
    assert chis[0] == chis[1]
    strength = chis[0]*delta
    coupling = c**3*strength/(hbar*k**2)
    assert coupling == c**2*chis[0]/I == c**4*k**2*chis[0]/(2*uB)
    return I, delta, strength, coupling


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so the arithmetic checks are active.")
    base = trial()
    assert base == (2, 2, F(1,10), F(9,40))
    print("Synthetic I, delta_*, 8*pi*alpha_k, 8*pi*G:", *base)
    for factor in (2, 3, 5):
        I, delta, strength, coupling = trial(scale=factor)
        assert (I*factor**2, delta, strength, coupling/factor**2) == base
    for changes, reason in ((dict(magnetic_bias=1), "field/work mismatch"),
                            (dict(work_bias=1), "field/work mismatch"),
                            (dict(volume_bias=F(3,2)), "field/count mismatch")):
        try:
            trial(**changes)
        except ValueError as exc:
            assert str(exc) == reason
        else:
            raise AssertionError("Corrupted channel accepted")
    print("PASS. Three scale changes preserved dimensionless readings.")
    print("Three corrupted inputs rejected before fitting G. No physical data.")


if __name__ == "__main__":
    main()
