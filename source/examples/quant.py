"""Reproduce the two-photon correlation check using Python 3 and NumPy.

D. Dehlinger and M. W. Mitchell, Am. J. Phys. 70, 903-910 (2002),
Table I and equations (20), (21), (23), (25), (26).
https://doi.org/10.1119/1.1498860
https://arxiv.org/pdf/quant-ph/0205171#page=7

The N column contains raw coincidences in separate equal-duration runs.
No background subtraction or fitting is used. The timing window used to
identify coincidences is still part of the experimental protocol.
"""
import numpy as np


# Polarizer angles in degrees. The last two values rotate the first two
# by 90 degrees to measure the complementary outcomes.
ALPHA = np.array([-45., 0., 45., 90.])
BETA = np.array([-22.5, 22.5, 67.5, 112.5])
SECONDS = 15.
N = np.array([
    [842, 212, 302, 836],
    [891, 869, 173, 261],
    [255, 830, 814, 221],
    [170, 259, 969, 846],
], dtype=float)


def correlations(measures):
    agree = measures[:2, :2] + measures[2:, 2:]
    differ = measures[:2, 2:] + measures[2:, :2]
    return (agree - differ) / (agree + differ), agree + differ


def chsh(e):
    return e[0, 0] - e[0, 1] + e[1, 0] + e[1, 1]


def main():
    np.testing.assert_equal(ALPHA[2:] - ALPHA[:2], [90., 90.])
    np.testing.assert_equal(BETA[2:] - BETA[:2], [90., 90.])
    e, total = correlations(N)
    er, _ = correlations(N / SECONDS)
    s = chsh(e)
    np.testing.assert_allclose(er, e, atol=1e-14, rtol=0)
    np.testing.assert_allclose(chsh(er), s, atol=1e-14, rtol=0)
    # First-order error propagation for independent Poisson cells, Eq. (26).
    # In a quartet, Var(E) is estimated as (1-E^2) / total.
    sigma = np.sqrt(np.sum((1 - e**2) / total))
    assert f"{s:.3f}" == "2.307" and f"{sigma:.3f}" == "0.035"
    # This additional prediction assumes the ideal entangled source of
    # Eq. (10) with matched optics. It does not follow from scale invariance.
    delta = np.deg2rad(ALPHA[:2, None] - BETA[None, :2])
    ideal = np.cos(2 * delta)
    np.testing.assert_allclose(chsh(ideal), 2 * np.sqrt(2))
    print("Quartet correlations (rows a, a-prime and columns b, b-prime)")
    print(e)
    print(f"S from rates = {chsh(er):.9f}, S from counts = {s:.9f}")
    print(f"Propagated counting uncertainty = {sigma:.9f}")
    print(f"Ideal S = {chsh(ideal):.9f}, observed minus ideal = {s-chsh(ideal):.9f}")
    print(f"Maximum correlation change from using rates = {np.max(abs(er-e)):.3g}")
    print("16 exposure divisions avoided versus direct N/T normalization.")
    print("No arithmetic saving relative to the published count formula.")


if __name__ == "__main__":
    main()
