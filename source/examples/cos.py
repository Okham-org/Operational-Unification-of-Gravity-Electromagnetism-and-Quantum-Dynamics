"""Radial BAO distances at six effective redshifts. Python 3 standard library.

DESI DR2 Results II, Table IV: marginalized D_H/r_d means and standard
deviations. Use the combined LRG3+ELG1 row and omit its overlapping entries
and the BGS isotropic-only row.
https://harvest.aps.org/v2/journals/articles/10.1103/tr6y-kpc6/fulltext#page=15

Planck 2018 VI, Table 2, TT,TE,EE+lowE+lensing (no BAO), posterior means.
https://arxiv.org/pdf/1807.06209#page=16

Use a late-time flat matter + Lambda approximation, with radiation omitted
and matter treated as pressureless. This does not reproduce the full Planck
likelihood or turn redshift into a direct age measurement.
"""

from math import asinh, isclose, sqrt, tanh

C = 299792.458  # km/s
H0 = 67.36  # km/s/Mpc
RD = 147.09  # Mpc
OM = 0.3153
OL = 1 - OM
ROOT_OL = sqrt(OL)
TIME_SCALE = 2 / (3 * ROOT_OL)
SCALE_RATIO = sqrt(OL / OM)
TABLE = [
    ("LRG1", 0.510, 21.863, 0.425),
    ("LRG2", 0.706, 19.455, 0.330),
    ("LRG3+ELG1", 0.934, 17.641, 0.193),
    ("ELG2", 1.321, 14.176, 0.221),
    ("QSO", 1.484, 12.817, 0.516),
    ("Lyman-alpha", 2.330, 8.632, 0.101),
]


def via_time(z):
    # Analytic inverse of a(t) for the stated model, followed by H(t).
    # H0*t is dimensionless. The time origin is that of this idealized model.
    a = 1 / (1 + z)
    h0t = TIME_SCALE * asinh(SCALE_RATIO * a**1.5)
    h = H0 * ROOT_OL / tanh(h0t / TIME_SCALE)
    return C / (h * RD)


def direct(z):
    return C / (H0 * RD * sqrt(OM * (1 + z)**3 + OL))


def main():
    print("tracer          z    measured     sd  model  (model-measured)/sd")
    gaps, pulls = [], []
    for name, z, observed, sd in TABLE:
        a, b = via_time(z), direct(z)
        assert isclose(a, b, rel_tol=0, abs_tol=1e-12)
        gaps.append(abs(a - b))
        pulls.append((b - observed) / sd)
        print(f"{name:12} {z:.3f} {observed:10.3f} {sd:6.3f} {b:7.3f} {pulls[-1]:+.4f}")
    print(f"Maximum absolute normalized residual = {max(map(abs, pulls)):.4f}")
    print(f"Maximum absolute numerical discrepancy = {max(gaps):.4g}")
    print("PASS. No DESI parameter fit. Marginal residuals only, no joint significance.")


if __name__ == "__main__":
    main()
