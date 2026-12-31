"""Transfer a measured torsion scale to three prospective FLRW comparisons.

Preprint 0.23, §§17.31–17.35, 18.9, 19.3 and 19.4, doi:10.5281/zenodo.25843931.
All inputs below are in SI. No tabulated Newton constant enters the calculation.
Only the torsion signal has been observed here. The other columns are predictions
conditional on the same coupling in Newtonian gravity and the flat, zero-Lambda,
twelve-sector Einstein preparation. The three targets share a calibration.
"""

from math import hypot, isclose, pi, sqrt

# Table 1, https://sciencedemonstrations.fas.harvard.edu/presentations/cavendish-experiment
ANGLE, PERIOD = 0.00540, 498.2  # mechanical equilibrium angle, period
MASS, ARM, GAP = 1.500, 0.050, 0.0465
# PASCO 012-06802B, printed pp. 10–12 (radius and opposite-mass correction).
# https://www.conatex.com/out/media/BLEN_1040274.pdf#page=14
RADIUS = 0.00955
# https://www.bipm.org/en/measurement-units/si-defining-constants
C, HBAR = 299792458, 6.62607015e-34 / (2 * pi)


def torsion_product(angle, period):
    """Recover G*M in m^3/s^2 before using the independently specified mass."""
    far = (GAP / hypot(GAP, 2 * ARM)) ** 3
    inertia_ratio = 1 + (2 / 5) * (RADIUS / ARM) ** 2
    dimensionless = (2 * pi * GAP / ARM) ** 2 * angle * inertia_ratio / (1 - far)
    return dimensionless * ARM**3 / period**2


def targets(product, mass):
    """Predicted combinations only. C_R and W_y are signed, U*W_y is nonzero."""
    coupling = product / mass
    field = (8 * pi / C**2) * sqrt(2 * HBAR / C**3) * coupling
    ricci = (192 * pi / C**4) * coupling
    mode = (8 * pi * HBAR / C**3) * coupling
    return coupling, field, ricci, mode


def main():
    # Corners of the quoted angle/period ranges. Geometry and mass are fixed.
    # These are neither confidence limits nor a complete uncertainty budget.
    low, middle, high = [
        targets(torsion_product(ANGLE * factor, PERIOD + delta), MASS)
        for factor, delta in [(0.85, 6.0), (1.0, 0.0), (1.15, -6.0)]
    ]
    product = torsion_product(ANGLE, PERIOD)
    print(f"Newtonian G*M from the balance [m^3/s^2] = {product:.8e}")
    print("Central value and angle/period sensitivity only")
    labels = (
        "Balance G [m^3/(kg s^2)]",
        "Target chi*sqrt(a*/u_B) [sqrt(m^3/J)]",
        "Target C_R/(U W_y) [m/J]",
        "Target chi*a*/k^2 [m^2]",
    )
    doubled = targets(product, 2 * MASS)
    for label, lo, mid, hi, half in zip(labels, low, middle, high, doubled, strict=True):
        if not (0 < lo < mid < hi and isclose(mid, 2 * half, rel_tol=1e-14)):
            raise ArithmeticError(label)
        print(f"{label}: {mid:.8e} [{lo:.8e}, {hi:.8e}]")

    # Internal consistency and sign controls, independent of the torsion scale.
    # A geometric dilation shifts every target, leaving these ratios unchanged.
    for _, field, ricci, mode in (low, middle, high, doubled):
        if not isclose(24 * field, sqrt(2 * HBAR * C) * ricci, rel_tol=1e-14):
            raise ArithmeticError("field to Ricci ratio")
        if not isclose(24 * mode, HBAR * C * ricci, rel_tol=1e-14):
            raise ArithmeticError("mode to Ricci ratio")
        if isclose(24 * field, -sqrt(2 * HBAR * C) * ricci, rel_tol=1e-14):
            raise ArithmeticError("sign reversal accepted")
    print("PASS arithmetic and scaling controls. The FLRW targets are unmeasured.")


if __name__ == "__main__":
    main()
