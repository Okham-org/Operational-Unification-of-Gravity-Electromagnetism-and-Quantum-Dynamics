"""Existing partial data and a sensitivity calculation, distinct from the test.

The numerical coupling used for planning comes from the teaching balance
in observations.py. The independent predictions in protocol_checks.py do
not use this file. No static two-state or FLRW measurement is claimed.
"""
from decimal import Decimal as D, localcontext
from observations import ANGLE, PERIOD, MASS, torsion_product
from protocol_checks import PI, spacing_from_compact, compact


def main():
    c = D(299792458)
    # Bothwell et al., Nature 602, 420–424, p. 423. Sign depends on axis.
    # https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=933368#page=4
    gradient_per_mm = D("-9.8e-20")
    uncertainty_per_mm = D("2.3e-20")
    g, dg = (c*c*1000*abs(x) for x in (gradient_per_mm, uncertainty_per_mm))
    print("Published JILA gradient, conversion to local support acceleration only")
    print(f"|g| = {g:.2f} +/- {dg:.2f} m/s^2. No source transfer in this observation.")

    # Separate hypothetical isolated source. Pure Schwarzschild vacua.
    # Optical frequency here is the clock splitting in cycles/s.
    G_plan = D(str(torsion_product(ANGLE, PERIOD)))/D(str(MASS))
    A, B, initial_mass, additional_mass = map(D, ("1", "2", "1000", "1"))
    clock_hz = D("1e15")
    z1 = G_plan * initial_mass/(A*c*c)
    dz = G_plan * additional_mass/(A*c*c)
    z2 = z1 + dz
    p, q = (spacing_from_compact(B/A, z) for z in (z1,z2))
    delta_rate = 1/q - 1/p
    if abs((compact(B/A,q)-compact(B/A,p))/dz - 1) > D("1e-70"):
        raise ArithmeticError("Loss of precision")
    weak_change = G_plan*additional_mass/c**2 * (1/A-1/B)
    if abs(delta_rate/weak_change-1) > D("1e-20"):
        raise ArithmeticError("Weak approximation")
    print("DESIGN EXAMPLE ONLY. Uses torsion estimate, not the joint observation.")
    print("A=1 m, B=2 m, isolated 1000 -> 1001 kg, clock splitting 10^15 Hz")
    print(f"Rate ratio change = {delta_rate:.3E}")
    print(f"One second change of internal phase = {2*PI*clock_hz*delta_rate:.3E} rad")
    year = D("31557600")
    print(f"First ideal zero spacing = {p/clock_hz/year:.3E} Julian years")
    print(f"Second ideal zero spacing = {q/clock_hz/year:.3E} Julian years")
    print("Ideal uninterrupted dwell. These times do not bound other protocols.")


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec = 90
        main()
