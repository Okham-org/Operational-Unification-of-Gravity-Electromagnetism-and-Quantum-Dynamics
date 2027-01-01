"""Reconstruct preliminary matter-source estimates from published aggregates.

Python 3, standard library. See README.md for provenance and physical assumptions.
No reference value of Newton's constant enters any calculation.
"""
from fractions import Fraction as F
from math import pi

# Schlamminger et al., Metrologia 63 (2026) 025012, Tables 2 and 15.
# Apparent source and test masses in g. Use the configuration-specific
# radii in Table 15, particularly for sapphire. Torque errors are Type A.
TEST_G = F("1150.156")
SOURCE_G = {"sapphire": F("5015.60"), "copper": F("11191.68")}
# Material, orientation, radius (mm), Gamma_max, free (nN m), u_free,
# servo (nN m), u_servo. Each torque is a peak-to-peak difference.
RUNS = (
    ("sapphire", "-",   "213.9680", "0.485613", "13.9799", "0.0002", "13.9778", "0.0003"),
    ("copper",   "0",   "213.9642", "0.485637", "31.1979", "0.0003", "31.1962", "0.0004"),
    ("copper",   "120", "213.9817", "0.485467", "31.1842", "0.0003", "31.1828", "0.0006"),
    ("copper",   "240", "213.9822", "0.485464", "31.1856", "0.0002", "31.1836", "0.0003"),
)
C = 299792458  # m/s
# Hypothetical laser parameters, Spengler et al., arXiv:2104.09209v5,
# Eq. (19) and the cavity example immediately after Eq. (20).
POWER = 200 * 10**9  # W during the pulse
DISTANCE = F("0.002")  # m from the beam axis


def reconstruct(source_g, radius_mm, gamma, torque_nnm, u_nnm):
    source, test = source_g/1000, TEST_G/1000
    radius = radius_mm/1000
    torque = torque_nnm/10**9
    # Eq. (5) with Gamma_min approximated by -Gamma_max.
    coefficient = 16*source*test*gamma/radius  # kg^2 / m
    gravity = torque/coefficient
    # Separate calculation directly in the printed units.
    native = torque_nnm*radius_mm/(16*source_g*TEST_G*gamma*10**6)
    assert gravity == native
    type_a_torque_only = u_nnm/10**9/coefficient
    # Eliminate G between the matter torque and the ideal near-beam response.
    acceleration = POWER*torque*radius/(4*C**3*DISTANCE*source*test*gamma)
    assert acceleration == 4*gravity*POWER/(C**3*DISTANCE)
    return gravity, type_a_torque_only, acceleration


def main():
    rows = {}
    print("Preliminary matter-source results. SI units. Torque uncertainty only.")
    print("material angle mode G u_A_torque")
    for material, angle, radius, gamma, t1, u1, t2, u2 in RUNS:
        for mode, t, u in (("free", t1, u1), ("servo", t2, u2)):
            row = reconstruct(SOURCE_G[material], F(radius), F(gamma), F(t), F(u))
            rows[material, angle, mode] = row
            print(material, angle, mode, f"{float(row[0]):.9e}", f"{float(row[1]):.4e}")
        ratio = rows[material, angle, "free"][0]/rows[material, angle, "servo"][0]
        assert ratio == F(t1)/F(t2)
    assert len(rows) == 8
    gf = rows["sapphire", "-", "free"][0]
    gs = rows["sapphire", "-", "servo"][0]
    print(f"Sapphire free/servo relative difference, ppm {float((gf/gs-1)*10**6):.4f}")
    print("Conditional predictions from the sapphire rows. No radiation measurement.")
    for mode in ("free", "servo"):
        g, _, a = rows["sapphire", "-", mode]
        print(mode, "G/c^4 [m/J]", f"{float(g/C**4):.8e}",
              "8 pi G/c^4 [m/J]", f"{8*pi*float(g/C**4):.8e}",
              "beam |a| [m/s^2]", f"{float(a):.8e}")
    print("PASS eight torque reconstructions and algebraic consistency checks")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    main()
