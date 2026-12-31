"""Recoil and mass consistency, historical CODATA 2022 inputs.

Sources and scope in README.md. Python 3 standard library.
Errors below are first-order standard uncertainties in the quantities shown.
The two reported recoil determinations use distinct instruments.
"""
from decimal import Decimal as D, getcontext

getcontext().prec = 48

# Current SI definitions, BIPM. No uncertainty in the numerical values.
c, h = D("299792458"), D("6.62607015e-34")  # m/s, J s
# Mohr et al. (2025), Rev. Mod. Phys. 97, 025002, Tables I, XXV, XXVI.
# Unexpanded input values, D3-D6. Recoils in m^2/s, relative masses dimensionless.
r, ur = D("4.59135925890e-9"), D("0.00000000065e-9")  # 87Rb, 2020
s, us = D("3.0023694721e-9"), D("0.0000000012e-9")    # 133Cs, 2018
a, ua = D("86.9091805291"), D("0.0000000065")          # AME2020
b, ub = D("132.9054519585"), D("0.0000000086")
rho = D("0.1032")                                         # mass correlation
# Same report, Table XXXIII. These auxiliary values come from the joint fit.
R, uR = D("10973731.568157"), D("0.000012")            # Rydberg constant in 1/m
e, ue = D("5.485799090441e-4"), D("0.000000000097e-4")  # A_r(e)


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def report(label, value, uncertainty, unit=""):
    print(f"{label} = {value:.13E} +/- {uncertainty:.6E} {unit}".rstrip())


def reserve_cs():
    # Keep only the tabulated mass correlation. Set other cross terms to zero.
    mass_var = (ua/a)**2 + (ub/b)**2 - 2*rho*(ua/a)*(ub/b)
    pred = r*a/b
    upred = pred*((ur/r)**2 + mass_var).sqrt()
    delta, ud = s-pred, (us**2 + upred**2).sqrt()
    report("Predicted Cs from Rb and AME2020", pred, upred, "m^2/s")
    report("Measured Cs", s, us, "m^2/s")
    report("Cs minus prediction", delta, ud, "m^2/s")
    z = delta/ud
    print(f"Residual / combined u = {z:.6f}, with 2.5x input errors = {z/D('2.5'):.6f}")
    # Dimensionless residual has a separate denominator and propagation rule.
    ratio = (s*b)/(r*a)
    uq = ratio*((us/s)**2 + (ur/r)**2 + mass_var).sqrt()
    report("Relative closure", (ratio-1)*10**9, uq*10**9, "ppb")
    # Keep only the known mass covariance and allow arbitrary correlations
    # among the two recoil errors and the aggregate mass-ratio error.
    max_u = ratio*(us/s + ur/r + mass_var.sqrt())
    check(uq <= max_u, "first-order covariance bound")
    print(f"  linearized u at most {max_u*10**9:.5f} ppb at fixed marginal errors")
    check(abs(ratio - s/pred) < D("1e-44"), "mass-ratio identity")
    check(D("5.3679") < z < D("5.3681"), "historical residual")
    check(D("2.33") < (ratio-1)*10**9 < D("2.34"), "ppb conversion")
    return ratio
