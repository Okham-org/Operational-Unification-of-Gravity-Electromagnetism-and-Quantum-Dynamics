"""Reproduce the two historical gamma-ray comparisons with the standard library."""
from csv import DictReader
from decimal import Decimal as D, getcontext
from math import cos, radians
from pathlib import Path

getcontext().prec = 40
HERE = Path(__file__).parent
# Dewey et al., Eqs. (9)-(10), Tables VII and IX, historical conversion factors.
K, UK = D("0.0013310250506"), D("8.9e-12")  # h/(m_u c) in pm
HC = D("1239841.91")                         # eV pm for display only
E0 = D("661.6")                               # nominal incident energy in Ng, keV


def read(name):
    with (HERE / name).open(encoding="ascii", newline="") as stream:
        return list(DictReader(stream))


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def capture():
    lines = read("capture.csv")
    ref, = (r for r in lines if r["role"] == "reference")
    print("Capture. Inverse transition wavelengths in 1/pm. Residual = observed - predicted.")
    for row in read("mass.csv"):
        name = row["isotope"]
        mass, um = D(row["trap_u"]), D(row["u_trap_u"])
        subset = [r for r in lines if r["isotope"] == name]
        known = [r for r in subset if r["role"] == "debit"]
        test, = (r for r in subset if r["role"] == "reserved")

        def wave(r, key="lambda_trans_pm"):
            return 1 / D(r[key])

        def predict(key):
            return mass/K + wave(ref, key) - sum(wave(r, key) for r in known)

        def u_wave(r):
            return D(r["u_lambda_trans_pm"]) * wave(r)**2

        y = predict("lambda_trans_pm")
        observed = wave(test)
        residual = observed - y
        # The same K multiplies all reciprocal wavelengths. Differentiate once.
        terms = [um/K, mass*UK/K**2] + [u_wave(r) for r in [ref] + known]
        upper_pred = sum(terms)
        upper_res = upper_pred + u_wave(test)
        diag_res = (sum(t*t for t in terms) + u_wave(test)**2).sqrt()
        print(f"{name} y_pred={y:.12f}, y_obs={observed:.12f}, residual={residual:.7E}")
        print(f"  linearized u_obs={u_wave(test):.6E}, u_pred<={upper_pred:.6E}, "
              f"u_res<={upper_res:.6E}, diagonal u_res={diag_res:.6E}")
        print(f"  in historical eV, pred={y*HC:.3f}, obs={observed*HC:.3f}, "
              f"residual={residual*HC:+.3f}, u_res<={upper_res*HC:.3f}")
        raw = wave(test, "lambda_meas_pm") - predict("lambda_meas_pm")
        print(f"  ignoring recoil on all lines gives residual {raw*HC:+.3f} eV")
        check(abs(raw) > 50*upper_res, "recoil sensitivity")
        check((name == "29Si") == (residual < 0), "capture residual sign")
        # Independent arithmetic check of the authors' aggregate comparison.
        g, ug = D(row["aggregate_gamma_u"]), D(row["u_aggregate_gamma_u"])
        published = D(row["published_delta_1e7"])
        u_published = D(row["published_u_delta_1e7"])
        agg = (g-mass)/g * 10**7
        u_agg = ((um/g)**2 + (mass*ug/g**2)**2).sqrt() * 10**7
        check(abs(agg-published) < D(".006") and abs(u_agg-u_published) < D(".006"),
              "Table IX reproduction")
        print(f"  published aggregate (gamma - trap)/gamma x 1e7 = {published} +/- {u_published}")
        print(f"  aggregate minus sum of displayed lines = {((g-mass)/K-residual)*HC:+.3f} eV")


def compton():
    print("Ng coincidence peaks, keV. E0 fixed at 661.6 keV. Published sum errors.")
    print("angle  pred   obs    obs-pred  err_sum  angle_only  span_at_+/-4_deg")
    errors = []
    for row in read("compton.csv"):
        theta = int(row["angle_deg"])
        prediction = E0 - D(row["electron_keV"])
        observed = D(row["photon_keV"])
        u = D(row["err_sum_keV"])
        diff = observed - prediction
        errors.append(diff)
        # Separate free-electron benchmark independent of both peak estimates.
        def free(angle):
            return float(E0)/(1 + float(E0)/511*(1-cos(radians(angle))))
        print(f"{theta:3d} {prediction:7.1f} {observed:6.1f} {diff:7.1f} {u:8.1f} "
              f"{free(theta):10.1f}    [{free(theta+4):.1f}, {free(theta-4):.1f}]")
    check(len(errors) == 7 and all(e < 0 for e in errors), "coincidence deficits")
    print(f"Mean signed residual = {sum(errors)/len(errors):.3f} keV")


if __name__ == "__main__":
    capture()
    compton()
