"""Dimensionless protocol in QuantumScale.lean and FringeBridge.lean.

External use: build Readings from independent calibrated data and pass the
first zero spacing to forecast. Only compare takes the second spacing.
Both spacings are in clock periods, omega * spacing / (2*pi). Supply Decimal
or exact decimal strings for weak signals. No tabulated Newton constant,
source mass or second scan enters the forecast.

Running this file uses synthetic data exclusively. Ideal point probabilities
stand in for a balanced detector. The tolerances check numerical calculations,
not experimental significance or the feasibility of resolving the signals.
"""
from cmath import exp
from dataclasses import dataclass, replace
from decimal import Decimal as D, localcontext
from math import hypot, pi

PI = D("3.141592653589793238462643383279502884197169399375105820974944592307816406286208998628034825342117")
PRECISION = 90


def number(value):
    out = D(str(value))
    if not out.is_finite():
        raise ValueError("Nonfinite reading")
    return out


@dataclass(frozen=True)
class Readings:
    """Positive alpha, u=r_A F/c, v=ell F/c, b=r_B/r_A>1 and spin ratio chi.

    d is the signed net transfer at infinity in h F units. Each of x and y
    has two signed components in h/(2e) units in the same transverse basis.
    """
    alpha: D
    u: D
    v: D
    b: D
    chi: D
    d: D
    x: tuple[D, D]
    y: tuple[D, D]

    def __post_init__(self):
        for name in ("alpha", "u", "v", "b", "chi", "d"):
            object.__setattr__(self, name, number(getattr(self, name)))
        for name in ("x", "y"):
            p, q = getattr(self, name)
            object.__setattr__(self, name, (number(p), number(q)))
        if min(self.alpha, self.u, self.v, self.chi) <= 0 or self.b <= 1 or self.d == 0:
            raise ValueError("Invalid scale, exterior radii or transfer")
        if self.x == (0, 0) or self.y == (0, 0) or self.x == self.y:
            raise ValueError("Blind or degenerate flux pair")


def field(data):
    """The simultaneous rotation must preserve norm. Report its residual."""
    x0, x1 = data.x
    y0, y1 = data.y
    X, Y = x0*x0 + x1*x1, y0*y0 + y1*y1
    J = (x0-y0)**2 + (x1-y1)**2
    return data.alpha * data.v**2 * data.chi * J / (PI * X**2), Y/X - 1


def compact(b, spacing):
    p = number(spacing)
    if p <= 0:
        raise ValueError("A consecutive-zero spacing must be positive")
    # R^2 - 1 = 2/p + 1/p^2 avoids subtracting nearly equal numbers.
    excess = (2 + 1/p) / p
    return b * excess / (2 * (b-1 + b*excess))


def spacing_from_compact(b, z):
    if not 0 < z < D("0.5"):
        raise ValueError("Predicted state outside the positive static exterior")
    excess = 2*z*(b-1) / (b*(1-2*z))
    return (1 + (1+excess).sqrt()) / excess


def forecast(data, first_spacing, *, norm_tolerance="1e-14"):
    """Predict the second spacing. Choose norm_tolerance for the measurement."""
    with localcontext() as ctx:
        ctx.prec = PRECISION
        strength, norm_error = field(data)
        if abs(norm_error) > number(norm_tolerance):
            raise ValueError("Incompatible transverse norms")
        z1 = compact(data.b, first_spacing)
        z2 = z1 + data.d * strength / data.u
        return spacing_from_compact(data.b, z2)


def compare(data, first_spacing, second_spacing, *, norm_tolerance="1e-14"):
    """Return observed / predicted change minus one and independent checks.

    No acceptance threshold for experimental agreement is assumed.
    """
    with localcontext() as ctx:
        ctx.prec = PRECISION
        predicted = forecast(data, first_spacing, norm_tolerance=norm_tolerance)
        strength, norm_error = field(data)
        delta = compact(data.b, second_spacing) - compact(data.b, first_spacing)
        clock = data.u * delta / data.d
        return dict(field=strength, clock=clock, delta=delta,
                    relative_residual=clock/strength - 1,
                    norm_residual=norm_error, predicted_spacing=predicted)


def contrast(p0, p90):
    """Modulation depth from two balanced probabilities at 0 and pi/2."""
    if not (0 <= p0 <= 1 and 0 <= p90 <= 1):
        raise ValueError("Detector probabilities must lie in [0,1]")
    return hypot(2*p0-1, 2*p90-1)


def detector_spacing(zeta, b, offset, flux_phase, baseline):
    """Simulated two-level detector. Locate two successive zeros numerically.

    Dwell t and offset are in periods. The simulated compactness is used only
    for generating the independent scans. The locator does not use a forecast.
    The fixed sampling interval is intended only for the test cases below.
    """
    ratio = ((1-2*zeta/b)/(1-2*zeta))**0.5

    def depth(t):
        delay = (ratio-1)*t + offset

        def prob(beta):
            def port(level):
                angle = beta + flux_phase - 2*pi*(baseline+level)*delay
                return abs((1+exp(1j*angle))/2)**2
            return (port(0)+port(1))/2

        return contrast(prob(0), prob(pi/2))

    step = 0.125
    zeros = []
    left, middle = depth(0), depth(step)
    for i in range(2, 2001):
        right = depth(i*step)
        if left > middle <= right:
            lo, hi = (i-2)*step, i*step
            for _ in range(85):
                a, b1 = (2*lo+hi)/3, (lo+2*hi)/3
                if depth(a) < depth(b1):
                    hi = b1
                else:
                    lo = a
            t = (lo+hi)/2
            if depth(t) < 1e-11:
                zeros.append(t)
                if len(zeros) == 2:
                    return number(zeros[1] - zeros[0])
        left, middle = middle, right
    raise ArithmeticError("Two consecutive zeros not resolved")


def check(actual, target, tolerance="1e-11"):
    actual, target = number(actual), number(target)
    scale = abs(target) if target else D(1)
    if abs(actual-target) > number(tolerance)*scale:
        raise ArithmeticError((actual, target, tolerance))


def synthetic():
    print("SYNTHETIC ONLY. Numerical checks of ideal, calibrated inputs.")
    # Choose illustrative dimensionless parameters. Neither alpha nor the
    # compactnesses represent measured properties of a physical system.
    data = Readings(1/D(137), 8, 2*PI.sqrt(), "2.5", "0.5", "13.7", (1, 0), (0, 1))
    first = detector_spacing(0.10, 2.5, 0.11, 0.29, 1.6)
    predicted = forecast(data, first)
    withheld = detector_spacing(0.15, 2.5, -0.07, 2.71, 1.6)
    check(withheld, predicted)
    check(detector_spacing(0.15, 2.5, 0.03, -0.6, 4.1), withheld)
    observed = compare(data, first, withheld)
    check(observed["relative_residual"], 0)
    check(observed["delta"], "0.05")
    check(forecast(replace(data, d=-data.d), withheld), first)
    print(f"PASS two quadratures. First {first:.10f}, forecast {predicted:.10f}, "
          f"held out {withheld:.10f} clock periods. Reverse transfer also matches.")

    wrong_scan = detector_spacing(0.16, 2.5, 0.0, 0.29, 1.6)
    wrong = compare(data, first, wrong_scan)
    check(wrong["relative_residual"], "0.2")
    for factor in map(D, ("0.01", "3", "1000")):
        scaled = replace(data, u=data.u*factor, v=data.v*factor, d=data.d/factor)
        for scan in (withheld, wrong_scan):
            base = compare(data, first, scan)
            alt = compare(scaled, first, scan)
            for name in ("field", "clock"):
                check(alt[name], base[name]*factor**2, "1e-78")
            check(alt["predicted_spacing"], predicted, "1e-78")
            check(alt["relative_residual"] - base["relative_residual"], 0, "1e-78")
    print("PASS 3 reference changes. Inconsistent second scan gives +20% residual.")

    def biased(s, t):
        x, y = [tuple(s*value for value in pair) for pair in (data.x, data.y)]
        return compare(replace(data, x=x, y=y, d=t*data.d), first, withheld)
    gain = D("1.1")
    check(biased(gain, 1)["relative_residual"], "0.21")
    check(biased(1, gain)["relative_residual"], -1/D(11))
    check(biased(gain, gain**2)["relative_residual"], 0)
    print("PASS +10% flux gain gives +21% residual. +10% energy gives -9.09%. "
          "A +21% energy bias hides the +10% flux gain.")

    for changes in (dict(x=(0, 0)), dict(y=data.x), dict(d=0),
                    dict(y=(0, "0.9")), dict(d=-100)):
        try:
            forecast(replace(data, **changes), first)
        except ValueError:
            continue
        raise ArithmeticError(f"Unusable record accepted: {changes}")
    check(contrast(0.5, 0.5), 0)
    check(contrast(0.5, 1), 1)
    print("PASS blind flux, zero transfer, norm and exterior controls. "
          "One port setting alone cannot identify a visibility zero.")

    # Tiny algebraic contrast, well below binary64 resolution about z1.
    # This checks arithmetic only, not the precision of any real instrument.
    tiny = replace(data, d=D("2.74e-65"))
    z1, z2 = D("1e-30"), D("1e-30") + D("1e-67")
    p, q = [spacing_from_compact(tiny.b, z) for z in (z1, z2)]
    if float(p) != float(q):
        raise ArithmeticError("Expected coincident binary64 spacings")
    check(compare(tiny, p, q)["delta"], "1e-67", "1e-49")
    check(compare(tiny, p, q)["relative_residual"], 0, "1e-49")
    print("PASS 90-digit arithmetic resolves synthetic delta=1e-67. "
          "Binary64 rounds the two input spacings to the same value.")


if __name__ == "__main__":
    with localcontext() as context:
        context.prec = PRECISION
        synthetic()
