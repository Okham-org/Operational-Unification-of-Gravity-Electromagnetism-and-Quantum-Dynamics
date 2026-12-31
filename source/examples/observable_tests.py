"""Two exploratory checks of Principle VI in On the Relational Foundations of Physical Reality.

Run with Python 3 and NumPy. No downloads or generated files are needed.
The sources are public transcriptions. Rounding and experimental errors
are present. The splits are retrospective, with no claim of preregistration.

Projectile: WPI PH-111X E23, slide 48, Tracker screenshot, BallTossOut.mov.
https://bpb-us-w2.wpmucdn.com/wp.wpi.edu/dist/7/497/files/2024/07/Lab-1-PH-111X-E23.pdf#page=48
Classical model: https://openstax.org/books/university-physics-volume-1/pages/4-3-projectile-motion

Chemistry: W. E. Stewart and J. P. Sørensen, Technometrics 23 (1981),
Example 2, Table 4, experiments 1–16, based on Fuguitt and Hawkins.
https://www.stat.cmu.edu/technometrics/80-89/VOL-23-02/v2302131.pdf#page=7
Only A (alpha-pinene) and E (dimer) are used. Yields are normalized
weight percentages. Avoid the imputed pyronene values. Measurements in
a composition are correlated. No error model or new physical law is fitted.
"""

import numpy as np


# Seconds, horizontal position in metres, height in metres.
VIDEO = np.array([
    [0.132, 0.000,  0.000],
    [0.198, 0.113,  0.133],
    [0.264, 0.227,  0.224],
    [0.330, 0.341,  0.269],
    [0.396, 0.455,  0.272],
    [0.462, 0.570,  0.230],
    [0.528, 0.686,  0.144],
    [0.594, 0.802,  0.01229],
    [0.660, 0.919, -0.164],
    [0.726, 1.039, -0.387],
    [0.792, 1.161, -0.658],
])

# Minutes, alpha-pinene, dimer. All feeds are alpha-pinene.
# Average experiments 1 and 2, equal-weight replicates at 1,230 min.
LOW = np.array([
    [ 1230, (88.3 + 88.2)/2, (2.2 + 1.3)/2],
    [ 3060, 76.4,  2.8],
    [ 4920, 64.8,  5.8],
    [ 7800, 50.3,  9.3],
    [10680, 37.5, 12.0],
    [15030, 25.9, 17.0],
    [22620, 14.0, 21.0],
    [36420,  4.5, 25.7],
])
HIGH = np.array([
    [ 440, 86.6,  0.6],
    [ 825, 75.0,  1.6],
    [1200, 66.0,  3.4],
    [1500, 59.4,  5.1],
    [2040, 48.9,  8.3],
    [3060, 32.8, 13.8],
    [6060, 11.5, 22.5],
])


def rmse(residual):
    return float(np.sqrt(np.mean(np.square(residual))))


def projectile():
    """Both forecasts receive the same held-out x, never the held-out t or y."""
    t, x, y = VIDEO.T
    t = t - t[0]
    print("Projectile. Height RMSE in mm at the observed horizontal position")
    print("train  test  direct_y(x)  via_inverse_x(t)")
    for n in range(3, len(x)):
        direct = np.poly1d(np.polyfit(x[:n], y[:n], 2))
        vx, x0 = np.polyfit(t[:n], x[:n], 1)
        time_height = np.poly1d(np.polyfit(t[:n], y[:n], 2))
        dx = x[n:]
        if vx <= 0:
            raise ValueError("Horizontal displacement must increase in this example")
        via_time = time_height((dx - x0) / vx)
        # Exact elimination at fixed coefficients, without a second fit.
        a, b, c = time_height.c
        reduced = np.poly1d([a / vx**2, b/vx - 2*a*x0/vx**2,
                             c - b*x0/vx + a*(x0/vx)**2])
        np.testing.assert_allclose(reduced(dx), via_time, atol=1e-12, rtol=0)
        # A separate direct fit has a different least-squares objective.
        print(f"{n:5} {len(dx):5} {1000*rmse(direct(dx)-y[n:]):12.3f}"
              f" {1000*rmse(via_time-y[n:]):17.3f}")
        if n == 7:
            print("  direct coefficients (x², x, 1)", direct.c)
            print("  eliminated coefficients        ", reduced.c)
    print("Fixed-fit elimination agrees with evaluation via time within 1e-12 m.")


def interpolate(u, axis, values):
    if not np.all(np.diff(axis) > 0):
        raise ValueError("Non-monotone reference")
    if np.min(u) < axis[0] or np.max(u) > axis[-1]:
        raise ValueError("Extrapolation excluded")
    return np.interp(u, axis, values)


def chemistry():
    """Calibrate only at 189.5 C. Test the same product curve at 204.5 C."""
    t, a, d = LOW.T
    th, ah, dh = HIGH.T
    s, sh = 100 - a, 100 - ah
    # Positive conversion is the internal reference. No kinetics are assumed.
    predicted = interpolate(sh, s, d)
    # This two-stage route uses the time coordinates of the reference series.
    # It must reproduce the one-stage route under piecewise linear interpolation.
    matched_time = interpolate(sh, s, t)
    via_time = interpolate(matched_time, t, d)
    np.testing.assert_allclose(via_time, predicted, atol=1e-12, rtol=0)
    error = predicted - dh
    print("\nDimer transfer from 189.5 C to 204.5 C. Normalized weight percentages")
    print("min_high  conversion  matched_min_low  predicted  observed  error_pp")
    for row in zip(th, sh, matched_time, predicted, dh, error):
        print("{:8.0f} {:11.1f} {:16.1f} {:10.3f} {:9.1f} {:+9.3f}".format(*row))
    print(f"MAE {np.mean(abs(error)):.3f} pp. RMSE {rmse(error):.3f} pp.")
    print(f"Mean signed error {np.mean(error):+.3f} pp.")
    # Any common nondecreasing dimer vs conversion curve has a worst-case
    # discrepancy of at least half the largest order reversal, treating
    # conversion as exact. This diagnostic is independent of interpolation.
    order = np.argsort(np.r_[s, sh])
    u, v = np.r_[s, sh][order], np.r_[d, dh][order]
    gap, i, j = max((v[i] - v[j], i, j) for i in range(len(u))
                    for j in range(len(u)) if u[i] < u[j])
    print(f"Largest reversal: ({u[i]:.2f}, {v[i]:.2f}) to ({u[j]:.2f}, {v[j]:.2f}).")
    print(f"Lower bound on maximum absolute error under monotonicity: {gap/2:.3f} pp.")


if __name__ == "__main__":
    projectile()
    chemistry()
