"""J. J. Thomson, XL. Cathode Rays, Philosophical Magazine, series 5,
44(269), 293-316 (1897), pp. 307-310. doi:10.1080/14786449708621070
https://staff.emu.edu.tr/huriyegursel/en/Documents/J.%20J.%20Thomson%201897.pdf#page=18

Run with Python 3 and NumPy. Use the original electromagnetic units.
For a fixed electric field F and observed angle theta, predict the
magnetic field H required to obtain the same deflection. Fit only the
aluminium cathode rows. The last two platinum observations, made with
air, are held out. The last trial also changed the vapour treatment.
No tabulated inferred mass-to-charge ratio or speed enters the fit.
"""
import numpy as np

# Angle theta = first column / 110. Next columns are F / 10^10 and H.
# Interaction length L = 5 cm in all seven rows, original p. 309.
data = np.array([
    [8.0, 1.5, 5.5],   # air
    [9.5, 1.5, 5.4],   # air
    [13., 1.5, 6.6],   # air
    [9.0, 1.5, 6.3],   # hydrogen
    [11., 1.5, 6.9],   # carbon dioxide
    [6.0, 1.8, 5.0],   # air, platinum
    [7.0, 1.0, 3.6],   # air, platinum
])


def compare():
    theta = data[:, 0] / 110
    field = data[:, 1]*1e10
    measured = data[:, 2]
    length = 5.0
    x = np.sqrt(field*theta)
    slope = (x[:5] @ measured[:5])/(x[:5] @ x[:5])
    mu = length*slope**2
    # Eliminated formula compared with explicit reconstruction of
    # longitudinal speed v, exposure duration tau, and matched field H.
    direct = slope*x
    v = np.sqrt((length/mu)*field/theta)
    tau = length/v
    via_time = mu*theta/tau
    np.testing.assert_allclose(direct, via_time, atol=1e-12, rtol=0)
    error = direct[5:] - measured[5:]
    print("slope sqrt(mu/L)", slope)
    print("mu in historical units", mu)
    print("Pt rows: measured H, predicted H, residual")
    print(np.column_stack((measured[5:], direct[5:], error)))
    print("Pt field RMSE", np.sqrt(np.mean(error**2)))
    print("Pt mean absolute percentage error", 100*np.mean(np.abs(error/measured[5:])))
    print("Fixed-fit agreement within 1e-12 in historical field units.")
    print("Per-observation scalar operations with constants precomputed")
    print("explicit: two multiplications, three divisions, one square root")
    print("reduced:  two multiplications, zero divisions, one square root")


if __name__ == "__main__":
    compare()

