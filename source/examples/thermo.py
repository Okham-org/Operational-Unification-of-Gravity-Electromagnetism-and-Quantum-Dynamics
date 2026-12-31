"""Paired cooling curves. Run with Python 3 and NumPy.

Elizabeth Gieseking, Newton's Law of Cooling: An Experimental Investigation.
University of Georgia, EMAT 6680, Fall 2014, Exploration 12, first table.
https://jwilson.coe.uga.edu/EMAT6680Fa2014/Gieseking/Exploration%2012/Newton%27s%20Law%20of%20Cooling.htm

The readings were taken in sequence within each round and reported to
whole degrees. This retrospective check estimates no uncertainty model.
The two calibration strategies have different least-squares objectives.
Only the 800 mL reading is supplied at each test point. Measured elapsed
time specifies the split and is used only in the two-rate calibration.
"""
import numpy as np

# Elapsed minutes and water temperatures (deg C) for 100, 300, 800 mL.
data = np.array([
    [0, 100, 100, 100],
    [1, 95, 95, 96],
    [2, 82, 91, 95],
    [3, 79, 87, 92],
    [4, 74, 84, 90],
    [5, 70, 81, 88],
    [6, 67, 78, 85],
    [7, 65, 76, 83],
    [8, 61, 73, 80],
    [9, 59, 71, 78],
    [10, 57, 70, 76],
    [11, 56, 68, 75],
    [12, 54, 66, 74],
    [13, 52, 64, 73],
    [14, 51, 63, 71],
    [15, 50, 61, 70],
    [16, 49, 60, 68],
    [17, 48, 58, 66],
    [18, 47, 58, 66],
    [19, 45, 56, 65],
    [20, 45, 55, 63],
    [21, 44, 55, 62],
    [22, 43, 54, 61],
    [23, 42, 53, 60],
    [24, 42, 52, 60],
    [25, 41, 51, 59],
    [26, 41, 50, 58],
    [27, 40, 49, 56],
    [28, 39, 48, 56],
    [29, 38, 48, 55],
    [30, 38, 47, 54],
    [31, 38, 46, 53],
    [32, 38, 46, 52],
    [33, 37, 45, 52],
    [34, 36, 45, 51],
    [35, 36, 45, 50],
    [40, 34, 42, 47],
    [45, 33, 40, 45],
    [50, 31, 38, 43],
    [55, 30, 37, 41],
    [60, 29, 36, 40],
], dtype=float)


def slope(x, y):
    """Least-squares slope with fixed zero intercept."""
    return float((x @ y)/(x @ x))


def rmse(e):
    return float(np.sqrt(np.mean(e**2)))


def compare(minutes, ambient=23.0):
    t, a, b, reference = data.T
    fit = (t > 0) & (t <= minutes)
    test = t > minutes
    span = 100.0 - ambient
    x = np.log((reference - ambient)/span)
    kx = -slope(t[fit], x[fit])
    assert kx > 0
    results = []
    for volume, target in [(100, a), (300, b)]:
        y = np.log((target - ambient)/span)
        ky = -slope(t[fit], y[fit])
        beta = slope(x[fit], y[fit])
        inferred_minutes = -x[test]/kx
        via_time = ambient + span*np.exp(-ky*inferred_minutes)
        reduced = ambient + span*np.exp((ky/kx)*x[test])
        np.testing.assert_allclose(via_time, reduced, atol=1e-12, rtol=0)
        direct = ambient + span*np.exp(beta*x[test])
        scores = [rmse(p - target[test]) for p in (direct, via_time)]
        results.append(scores)
        print(f"{minutes:2.0f} {sum(fit):3d} {sum(test):3d} {volume:5d} {beta:8.5f} "
              f"{ky/kx:9.5f} {scores[0]:10.5f} {scores[1]:12.5f}")
    return results


if __name__ == "__main__":
    assert data.shape == (41, 4)
    print("end fit test    mL     beta     ky/kx  direct_RMSE  inverse_RMSE (deg C)")
    for cutoff in (15, 20, 25, 30, 35):
        compare(cutoff)
    print("Fixed-fit elimination agrees with inversion within 1e-12 deg C.")
    assert data[17, 3] == data[18, 3] and data[17, 1] != data[18, 1]
    print("Same recorded 800 mL temperature, different 100 mL readings")
    print(data[[17, 18]][:, [0, 3, 1]])

