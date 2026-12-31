#!/usr/bin/env python3
"""Conventional controls for two historical experiments. Run offline.

The two routines use only independently supplied inputs. The measured
responses enter the score after the conventional prediction is complete.
See Sources.md for provenance, normalizations and model assumptions.
"""
from math import sqrt
from statistics import mean

# Galileo, MS Gal. 72, f. 116v. All heights and ranges in punti.
TABLE = 828
RELEASES = (300, 600, 800, 1000)
RANGES = (800, 1172, 1328, 1500)
PUNTO = 0.000938   # m, Breiland's approximate historical scale
G0 = 9.80665       # m/s², nominal standard gravity

# Joule, first water series, mean of 40 runs. Falling mass and
# independently assessed opposing force expressed in grains.
GRAIN = 0.00006479891  # kg
INCH = 0.0254          # m
FALLING = 406152
RESISTANCE = (2955 + 3055) / 2 - 168
FALL = 1260.248        # inches, total descent per run, averaged
WATER_EQ = 93229.7 + 2430.2 + 1810.3  # grains of water equivalent
CP = 4184.0            # J/(kg K), nominal, not fitted
RAW_RISE = 0.575250    # °F
CORRECTED_RISE = 0.563209  # °F, as corrected by Joule


def launch(height, table, inertia=2/5):
    """Rolling speed from torque and acceleration, then ballistic flight."""
    # The incline angle cancels between acceleration and path length.
    v = sqrt(2 * G0 * height * PUNTO / (1 + inertia))
    flight = sqrt(2 * table * PUNTO / G0)
    return v * flight / PUNTO


def stir(resistance):
    """Net mechanical work and the calorimetric first law."""
    mass = FALLING * GRAIN
    distance = FALL * INCH
    work = mass * G0 * distance
    pulley = resistance * GRAIN * G0 * distance
    capacity = WATER_EQ * GRAIN * CP
    rise_kelvin = (work - pulley) / capacity
    return work, pulley, capacity*5/9, rise_kelvin*9/5


def main():
    print("Galileo. Punti. Signed errors are prediction minus observation.")
    print("H  observed  rolling  error  sliding")
    for height, observed in zip(RELEASES, RANGES):
        predicted = launch(height, TABLE)
        print(f"{height} {observed} {predicted:.6f} {predicted-observed:+.6f} "
              f"{launch(height,TABLE,0):.6f}")
    for label, inertia in [("rolling", 2/5), ("sliding", 0)]:
        errors = [launch(h, TABLE, inertia)-d for h, d in zip(RELEASES, RANGES)]
        print(f"{label} MAE={mean(map(abs, errors)):.6f} "
              f"RMSE={sqrt(mean(e**2 for e in errors)):.6f} punti")
    print("Joule. First series. One aggregate comparison.")
    work, loss, slope, rise = stir(RESISTANCE)
    print(f"gross={work:.9f} J   resistance={loss:.9f} J   "
          f"capacity={slope:.9f} J/degF")
    print(f"rise={rise:.9f} degF   raw={RAW_RISE:.6f} degF   "
          f"corrected={CORRECTED_RISE:.6f} degF")
    for label, obs in [("raw", RAW_RISE), ("corrected", CORRECTED_RISE)]:
        print(f"vs {label} {rise-obs:+.9f} degF   {100*(rise/obs-1):+.6f}%")
    print(f"ignoring resistance {stir(0)[-1]:.9f} degF")


if __name__ == "__main__":
    main()
