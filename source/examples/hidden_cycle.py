#!/usr/bin/env python3
"""Two uncoupled rigid-rod pendulums released together from rest.

Time is measured in units of sqrt(L_A/g). The angles below are measured
from the downward vertical. All computations use Python's standard library.
Run with: python3 hidden_cycle.py
"""

from math import cos, degrees, pi, radians, sin, sqrt

A, B = radians(60), radians(120)
LENGTH_RATIO = 4.0  # L_A / L_B
OMEGA = sqrt(LENGTH_RATIO)  # small-amplitude frequency of B relative to A


def period(amplitude, omega):
    """T = 4 K(sin(amplitude/2)) / omega, using the arithmetic-geometric mean."""
    a, b = 1.0, cos(amplitude / 2)
    while a - b > 1e-15:
        a, b = (a + b) / 2, sqrt(a * b)
    return 2 * pi / (a * omega)


def evolve(angle, omega, duration, steps):
    """Classical RK4 for angle' = v, v' = -omega**2 sin(angle)."""
    def acc(x):
        return -(omega**2) * sin(x)

    v = 0.0
    h = duration / steps
    for _ in range(steps):
        k1, l1 = v, acc(angle)
        k2, l2 = v + h * l1 / 2, acc(angle + h * k1 / 2)
        k3, l3 = v + h * l2 / 2, acc(angle + h * k2 / 2)
        k4, l4 = v + h * l3, acc(angle + h * k3)
        angle += h * (k1 + 2 * k2 + 2 * k3 + k4) / 6
        v += h * (l1 + 2 * l2 + 2 * l3 + l4) / 6
    return degrees(angle), v


def main():
    ta, tb = period(A, 1.0), period(B, OMEGA)
    print(f"L_A/L_B = {LENGTH_RATIO:g}, omega_B/omega_A = {OMEGA:g}")
    print(f"T_A = {ta:.12f}, T_B = {tb:.12f}, T_A/T_B = {ta/tb:.12f}")
    print("Angles in degrees. N is the number of steps per period of A.")
    print("     N          A(T_A)          B(T_A)         B(2T_A)   max change in B")
    previous = None
    for n in (256, 512, 1024, 2048, 4096):
        a, v = evolve(A, 1.0, ta, n)
        b1, _ = evolve(B, OMEGA, ta, n)
        b2, _ = evolve(B, OMEGA, 2 * ta, 2 * n)
        delta = max(abs(b1 - previous[0]), abs(b2 - previous[1])) if previous else None
        change = f"{delta:.3e}" if previous else "   -"
        print(f"{n:6d} {a:15.10f} {b1:15.10f} {b2:15.10f} {change:>17}")
        previous = (b1, b2)
    # Refinement is a diagnostic, not a rigorous bound on the integration error.
    if abs(a - degrees(A)) > 1e-8 or abs(v) > 1e-8 or delta > 1e-6:
        raise ArithmeticError("Return of A or convergence check failed.")
    # In this autonomous model, doubling omega is equivalent to doubling time.
    control, _ = evolve(B, 2 * OMEGA, ta, 2 * n)
    if abs(control - b2) > 1e-8:
        raise ArithmeticError("Frequency scaling check failed.")


if __name__ == "__main__":
    main()
