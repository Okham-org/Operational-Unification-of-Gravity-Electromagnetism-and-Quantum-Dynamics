"""Optional, machine-dependent projectile microbenchmark. Run as a script.

Only the first seven VIDEO rows calibrate the motion. Four measured test x
values are repeated solely for timing. No timings enter the data analysis.
"""
import gc
import os
from pathlib import Path
import runpy
from statistics import median, quantiles
import sys
from time import perf_counter_ns

ROUNDS = 24
N = 65_536  # scalar queries per block, always a multiple of four


def load_data():
    base = Path(__file__).resolve().parent
    for folder in (base, base.parent / 'examples', base.parent / 'release' / 'examples'):
        source = folder / 'observable_tests.py'
        if source.is_file():
            return runpy.run_path(str(source))['VIDEO']
    raise FileNotFoundError('Place observable_tests.py beside this script or in ../examples.')


def compile_quadratic(params):
    a, b, c, v, x0 = params
    inverse = 1.0 / v
    A = a * inverse * inverse
    B0 = b * inverse
    d = A * x0
    return A, B0 - 2.0 * d, c - x0 * (B0 - d)


def via_time(params, xs):
    a, b, c, v, x0 = params
    for x in xs:
        t = (x - x0) / v
        y = (a * t + b) * t + c
    return y


def via_reciprocal(params, xs):
    a, b, c, inverse, x0 = params
    for x in xs:
        t = (x - x0) * inverse
        y = (a * t + b) * t + c
    return y


def horner(params, xs):
    # Classical elimination and relational evaluation use this same routine.
    A, B, C = params
    for x in xs:
        y = (A * x + B) * x + C
    return y


def setup(params, repetitions):
    for _ in repetitions:
        coeffs = compile_quadratic(params)
    return coeffs


def main():
    # Bound this process alone. The timings use scalar Python floats.
    pinned = False
    if hasattr(os, 'sched_getaffinity') and hasattr(os, 'sched_setaffinity'):
        try:
            os.sched_setaffinity(0, {max(os.sched_getaffinity(0))})
            pinned = len(os.sched_getaffinity(0)) == 1
        except OSError:
            pass
    for key in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS'):
        os.environ[key] = '1'
    import numpy as np

    t, x, y = load_data().T
    t = t[:7] - t[0]
    v, x0 = map(float, np.polyfit(t, x[:7], 1))
    a, b, c = map(float, np.polyfit(t, y[:7], 2))
    if v <= 0:
        raise ValueError('This example requires a positive horizontal speed.')
    original = (a, b, c, v, x0)
    fast = (a, b, c, 1.0 / v, x0)
    compiled = compile_quadratic(original)
    test_x = tuple(map(float, x[7:]))
    if len(test_x) != 4 or N % 4:
        raise ValueError('The benchmark expects four test coordinates.')
    xs = test_x * (N // 4)
    jobs = [
        ('Time, division', via_time, original, xs),
        ('Time, reciprocal', via_reciprocal, fast, xs),
        ('Horner, also classical', horner, compiled, xs),
        ('Setup per compilation', setup, original, range(N)),
    ]
    outputs = np.array([[fn(p, (q,)) for q in test_x] for _, fn, p, _ in jobs[:3]])
    gap = np.max(abs(outputs - outputs[0]))
    if gap > 1e-12 or not np.isfinite(gap):
        raise ArithmeticError('Predictions disagree.')
    print('Python', sys.implementation.name, sys.version.split()[0], 'NumPy', np.__version__)
    print('One logical CPU pinned:', pinned)
    print(f'Maximum prediction difference = {gap:.4g} m')
    print(f'Fixed-fit test RMSE = {1000 * np.sqrt(np.mean((outputs[0] - y[7:])**2)):.4f} mm')
    print(f'{ROUNDS} measured rounds, {N:,} scalar evaluations per block, cyclic order')
    samples = [[] for _ in jobs]
    gc.disable()
    try:
        # Four initial rounds warm up all paths. Rotation balances block positions.
        for r in range(-4, ROUNDS):
            for j in range(len(jobs)):
                i = (r + j) % len(jobs)
                _, function, params, inputs = jobs[i]
                start = perf_counter_ns()
                function(params, inputs)
                elapsed = perf_counter_ns() - start
                if r >= 0:
                    samples[i].append(elapsed / N)
    finally:
        gc.enable()
    print('Median [10th, 90th percentiles] across block means, ns per operation')
    for (name, *_), values in zip(jobs, samples):
        deciles = quantiles(values, n=10, method='inclusive')
        print(f'{name:24s} {median(values):.2f} [{deciles[0]:.2f}, {deciles[-1]:.2f}]')
    for i in (0, 1):
        saves = [x - y for x, y in zip(samples[i], samples[2])]
        savings = median(saves)
        ratios = [x / y for x, y in zip(samples[i], samples[2])]
        print(f'{jobs[i][0]} / Horner, median paired ratio {median(ratios):.3f}')
        if savings > 0:
            # Charge the entire preparation loop and ignore reciprocal preparation.
            print(f'Estimated setup break-even = {median(samples[3]) / savings:.2f} queries')
        else:
            print('No positive median saving for this baseline.')


if __name__ == '__main__':
    main()
