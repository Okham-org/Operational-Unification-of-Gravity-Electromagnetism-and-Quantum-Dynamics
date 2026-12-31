"""Dimension queries for a known uniform clock operator, single CPU.

Input construction, structural certification and verification are outside
the timed region. Medians are across blocks. Do not use the wall times
as correctness thresholds. All input levels are exact binary64 integers.
"""
import gc
import sys
import os
import platform
from statistics import median
from time import perf_counter_ns

for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
if hasattr(os, "sched_getaffinity"):
    try:
        os.sched_setaffinity(0, {max(os.sched_getaffinity(0))})
    except OSError:
        pass
import numpy as np


def scan(xs):
    seen = []
    for value in xs:
        if value not in seen:
            if len(seen) == 3:
                return 3
            seen.append(value)
    return max(0, len(seen)-1)


def using_set(xs):
    return min(3, len(set(xs))-1)


def profiles(E):
    # L = I - r 11^T. Apply the inverse of diag(1+E*N)-r 11^T
    # by elimination of a scalar, with no dense matrices.
    n = len(E)
    r = 0.5/n
    u = np.zeros_like(E)
    for it in range(24):
        N = np.exp(u)
        X = E*N
        residual = u - r*u.sum() + X
        W = 1/(1+X)
        gain = r/(1-r*W.sum())
        if np.max(np.abs(residual)) <= 2e-14:
            break
        u -= W*(residual + gain*(W @ residual))
    else:
        raise ArithmeticError("Equilibrium residual failed")
    common = N*W*(N + gain*(W @ N))
    fraction = N*W*(X + gain*(W @ X))
    return np.column_stack((N,common,fraction))


def solve_rank(E):
    Y = profiles(E)
    return int(np.linalg.matrix_rank(Y - Y[0], tol=1e-10))


def sample(n, levels):
    # The fourth distinct value, if present, arrives last.
    xs = tuple(float(i % 3 + 1) for i in range(n-1))+(float(levels),)
    E = np.array(xs)
    expected = levels-1
    assert solve_rank(E) == scan(xs) == using_set(xs) == expected
    # Control against a dense response solve on the same input.
    Y = profiles(E)
    N = Y[:,0]
    L = np.eye(n)-0.5/n
    assert np.max(np.abs(L @ np.log(N)+E*N)) < 5e-14
    response = N[:,None]*np.linalg.solve(L+np.diag(E*N),np.column_stack((N,E*N)))
    assert np.max(np.abs(response-Y[:,1:])) < 2e-13
    jobs = [(solve_rank,E,24),(scan,xs,256),(using_set,xs,256)]
    timings = [[],[],[]]
    gc.disable()
    try:
        for i in range(-3,18):
            for j in range(3):
                k = (j+i)%3
                f, arg, reps = jobs[k]
                start = perf_counter_ns()
                for _ in range(reps):
                    actual = f(arg)
                elapsed = perf_counter_ns() - start
                assert actual == expected
                if i >= 0:
                    timings[k].append(elapsed/1000/reps)
    finally:
        gc.enable()
    print(f"{n:4} {levels} {expected}", *(f"{median(x):10.3f}" for x in timings))


def resolution():
    print("Gap      Smallest singular value   Rank at 1e-10   Exact count result")
    for gap in (1., 0.1, 0.01, 0.001):
        xs = tuple(2.5+gap*(i-1.5) for i in range(4))
        E = np.array(xs)
        Y = profiles(E)
        sigma = np.linalg.svd(Y - Y[0],compute_uv=False)[-1]
        print(f"{gap:5g}       {sigma:.4e}                 {solve_rank(E)}                  {scan(xs)}")
        assert scan(xs)==3
    assert solve_rank(E) == 2


if __name__ == "__main__":
    if sys.argv[1:] == ["--resolution"]:
        resolution()
        sys.exit(0)
    print(platform.python_implementation(),platform.python_version(),"NumPy",np.__version__)
    print("Affinity",len(os.sched_getaffinity(0)) if hasattr(os,"sched_getaffinity") else "unknown")
    print("Median microseconds per dimension query, 18 timed blocks, 3 warm-ups")
    print("   n m d   profiles       scan        set")
    for n in (16,64,256):
        for m in (3,4):
            sample(n,m)
