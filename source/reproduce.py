"""Reproduce the public numerical calculations without the optional Lean toolchain."""
from pathlib import Path
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
NUMBER = re.compile(r"(?<![\w.])[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?(?![\w.])")


def compare(actual, target, allow_roundoff=False):
    expected = target.read_text(encoding="utf-8")
    if actual == expected:
        return
    if allow_roundoff and NUMBER.sub("@", actual) == NUMBER.sub("@", expected):
        a, b = NUMBER.findall(actual), NUMBER.findall(expected)
        if len(a) == len(b) and all(x == y or (
                re.search("[eE.]", y) and re.search("[eE.]", x)
                and math.isfinite(float(x)) and math.isfinite(float(y))
                and math.isclose(float(x), float(y), rel_tol=1e-12, abs_tol=0.0))
                for x, y in zip(a, b)):
            print(f"  {target.name} agrees to relative tolerance 1e-12")
            return
    raise ValueError(f"Result differs from {target}. Check the documented dependency versions.")


def run(folder):
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONUTF8="1",
               OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1", OMP_NUM_THREADS="1")
    env.pop("PYTHONOPTIMIZE", None)
    env["PATH"] = str(Path(sys.executable).parent) + os.pathsep + env["PATH"]
    count = 0

    def check(file, *args, reference=None, approximate=False):
        nonlocal count
        cmd = ["bash"] if file.endswith(".sh") else [sys.executable, "-B"]
        proc = subprocess.run([*cmd, file, *args], cwd=folder, env=env, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if proc.returncode:
            raise RuntimeError(f"{file} failed\n{proc.stdout}")
        if reference:
            compare(proc.stdout, folder/reference, approximate)
        count += 1
        return proc.stdout

    report = check("exchange/verify.sh", "--audit")
    print(*report.splitlines()[-2:], sep="\n", flush=True)
    for name in ("clocks", "comparisons", "cos", "em", "experiment", "figures",
                 "geometry", "hidden_cycle", "network", "observable_tests",
                 "quant", "rel", "thermo"):
        check(f"examples/{name}.py", reference=f"checks/{name}.txt", approximate=True)
    check("benchmark/dimension.py", "--resolution", reference="checks/resolution.txt")
    check("interference/checks.py", reference="interference/checks.txt")
    check("precision/precision.py", reference="precision/results.txt")
    print("Examples, finite controls, interferometry, resolution and precision passed.", flush=True)

    for folder_name in ("dynamics", "reconstruction", "reconstruction/relational-gravity",
                        "reconstruction/relational-compatibility"):
        check(f"{folder_name}/verify.py", "--records-only")
    check("measures/verify.py", "--records-only", "--symbolic")
    for group in ("geometry", "extension", "compatibility", "normalization"):
        check(f"{group}/verify.py", "--index", reference=f"{group}/roots.tsv")
    print("Dynamics, reconstruction, tensor calculations and proof inventories passed.", flush=True)

    check("geometry/check.py", reference="geometry/numerical.txt", approximate=True)
    check("geometry/predictions.py", reference="geometry/predictions.txt", approximate=True)
    for name in ("CurvatureFamily", "scans", "order_family", "electric_pair", "infer"):
        check(f"extension/{name}.py", reference=f"extension/{name}.txt", approximate=True)
    for name in ("trajectories", "phasecheck", "scancheck", "rational", "newton", "benchmark", "jointcheck"):
        if "PASS" not in check(f"compatibility/{name}.py"):
            raise ValueError(f"Missing control result in {name}")
    for name in ("crosscheck", "phasecheck"):
        check(f"normalization/{name}.py")
    print("Geometry, compatibility, scaling and phase controls passed.")
    for name in ("observations", "checks", "metrology", "protocol_checks", "short_scan"):
        check(f"joint/{name}.py")
    print("Joint field and clock calculations passed. The combined records are synthetic.")
    check("response/contrasts.py", reference="response/contrasts.txt")
    print("Source response, clock and mathematical comparisons passed.")
    check("observations/clocks/controls.py", reference="observations/clocks/controls.tsv")
    gravity = check("observations/gravity/verify.py", "--controls")
    if "PASS 6 independent numerical controls" not in gravity.splitlines():
        raise ValueError(f"Incomplete gravity checks\n{gravity}")
    print("Clock reference table and six gravity controls passed.")
    bridge = check("observations/bridge/controls.py")
    if "PASS synthetic clock and curvature comparisons" not in bridge.splitlines():
        raise ValueError(f"Incomplete clock and curvature checks\n{bridge}")
    print(bridge.strip())
    for study in ("controls", "heterogeneous", "crosschecks", "pulses"):
        check(f"finite/{study}.py", reference=f"finite/{study}.txt")
    print("Finite resolution, shared calibration, optics and pulse controls passed.")
    for study in ("controls", "torque", "flight"):
        check(f"radiation/{study}.py", reference=f"radiation/{study}.txt")
    print("Radiation, torque, finite tides and propulsion checks passed.")
    for study in ("identify", "revision", "square", "cube"):
        check(f"arm/{study}.py")
    print("Transfer, revision, harmonic and arm arithmetic checks passed.")
    print(f"PASS {count} commands. Formal compilation and machine-dependent benchmarks are separate.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O.")
    with tempfile.TemporaryDirectory(prefix="foundations-") as work:
        run(shutil.copytree(ROOT, Path(work)/"study",
                            ignore=shutil.ignore_patterns("__pycache__", ".lake", ".git", "*.olean", "*.ilean")))
