#!/usr/bin/env python3
"""Check the three gravity studies together in a fresh Lean environment."""
from pathlib import Path
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
GROUPS = (
    ("base", 0, "Modelos ResponseLaw ResponseNetwork RadialGravity ClockSimilarity"),
    ("uniqueness", 83, "Shell UniversalCoupling MetricTest RadiationTest Counterexample Anchor Rigidity PowerSelection Joint PhysicalLink"),
    ("exchange", 103, "Exchange Matter Beam Flux ExteriorField Komar Cases Tests Active Layers Resolution"),
    ("resolution", 94, "Hierarchy Cost Sky Waves Window Band Ledger RosenTrace FrameCheck"),
)
CONTROLS = ("uniqueness", "metric", "sky", "frame", "waves", "windows")
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def verify_inputs():
    manifest = HERE / "inputs.sha256"
    files = set()
    for line in manifest.read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        path = HERE / name
        require(path.resolve().is_relative_to(HERE), f"Invalid file {name}")
        require(hashlib.sha256(path.read_bytes()).hexdigest() == digest, f"Changed input {name}")
        files.add(name)
    expected = {f"{folder}/{name}.lean" for folder, _, names in GROUPS for name in names.split()}
    expected.update(f"controls/{name}.py" for name in CONTROLS)
    require(expected == files, "Wrong set of inputs")
    print(f"PASS {len(files)} input hashes", flush=True)


def controls():
    for name in CONTROLS:
        print(f"\nControl {name}", flush=True)
        subprocess.run([sys.executable, "-IB", str(HERE / "controls" / (name + ".py"))],
                       check=True, cwd=HERE)
    print(f"PASS {len(CONTROLS)} independent numerical controls", flush=True)


def verify_lean(temp):
    env = os.environ.copy()
    paths = env.get("LEAN_PATH", "").split(os.pathsep)
    paths = [str(Path(p).resolve()) for p in paths if p]
    require(paths, "Export LEAN_PATH with the prebuilt Mathlib library and its dependencies")
    env["LEAN_PATH"] = os.pathsep.join([str(temp)] + paths)
    lean = shutil.which("lean")
    require(lean, "Place Lean on PATH")

    def run(*args):
        process = subprocess.run([lean, *args], env=env, cwd=temp, text=True, encoding="utf-8",
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        require(process.returncode == 0, process.stdout)
        return process.stdout

    print(run("--version").strip(), flush=True)
    modules, names = [], []
    for group, count, listing in GROUPS:
        start = len(names)
        for mod in listing.split():
            require(mod not in modules, f"Repeated module {mod}")
            modules.append(mod)
            src = HERE / group / (mod + ".lean")
            source = src.read_text(encoding="utf-8")
            require(not re.search(r"\b(sorry|admit|unsafe|axiom|native_decide)\b", source), f"Review {mod}")
            shutil.copyfile(src, temp / src.name)
            run("-j2", "-DwarningAsError=true", "-o", mod + ".olean", src.name)
            if group != "base":
                require(re.findall(r"^namespace (.*)$", source, re.M) == [mod], f"Check namespace {mod}")
                names.extend(mod + "." + n for n in re.findall(r"^(?:theorem|lemma)\s+(\S+)", source, re.M))
        require(len(names) - start == count, f"Wrong theorem count in {group}")
        print(f"Compiled {group} ({len(listing.split())} modules, {count} new statements)", flush=True)
    require(len(names) == len(set(names)) == 280, "Repeated or missing statements")
    test = "".join(f"import {m}\n" for m in modules) + "".join(f"#print axioms {n}\n" for n in names)
    (temp / "StudyAudit.lean").write_text(test, encoding="utf-8")
    rows = run("-j2", "-DwarningAsError=true", "StudyAudit.lean").splitlines()
    require(len(rows) == len(names), "Unexpected audit length")
    for name, row in zip(names, rows):
        require(row.startswith(f"'{name}' "), row)
        if "does not depend on any axioms" not in row:
            match = re.search(r"depends on axioms: \[(.*?)\]", row)
            require(match and set(match[1].split(", ")) <= ALLOWED, row)
        print(row)
    print("PASS 280 distinct statements in 30 study modules and 5 supporting modules")


if __name__ == "__main__":
    require(sys.argv[1:] in ([], ["--controls"]), "Usage: python3 verify.py [--controls]")
    verify_inputs()
    controls()
    if not sys.argv[1:]:
        with tempfile.TemporaryDirectory() as work:
            verify_lean(Path(work))

