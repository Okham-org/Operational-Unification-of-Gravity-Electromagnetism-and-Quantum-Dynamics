"""Reproduce the joint protocol calculations and Lean proofs offline."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
FULL = HERE.parent
COMPACT = HERE / "prior"
ROOTS = ("ShortScan", "Degrees")
MODULES = frozenset("""
    Comparison CrossOrbit Degrees FieldBridge FluxClosure FluxPairs Forecast
    FringeBridge GainTest JointProtocol JointTests Periods QuantumScale ShortScan
    StaticField StaticRoute
""".split())
NUMERIC = ("observations", "checks", "metrology", "protocol_checks", "short_scan")
EXTERNAL = {"Mathlib", "Std", "Lean", "Init"}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def filename(module):
    return Path(*module.split(".")).with_suffix(".lean")


def sources():
    """Topological order with a unique file for each non-library import."""
    folders = [COMPACT] if COMPACT.is_dir() else [
        FULL / "normalization" / "prior", FULL / "normalization", FULL / "measures"
    ]
    order, active = {}, set()

    def visit(name):
        if name in order:
            return
        if name in active:
            raise ValueError(f"Cyclic import involving {name}")
        active.add(name)
        bases = [HERE] if name in MODULES else folders
        matches = [base / filename(name) for base in bases if (base / filename(name)).is_file()]
        if len(matches) != 1:
            raise ValueError(f"Expected one source for {name}, found {len(matches)}")
        path = matches[0]
        code = path.read_text(encoding="utf-8")
        for dep in re.findall(r"^import\s+([\w.]+)", code, re.M):
            if dep.split(".")[0] not in EXTERNAL:
                visit(dep)
        order[name] = path
        active.remove(name)

    for name in ROOTS:
        visit(name)
    if MODULES.difference(order):
        raise ValueError("Missing modules: " + ", ".join(sorted(MODULES.difference(order))))
    return order


def dependencies():
    for name, path in sources().items():
        if name not in MODULES:
            dest = COMPACT / filename(name)
            print(path.relative_to(FULL).as_posix(), dest.relative_to(FULL).as_posix(), sep="\t")


def numerics():
    for stem in NUMERIC:
        print(f"\n{stem}.py", flush=True)
        subprocess.run([sys.executable, "-E", "-B", f"{stem}.py"], cwd=HERE, check=True)
    print(f"PASS {len(NUMERIC)} numerical programs", flush=True)


def audit(log, names):
    for name in names:
        line = "'" + name + "'"
        if line + " does not depend on any axioms" in log:
            continue
        found = re.search(re.escape(line) + r" depends on axioms: \[([^\]]*)\]", log)
        if not found or set(found[1].split(", ")) - ALLOWED:
            raise ValueError(f"Unexpected or missing axiom report for {name}")


def formal(out):
    lean = os.environ.get("LEAN", "lean")
    if os.sep in lean:
        lean = str(Path(lean).resolve())
    libs = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out)] + libs))

    def run(args, data=None):
        result = subprocess.run([lean, "-j2", "-DwarningAsError=true", *args],
                                cwd=out, env=env, input=data, text=True, timeout=600,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = result.stdout
        if result.returncode or "sorryAx" in log or "warning:" in log:
            raise RuntimeError(log or f"Lean returned {result.returncode}")
        return log

    print(run(["--version"]).strip(), flush=True)
    order = sources()
    names = []
    for i, (name, path) in enumerate(order.items(), 1):
        code = path.read_text(encoding="utf-8")
        if name in MODULES:
            if re.search(r"\b(sorry|admit|axiom|unsafe)\b", code):
                raise ValueError(f"Forbidden keyword in {name}")
            spaces = re.findall(r"^namespace (\w+)", code, re.M)
            decls = re.findall(r"^(?:theorem|lemma)\s+([\w.]+)", code, re.M)
            if spaces != [name] or not decls:
                raise ValueError(f"Unexpected namespace or declarations in {name}")
            names.extend(f"{name}.{d}" for d in decls)
        file = filename(name)
        (out / file).parent.mkdir(parents=True, exist_ok=True)
        (out / file).write_text(code, encoding="utf-8")
        print(f"{i}/{len(order)} {name}", flush=True)
        run(["-o", str(file.with_suffix(".olean")), str(file)])
    imports = "".join(f"import {m}\n" for m in ROOTS)
    audit(run(["--stdin"], imports + "".join(f"#print axioms {n}\n" for n in names)), names)
    print(f"PASS combined imports, {len(MODULES)} joint modules, "
          f"{len(order)-len(MODULES)} prerequisites, {len(names)} audited declarations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--numeric-only", action="store_true", help="run only the five Python programs")
    mode.add_argument("--lean-only", action="store_true", help="rebuild and audit only the Lean proofs")
    mode.add_argument("--dependencies", action="store_true", help="list prerequisite source and compact paths as TSV")
    args = parser.parse_args()
    if args.dependencies:
        dependencies()
        return
    if not args.lean_only:
        numerics()
    if not args.numeric_only:
        with tempfile.TemporaryDirectory(prefix="joint-") as work:
            formal(Path(work))


if __name__ == "__main__":
    main()

