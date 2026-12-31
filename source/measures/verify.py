"""Check the inventory, repeat simulations, and replay the selected Lean proofs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
COUNTS = dict(ClockSpacing=6, LinearFluidInvariant=4, Radial=20,
              RadiationInvariant=4, StateShape=6)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return path.read_text(encoding="utf-8")


def manifest():
    rows = sorted(p for p in ROOT.iterdir() if p.is_file() and p.name != "SHA256SUMS")
    return "".join(f"{digest(p)}  {p.name}\n" for p in rows)


def inventory():
    require({p.stem for p in ROOT.glob("*.lean")} == COUNTS.keys(), "Check module list")
    names = []
    lines = ["name\tsource\tline"]
    sources = []
    for stem, count in COUNTS.items():
        path = ROOT / (stem + ".lean")
        source = read(path)
        require(not re.search(r"\b(sorry|axiom|admit|unsafe|native_decide)\b", source),
                "Check " + path.name)
        require(re.findall(r"^namespace (\w+)$", source, re.M) == [stem], "Namespace: " + stem)
        roots = [(i, m.group(1)) for i, line in enumerate(source.splitlines(), 1)
                 if (m := re.match(r"^theorem ([\w.]+)", line))]
        require(len(roots) == count, "Count: " + stem)
        for i, short in roots:
            name = stem + "." + short
            names.append(name)
            lines.append(f"{name}\t{path.name}\t{i}")
        sources.append(f"{stem} {count} {digest(path)}")
    require(len(names) == len(set(names)), "Duplicate declaration")
    return names, "\n".join(lines)+"\n", "\n".join(sources)+"\n"


def check_reports(report, names):
    ids = re.findall(r"'([\w.]+)' (?:does not depend on any axioms|depends on axioms:)", report)
    require(sorted(ids) == sorted(names), "Incomplete axiom reports")
    for group in re.findall(r"depends on axioms: \[(.*?)\]", report, re.S):
        used = {a.strip() for a in group.split(",")}
        require(used <= ALLOWED, f"Unexpected axioms {used - ALLOWED}")


def records(symbolic):
    tasks = {"check_radial.py": "radial.txt", "check_state.py": "state.json"}
    if symbolic:
        tasks.update({"curvature.py": "curvature.txt", "linear_metric.py": "linear_metric.log"})
    for script, output in tasks.items():
        actual = subprocess.check_output([sys.executable, "-B", script], cwd=ROOT, text=True)
        require(actual == read(ROOT/output), f"Output changed: {script}. Check dependency versions.")
        print(f"PASS {script} reproduced {output}", flush=True)
    require(len(read(ROOT/"radial.txt").splitlines()) == 17, "Radial data length")
    states = json.loads(read(ROOT/"state.json"))
    require(len(states) == 4 and all(len(k["windows"]) == 5 for k in states),
            "Expected four preparations and five windows each")


# Shared export format and checks follow the accompanying dynamics verifier.
def inspect_export(path, names):
    ids, missing, axioms = {0: ""}, set(names), set()
    with path.open("rb") as stream:
        require(json.loads(next(stream))["meta"]["format"]["version"] == "3.2.0",
                "Unexpected Lean export format")
        for line in stream:
            if line.startswith(b'{"in":'):
                node = json.loads(line)
                edge = node.get("str") or node["num"]
                prefix = ids[edge["pre"]]
                ids[node["in"]] = (prefix + "." if prefix else "") + str(edge.get("str", edge.get("i")))
            elif line.startswith(b'{"thm":'):
                record = json.loads(line)["thm"]
                require("value" in record, "Missing proof body")
                missing.discard(ids[record["name"]])
            elif line.startswith(b'{"axiom":'):
                axioms.add(ids[json.loads(line)["axiom"]["name"]])
    require(not missing, f"Missing export roots: {sorted(missing)}")
    require(axioms <= ALLOWED, f"Unexpected axioms: {sorted(axioms - ALLOWED)}")
    return sorted(axioms)


def replay(names):
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    require("version 4.38.0-rc2," in version, version)
    print(version, flush=True)
    paths = os.environ.get("LEAN_PATH", "").split(os.pathsep)
    require(all(Path(p).is_absolute() for p in paths), "Supply absolute Mathlib paths in LEAN_PATH")
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    required = 400000 * 1024
    require(hard < 0 or hard >= required, "Need a stack hard limit of at least 400000 KiB")
    if 0 <= soft < required:
        resource.setrlimit(resource.RLIMIT_STACK, (required, hard))
    with tempfile.TemporaryDirectory(prefix="measurements-") as directory:
        work = Path(directory)
        env = dict(os.environ, LEAN_PATH=str(work) + os.pathsep + os.environ["LEAN_PATH"])
        options = dict(cwd=work, env=env)
        for stem in COUNTS:
            path = ROOT / (stem+".lean")
            (work/path.name).write_bytes(path.read_bytes())
            cmd = ["lean", "-j2", "-DwarningAsError=true", "-o", stem+".olean", path.name]
            result = subprocess.run(cmd, stdout=subprocess.PIPE, text=True, **options)
            require(result.returncode == 0, path.name + "\n" + result.stdout)
            print(f"PASS compiled {path.name}", flush=True)
        (work/"Selected.lean").write_text(
            "".join("import "+s+"\n" for s in COUNTS), encoding="utf-8")
        subprocess.run(["lean", "-j2", "-o", "Selected.olean", "Selected.lean"], check=True, **options)
        (work/"Check.lean").write_text(
            "import Selected\n"+"".join("#print axioms "+n+"\n" for n in names), encoding="utf-8")
        report = subprocess.check_output(["lean", "-j2", "Check.lean"], text=True, **options)
        check_reports(report, names)
        terms = work/"terms.ndjson"
        with terms.open("wb") as stream:
            subprocess.run(["leanexport", "Selected", "--", *names], stdout=stream, check=True, **options)
        axioms = inspect_export(terms, names)
        verdict = subprocess.check_output(["leanchecker", "--from-export", terms.name],
                                          text=True, stderr=subprocess.STDOUT, **options).strip()
        print(verdict, flush=True)
        print(f"PASS measures default Lean kernel replay of {len(names)} bodies. Axioms {axioms}", flush=True)
    return report + f"\nBodies {len(names)} Axioms {axioms}\n{verdict}\nPASS Lean default kernel replay\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--records-only", action="store_true", help="Skip Lean compilation and replay")
    parser.add_argument("--symbolic", action="store_true", help="Also run both SymPy 1.13.1 derivations")
    args = parser.parse_args()
    require(__debug__, "Run Python without optimization")
    require(manifest() == read(ROOT/"SHA256SUMS"), "Input checksums changed")
    names, index, sources = inventory()
    require(index == read(ROOT/"roots.tsv"), "Check line index")
    archived = read(ROOT/"proofs.txt")
    check_reports(archived, names)
    require(archived.startswith(index+"\n"+sources+"\n") and
            archived.endswith("PASS Lean default kernel replay\n"), "Check archived proof log")
    print(f"PASS measures checksums, {len(names)} indexed declarations and proof log", flush=True)
    records(args.symbolic)
    if not args.symbolic:
        print("SymPy derivations skipped. Use --symbolic to run them.", flush=True)
    if args.records_only:
        print("Lean replay skipped.")
    else:
        replay(names)


if __name__ == "__main__":
    main()
