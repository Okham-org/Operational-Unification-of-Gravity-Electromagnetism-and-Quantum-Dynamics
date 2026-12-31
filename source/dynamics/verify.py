"""Replay the selected dynamics proofs and independently check the finite records."""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = Path(__file__).resolve().parent
BASE = ROOT.parent / "lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return path.read_text(encoding="utf-8")


def inventory():
    manifest = ROOT / "SHA256SUMS"
    files = {str(p.relative_to(ROOT)): p for p in ROOT.rglob("*")
             if p.is_file() and p != manifest}
    for line in read(manifest).splitlines():
        checksum, name = line.split("  ", 1)
        require(name in files and digest(files.pop(name)) == checksum, "Check " + name)
    require(not files, f"Extra files in dynamics: {sorted(files)}")
    plan = json.loads(read(ROOT / "batches.json"))
    for name, checksum in plan["base_sha256"].items():
        require(digest(BASE / name) == checksum, "Check base dependency " + name)
    print("PASS dynamics checksums and base dependencies", flush=True)
    return plan["batches"]


def inspect_batch(name, batch):
    folder = ROOT / name
    with (folder / "roots.tsv").open(encoding="utf-8") as file:
        rows = list(csv.DictReader(file, delimiter="\t"))
    names = [row["name"] for row in rows]
    require(len(names) == len(set(names)) == batch["roots"], "Wrong roots in " + name)
    recorded = read(folder / "proofs.txt")
    modules = batch["modules"]
    require({p.stem for p in folder.glob("*.lean")} == set(modules), "Check modules in " + name)
    for module in modules:
        path = folder / (module + ".lean")
        text = read(path)
        require(not re.search(r"\b(sorry|axiom|admit|unsafe|native_decide)\b", text), "Check " + path.name)
        declared = {number: theorem.group(1)
                    for number, line in enumerate(text.splitlines(), 1)
                    if (theorem := re.match(r"^theorem ([\w.]+)", line))}
        subset = [row for row in rows if row["source"] == path.name]
        require(len(declared) == len(subset) and set(declared) == {int(r["line"]) for r in subset},
                "Check line index for " + path.name)
        for row in subset:
            local = declared[int(row["line"])]
            require(row["name"] == local or row["name"].endswith("." + local), "Check " + row["name"])
        require(f"{module} {len(subset)} {digest(path)}" in recorded.splitlines(),
                "Archived source digest mismatch for " + path.name)
    printed = set(re.findall(r"'([\w.]+)' (?:does not depend on any axioms|depends on axioms:)", recorded))
    require(set(names) <= printed and "PASS Lean default kernel replay" in recorded,
            "Archived proof log incomplete for " + name)
    data = json.loads(read(folder / "cases.json"))
    require(len(data.get("cases", data)) == batch["records"], "Wrong case count for " + name)
    result = subprocess.run([sys.executable, "-B", "checks.py"], cwd=folder, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    require(result.returncode == 0, name + "\n" + result.stderr)
    require(json.loads(result.stdout) == data, "Finite record discrepancy for " + name)
    print(f"PASS {name} indices and {batch['records']} archived finite records", flush=True)
    return names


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


def replay(job):
    name, batch, names = job
    groups = list(batch["imports"].items()) + [(name, batch["modules"])]
    with tempfile.TemporaryDirectory(prefix="relational-") as directory:
        work = Path(directory)
        env = dict(os.environ, LEAN_PATH=str(work) + os.pathsep + os.environ["LEAN_PATH"])
        options = dict(cwd=work, env=env, check=True)
        for group, modules in groups:
            source = BASE if group == "lean" else ROOT / group
            for module in modules:
                stem = module.replace(".", "/")
                filename = stem + ".lean"
                target = work / filename
                require(not target.exists(), "Duplicate local module " + module)
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes((source / filename).read_bytes())
                flags = [] if group == "lean" else ["-DwarningAsError=true"]
                subprocess.run(["lean", "-j2", *flags, "-o", stem + ".olean", filename], **options)
            print(f"{name} compiled {len(modules)} modules from {group}", flush=True)
        (work / "Selected.lean").write_text(
            "".join("import " + module + "\n" for module in batch["modules"]), encoding="utf-8")
        subprocess.run(["lean", "-j2", "-o", "Selected.olean", "Selected.lean"], **options)
        (work / "Check.lean").write_text(
            "import Selected\n" + "".join("#print axioms " + n + "\n" for n in names), encoding="utf-8")
        report = subprocess.run(["lean", "-j2", "Check.lean"], text=True,
                                stdout=subprocess.PIPE, **options).stdout
        printed = re.findall(r"'([\w.]+)' (?:does not depend on any axioms|depends on axioms:)", report)
        require(sorted(printed) == sorted(names), "Wrong axiom reports for " + name)
        terms = work / "terms.ndjson"
        with terms.open("wb") as file:
            subprocess.run(["leanexport", "Selected", "--", *names], stdout=file, **options)
        axioms = inspect_export(terms, names)
        subprocess.run(["leanchecker", "--from-export", terms.name], **options)
        print(f"PASS {name} default Lean kernel replay of {len(names)} bodies. Axioms {axioms}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--records-only", action="store_true", help="Skip compilation and kernel replay")
    parser.add_argument("--batch", help="Check just the named batch")
    parser.add_argument("--jobs", type=int, default=1, help="Number of simultaneous batches")
    args = parser.parse_args()
    require(__debug__, "Run Python without optimization")
    require(args.jobs > 0, "Use a positive number of jobs")
    batches = inventory()
    if args.batch:
        require(args.batch in batches, "Choose one of " + ", ".join(batches))
        batches = {args.batch: batches[args.batch]}
    jobs = [(name, info, inspect_batch(name, info)) for name, info in batches.items()]
    names = [n for _, _, rows in jobs for n in rows]
    require(len(names) == len(set(names)), "Duplicate theorem name across batches")
    records = sum(info["records"] for _, info, _ in jobs)
    if args.records_only:
        print(f"PASS {records} finite records. Lean replay skipped.")
        return
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    require("version 4.38.0-rc2," in version, version)
    print(version, flush=True)
    paths = os.environ.get("LEAN_PATH", "").split(os.pathsep)
    require(all(Path(p).is_absolute() for p in paths), "Supply absolute Mathlib dependencies in LEAN_PATH")
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    required = 400000 * 1024
    require(hard < 0 or hard >= required, "Need a stack hard limit of at least 400000 KiB")
    if 0 <= soft < required:
        resource.setrlimit(resource.RLIMIT_STACK, (required, hard))
    if args.jobs == 1 or len(jobs) == 1:
        for job in jobs:
            replay(job)
    else:
        with ThreadPoolExecutor(max_workers=min(len(jobs), args.jobs)) as pool:
            list(pool.map(replay, jobs))
    print(f"PASS {len(jobs)} Lean batches, {len(names)} theorem bodies and {records} finite records")


if __name__ == "__main__":
    main()
