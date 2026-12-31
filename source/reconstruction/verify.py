"""Verify the five reconstruction supplements."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from importlib.util import module_from_spec, spec_from_file_location
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT.parent
# Share the compiler and proof-body audit, keeping the source roots separate.
spec = spec_from_file_location("dynamics_replay", SOURCE / "dynamics" / "verify.py")
builder = module_from_spec(spec)
spec.loader.exec_module(builder)
builder.ROOT = ROOT
require, digest, read = builder.require, builder.digest, builder.read


def inventory():
    manifest = ROOT / "SHA256SUMS"
    files = {str(p.relative_to(ROOT)): p for p in ROOT.rglob("*")
             if p.is_file() and p != manifest}
    for line in read(manifest).splitlines():
        checksum, name = line.split("  ", 1)
        require(name in files and digest(files.pop(name)) == checksum, "Check " + name)
    require(not files, f"Extra files in reconstruction: {sorted(files)}")
    plan = json.loads(read(ROOT / "batches.json"))
    for name, checksum in plan["base_sha256"].items():
        require(digest(SOURCE / name) == checksum, "Check base dependency " + name)
    print("PASS reconstruction checksums and base dependencies", flush=True)
    return plan["batches"]


def source_rows(path):
    body = read(path)
    require(not re.search(r"\b(sorry|axiom|admit|unsafe|native_decide)\b", body), path.name)
    require(re.findall(r"^namespace ([\w.]+)$", body, re.M) == [path.stem], path.name)
    for line, text in enumerate(body.splitlines(), 1):
        m = re.match(r"^theorem ([\w.]+)", text)
        if m:
            yield f"{path.stem}.{m[1]}\t{path.name}\t{line}"


def declarations(folder, batch):
    paths = sorted(folder.glob("*.lean"))
    require({p.stem for p in paths} == set(batch["modules"]), folder.name)
    rows = [row for path in paths for row in source_rows(path)]
    require(read(folder / "roots.tsv").splitlines() == ["name\tsource\tline", *rows], folder.name)
    names = [row.split("\t")[0] for row in rows]
    require(len(names) == len(set(names)) == batch["roots"], folder.name)
    recorded = read(folder / "proofs.txt")
    lines = set(recorded.splitlines())
    printed = set(re.findall(r"'([\w.]+)' (?:does not depend on any axioms|depends on axioms:)", recorded))
    require(set(rows) <= lines and set(names) <= printed, "Check archived roots in " + folder.name)
    require("PASS Lean default kernel replay" in lines, "Check proof log in " + folder.name)
    return names


def prepare(name, batch):
    folder = ROOT / name
    names = declarations(folder, batch)
    samples = json.loads(read(folder / "cases.json"))
    result = subprocess.run([sys.executable, "-B", "checks.py"], cwd=folder, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    require(result.returncode == 0, name + "\n" + result.stderr)
    require(len(samples) == batch["records"] and json.loads(result.stdout) == samples,
            "Finite record discrepancy in " + name)
    print(f"PASS {name} index and {len(samples)} finite records", flush=True)
    return name, batch, names


def check_environment():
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--records-only", action="store_true", help="Skip compilation and kernel replay")
    parser.add_argument("--batch", help="Run one selected batch")
    parser.add_argument("--jobs", type=int, default=1, help="Number of simultaneous batches")
    args = parser.parse_args()
    require(__debug__, "Run Python without optimization")
    require(args.jobs > 0, "Use a positive number of jobs")
    batches = inventory()
    if args.batch:
        require(args.batch in batches, "Choose one of " + ", ".join(batches))
        batches = {args.batch: batches[args.batch]}
    jobs = [prepare(name, spec) for name, spec in batches.items()]
    names = [n for _, _, rows in jobs for n in rows]
    require(len(names) == len(set(names)), "Duplicate theorem name across batches")
    records = sum(info["records"] for _, info, _ in jobs)
    if args.records_only:
        print(f"PASS {records} finite records. Lean replay skipped.")
        return
    check_environment()
    with ThreadPoolExecutor(max_workers=min(len(jobs), args.jobs)) as pool:
        list(pool.map(builder.replay, jobs))
    print(f"PASS {len(jobs)} Lean batches, {len(names)} theorem bodies and {records} finite records")


if __name__ == "__main__":
    main()
