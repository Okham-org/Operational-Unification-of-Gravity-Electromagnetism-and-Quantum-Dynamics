"""Verify the bundled local Lean developments in an empty build directory."""
from pathlib import Path
import argparse, csv, hashlib, json, os, re, resource, subprocess, tempfile
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
root = Path(__file__).resolve().parent
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--replay", action="store_true", help="Export theorem bodies and run leanchecker")
cli.add_argument("--jobs", type=int, default=1, help="Number of parallel compiler processes")
args = cli.parse_args()
def check(ok, msg):
    if not ok:
        raise SystemExit(msg)
check(args.jobs >= 1, "Use a positive job count")
check(os.environ.get("LEAN_PATH"), "Provide a built Mathlib environment on LEAN_PATH. See README.")
version = subprocess.check_output(["lean", "--version"], text=True).strip()
check("version 4.38.0-rc2," in version, version)
print(version, flush=True)
src = {'.'.join(p.relative_to(root).with_suffix('').parts): p for p in
       list(root.glob('*.lean'))+list((root/'Principios').glob('*.lean'))}
deps = {}
check(len(src) == 141, "Wrong module inventory")
for k, path in src.items():
    text = path.read_text(encoding="utf-8")
    check(not re.search(r'\b(sorry|axiom|admit|unsafe|native_decide)\b',text), 'Inspect '+k)
    deps[k] = {n for n in re.findall(r"^import\s+(\S+)", text, re.M)
               if not n.startswith('Mathlib') and n != 'Lean'}
    check(deps[k] <= src.keys(), 'Unknown dependency of '+k)
with (root/"roots.tsv").open(encoding="utf-8") as f:
    rows = list(csv.DictReader(f, delimiter="\t"))
names = [r["name"] for r in rows]
check(len(set(names)) == len(names) == 1448, "Wrong export root inventory")
for r in rows:
    ln = (root/r["source"]).read_text(encoding="utf-8").splitlines()[int(r["line"])-1]
    check(ln.split()[:2] == ["theorem", r["name"].split(".")[-1]], "Line mismatch for "+r["name"])
allowed = {"Classical.choice", "propext", "Quot.sound"}

def inspect_export(path, names):
    ids, missing, axioms = {0: ""}, set(names), set()
    with path.open("rb") as f:
        check(json.loads(next(f))["meta"]["format"]["version"] == "3.2.0", "Unexpected export format")
        for line in f:
            if line.startswith(b'{"in":'):
                obj = json.loads(line)
                part = obj.get("str") or obj["num"]
                prefix = ids[part["pre"]]
                ids[obj["in"]] = (prefix + "." if prefix else "") + str(part.get("str", part.get("i")))
            elif line.startswith(b'{"thm":'):
                theorem = json.loads(line)["thm"]
                check("value" in theorem, "Missing proof body")
                missing.discard(ids[theorem["name"]])
            elif line.startswith(b'{"axiom":'):
                axioms.add(ids[json.loads(line)["axiom"]["name"]])
    check(not missing, f"Missing export roots {missing}")
    check(axioms <= allowed, f"Unexpected exported axioms {axioms - allowed}")
    print("Exported theorem bodies matched", len(names))
    print("Exported axioms", ", ".join(sorted(axioms)), flush=True)

def main(work):
    (work / "Principios").mkdir(exist_ok=True)
    env = dict(os.environ,LEAN_PATH=str(work)+os.pathsep+os.environ['LEAN_PATH'])
    lean = ["lean","-j2"]
    def compile_one(k):
        stem = src[k].relative_to(root)
        cmd = lean + (["-DwarningAsError=true"] if stem.name in ['Alternative.lean', 'Balance.lean', 'Boundary.lean', 'Cases.lean', 'CenteredColumns.lean', 'Chebyshev.lean', 'Circle.lean', 'Classification.lean', 'Clock.lean', 'ClockAndPhase.lean', 'ClockGeometry.lean', 'ClockGradient.lean', 'Conjugate.lean', 'Continuity.lean', 'Contrast.lean', 'Contrasts.lean', 'Coupling.lean', 'DimensionLaw.lean', 'EdgeTrace.lean', 'Envelope.lean', 'Exchange.lean', 'FixedProbe.lean', 'ForgetOrigin.lean', 'Freedom.lean', 'Ground.lean', 'Higher.lean', 'Interaction.lean', 'Joint.lean', 'Kernel.lean', 'Link.lean', 'Loop.lean', 'Minimum.lean', 'Modes.lean', 'Observable.lean', 'Obstruction.lean', 'PathWork.lean', 'PhysicalTests.lean', 'Profile.lean', 'Protocol.lean', 'RateTest.lean', 'Reading.lean', 'Readout.lean', 'Realization.lean', 'Release.lean', 'Response.lean', 'Rigidity.lean', 'Scale.lean', 'Scan.lean', 'Selection.lean', 'SingleLoad.lean', 'SingleShape.lean', 'Site.lean', 'Source.lean', 'Sphere.lean', 'Step.lean', 'Synthesis.lean', 'Transform.lean', 'Transport.lean', 'Unified.lean', 'Uniform.lean', 'Weight.lean', 'Criterion.lean', 'Diagnosis.lean', 'Controls.lean', 'Recoding.lean', 'Inventory.lean', 'Thermal.lean', 'Unification.lean', 'Dissipation.lean', 'ProbeTests.lean'] else []) + ["-o",work/stem.with_suffix(".olean"),stem]
        result = subprocess.run(cmd,cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if result.returncode:
            print(result.stdout,flush=True)
            result.check_returncode()
        return k
    done = set()
    running = {}
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while len(done) != len(src):
            ready = [k for k in sorted(src) if k not in done and k not in running and deps[k] <= done]
            for k in ready[:args.jobs-len(running)]:
                running[k] = pool.submit(compile_one,k)
            check(running, "Circular dependencies")
            for future in wait(list(running.values()),return_when=FIRST_COMPLETED).done:
                k = future.result()
                done.add(k)
                del running[k]
                print("Compiled", k, flush=True)
    print("Compiled local modules",len(done),flush=True)
    jobs = min(6,args.jobs,len(names))
    def report(i):
        stem = "Selected" if i==0 else "Report"+str(i)
        lines = ["import "+x for x in sorted(src)] + ["#print axioms "+n for n in names[i::jobs]]
        (work/(stem+".lean")).write_text("\n".join(lines)+"\n", encoding="utf-8")
        cmd=lean+(["-o",stem+".olean"] if i==0 else [])+[stem+".lean"]
        result=subprocess.run(cmd,cwd=work,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if result.returncode:
            print(result.stdout,flush=True)
            result.check_returncode()
        return result.stdout
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        output = "\n".join(pool.map(report, range(jobs)))
    print(output,flush=True)
    found = re.findall(r"'([\w.]+)' (?:does not depend on any axioms|depends on axioms: \[(.*?)\])", output, re.S)
    check(sorted(n for n,ds in found)==sorted(names),"Incomplete axiom report")
    for n,ds in found:
        check(not ds or set(ds.split(", "))<=allowed,"Unexpected axiom for "+n)
    print("Axiom reports matched",len(names),flush=True)
    if args.replay:
        replay(work, env)

def replay(work, env):
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    if 0 <= soft < 409600000:
        resource.setrlimit(resource.RLIMIT_STACK, (409600000, hard))
    export = work/"selected.ndjson"
    with export.open("wb") as fd:
        subprocess.run(["leanexport","Selected","--",*names],env=env,cwd=work,stdout=fd,check=True)
    h = hashlib.sha256()
    with export.open("rb") as f:
        for chunk in iter(lambda: f.read(1048576), b""):
            h.update(chunk)
    print("Export bytes", export.stat().st_size,"SHA256",h.hexdigest(),flush=True)
    inspect_export(export,names)
    subprocess.run(["leanchecker","--from-export",export.name],cwd=work,env=env,check=True)
    print("PASS Lean default kernel replay")

with tempfile.TemporaryDirectory(prefix="relational-") as tmp:
    main(Path(tmp))
