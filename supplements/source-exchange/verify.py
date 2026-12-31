"""Rebuild the radiation and exchange supplement and audit its theorem dependencies."""
from pathlib import Path
import os
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
LIBRARIES = (HERE, HERE/"prior")
BASE = ("MatchedSource", "FieldExistence", "SharedBudget", "CommonWork",
         "BoundaryTest", "ThreeRoutes", "ExchangeSpan", "FourReadings", "FieldTransfer")
ROOTS = ("BeamScale", "ComovingSource", "GeometricBalance", "CompositionLimits",
         "Incoming", "ReceivingShell", "AnyDirection", "Leakage", "RadiationMix", "PulseBridge", "ShellWindow", "Joined", "StaticEnds", "Precision")
LEAN = os.environ.get("LEAN","lean")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def check(work):
    env = os.environ.copy()
    libs = env.get("LEAN_PATH","")
    if not libs or any(not Path(p).is_absolute() for p in libs.split(os.pathsep)):
        raise ValueError("Set LEAN_PATH to absolute compiled Mathlib and dependency paths")
    env["LEAN_PATH"] = str(work)+os.pathsep+libs
    def run(*args, source=None):
        p = subprocess.run([LEAN,"-j2","-s65536",*args], cwd=work, env=env,
                           input=source,capture_output=True,text=True,timeout=600)
        log=p.stdout+p.stderr
        if p.returncode or "sorryAx" in log or "uses 'sorry'" in log:
            raise RuntimeError(log)
        return log.strip()
    print(run("--version"))
    built, active, names = set(), set(), []
    def build(mod):
        if mod in built or mod.split(".")[0] in {"Mathlib","Std","Lean","Init"}:
            return
        if mod in active:
            raise ValueError("Cyclic imports at "+mod)
        active.add(mod)
        file=Path(*mod.split(".")).with_suffix(".lean")
        candidates=[d/file for d in LIBRARIES if (d/file).is_file()]
        if len(candidates)!=1:
            raise ValueError(f"Expected one public file for {mod}, got {len(candidates)}")
        src=candidates[0]
        body=src.read_text()
        for dep in re.findall(r"^import\s+([\w.]+)",body,re.M):
            build(dep)
        (work/file).parent.mkdir(exist_ok=True,parents=True)
        shutil.copyfile(src,work/file)
        opts=["-DwarningAsError=true"]
        if mod in ROOTS:
            if re.search(r"\b(axiom|admit|sorry|unsafe|native_decide|sorryAx)\b",body):
                raise ValueError("Review proof token in "+mod)
            ns,=re.findall(r"^namespace ([\w.]+)",body,re.M)
            found=re.findall(r"^(?:theorem|lemma) ([\w.]+)",body,re.M)
            if not found:
                raise ValueError(mod)
            names.extend(ns+"."+x for x in found)
        run(*opts,"-o",str(file.with_suffix(".olean")),str(file))
        built.add(mod)
        active.remove(mod)
        print("Checked",mod,flush=True)
    for name in BASE + ROOTS:
        build(name)
    src="".join("import "+s+"\n" for s in ROOTS)+"".join("#print axioms "+t+"\n" for t in names)
    log=run("-DwarningAsError=true","--stdin",source=src)
    for t in names:
        if f"'{t}' does not depend on any axioms" in log:
            continue
        a=re.search(re.escape(f"'{t}'")+r" depends on axioms: \[(.*?)\]",log)
        if not a or set(a[1].split(", "))-ALLOWED:
            raise ValueError(t)
    print(log)
    print(f"PASS {len(built)} modules, {len(names)} new theorems.")

if __name__=="__main__":
    with tempfile.TemporaryDirectory(prefix="exchange-") as work:
        check(Path(work))
