"""Rebuild all modules in a clean directory and audit every named theorem."""
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT=Path(__file__).resolve().parent
LEAN=os.environ.get("LEAN","lean")
PREVIOUS="Modelos ArithmeticSide Readout OperationalFreedom Separation".split()
NEW=("ExactArea TightMesh MissingIndex ShaSide Ordinary389 HiddenKernel TorsionProbes "
     "OrderedProbe LocalGrid Parity389 JointCriterion").split()
ORDER=PREVIOUS+NEW
ALLOWED={"propext","Classical.choice","Quot.sound"}

def check(work):
    env=os.environ.copy()
    libs=env.get("LEAN_PATH","")
    if not libs or any(not Path(p).is_absolute() for p in libs.split(os.pathsep)):
        raise ValueError("Set LEAN_PATH to absolute Mathlib and dependency build paths")
    env["LEAN_PATH"]=str(work)+os.pathsep+libs
    def run(*args,source=None):
        p=subprocess.run([LEAN,"-j2","-s65536","-DwarningAsError=true",*args],
                         input=source,capture_output=True,text=True,cwd=work,env=env,timeout=240)
        log=p.stdout+p.stderr
        if p.returncode or "warning:" in log or "sorryAx" in log:
            raise RuntimeError(log)
        return log.strip()
    print(run("--version"))
    if set(NEW)!={f.stem for f in ROOT.glob("*.lean")} or set(PREVIOUS)!={f.stem for f in (ROOT/"prior").glob("*.lean")}:
        raise ValueError("Source inventory has changed")
    theorems=[]
    previous=0
    for name in ORDER:
        src=(ROOT/"prior" if name in PREVIOUS else ROOT)/(name+".lean")
        body=src.read_text()
        ns="DimensionModels" if name=="Modelos" else name
        if re.findall(r"^namespace ([\w.]+)",body,re.M)!=[ns]:
            raise ValueError(name)
        if re.search(r"\b(axiom|admit|sorry|unsafe|native_decide|sorryAx)\b",body):
            raise ValueError("Review proof token in "+name)
        found=re.findall(r"^(?:theorem|lemma) ([\w.]+)",body,re.M)
        if not found:
            raise ValueError(name)
        shutil.copyfile(src,work/src.name)
        run("-o",name+".olean",src.name)
        print(name,len(found),flush=True)
        if name in PREVIOUS:
            previous+=len(found)
        theorems.extend(ns+"."+x for x in found)
    code="".join("import "+s+"\n" for s in ORDER)+"".join("#print axioms "+t+"\n" for t in theorems)
    log=run("--stdin",source=code)
    print(log)
    for t in theorems:
        if f"'{t}' does not depend on any axioms" in log:
            continue
        a=re.search(re.escape(f"'{t}'")+r" depends on axioms: \[(.*?)\]",log)
        if not a or set(a[1].split(", "))-ALLOWED:
            raise ValueError(t)
    print(f"PASS {len(ORDER)} modules, {len(theorems)-previous} new theorems and {previous} prior declarations.")

if __name__=="__main__":
    with TemporaryDirectory(prefix="bsd-exactness-") as d:
        check(Path(d))
