"""Rebuild the energy-response theorems and the comparison supplements offline."""
from pathlib import Path
import os
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PAPER = HERE.parent
LEAN = os.environ.get("LEAN", "lean")
FOLDERS = (HERE, PAPER / "joint", PAPER / "normalization/prior",
           PAPER / "normalization", PAPER / "measures")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}



def dependencies(roots):
    order, visiting = {}, set()

    def visit(mod, network=False):
        if mod.split(".")[0] in {"Mathlib", "Lean", "Std", "Init"}:
            return
        if mod in visiting:
            raise RuntimeError(f"Import cycle at {mod}")
        rel = Path(*mod.split(".")).with_suffix(".lean")
        # Source and its imports are built in the preprint's original lean/
        # tree. It also has unrelated Geometry and Exchange modules, so never
        # add that directory to the general search path. Shared names must
        # resolve to identical source bytes across the two import closures.
        network = network or mod == "Source"
        bases = (PAPER / "lean",) if network else FOLDERS
        choices = [base / rel for base in bases if (base / rel).is_file()]
        if len(choices) != 1:
            raise ValueError(f"{mod} must resolve uniquely, found {choices}")
        path = choices[0]
        if mod in order:
            if order[mod][1].read_bytes() != path.read_bytes():
                raise ValueError(f"Import collision at {mod}: {order[mod][1]} vs {path}")
            return
        visiting.add(mod)
        body = path.read_text()
        for dep in re.findall(r"^import\s+([\w.]+)", body, re.M):
            visit(dep, network)
        order[mod] = (rel, path)
        visiting.remove(mod)

    for name in roots:
        visit(name)
    return order


def check(out):
    subprocess.run(["sha256sum", "--quiet", "-c", "response/inputs.sha256"], cwd=PAPER, check=True)
    if (PAPER / "lean/Modelos.lean").read_bytes() != (PAPER / "normalization/prior/Modelos.lean").read_bytes():
        raise ValueError("Inconsistent operational definitions")
    roots = sorted(p.stem for p in HERE.glob("*.lean"))
    order = dependencies(roots)
    lib = os.environ.get("LEAN_PATH", "")
    if not lib:
        raise RuntimeError("Set LEAN_PATH to the Mathlib build and its dependencies as in README.md")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), lib]))

    def run(*args, data=None):
        proc = subprocess.run([LEAN, "-j2", "-DwarningAsError=true", *args], cwd=out, env=env,
                              text=True, input=data, capture_output=True, timeout=300)
        log = proc.stdout + proc.stderr
        if proc.returncode or "sorryAx" in log or "warning:" in log:
            raise RuntimeError(log or str(proc.returncode))
        return log

    print(run("--version").strip(), flush=True)
    names = []
    for i, (mod, (rel, path)) in enumerate(order.items(), 1):
        (out / rel).parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(path, out / rel)
        if path.parent == HERE:
            body = path.read_text()
            if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b", body):
                raise ValueError(f"Unsafe proof token in {mod}")
            if re.findall(r"^namespace ([\w.]+)", body, re.M) != [mod]:
                raise ValueError(f"Check namespace handling for {mod}")
            found = re.findall(r"^(?:theorem|lemma) ([\w.]+)", body, re.M)
            if not found:
                raise ValueError(f"No public theorems in {mod}")
            names.extend(f"{mod}.{name}" for name in found)
        print(f"{i}/{len(order)} {mod}", flush=True)
        run("-o", str(rel.with_suffix(".olean")), str(rel))
    audit = "".join(f"import {mod}\n" for mod in roots)
    audit += "".join(f"#print axioms {n}\n" for n in names)
    log = run("--stdin", data=audit)
    print(log, end="")
    for name in names:
        if f"'{name}' does not depend on any axioms" in log:
            continue
        found = re.search(re.escape(f"'{name}'") + r" depends on axioms: \[([^\]]*)\]", log)
        if not found or set(found[1].split(", ")) - ALLOWED:
            raise ValueError(f"Unexpected dependencies of {name}")
    print(f"PASS {len(roots)} modules, {len(order)-len(roots)} prerequisite modules,"
          f" {len(names)} public theorems audited together")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="response-lean-") as work:
        check(Path(work))
