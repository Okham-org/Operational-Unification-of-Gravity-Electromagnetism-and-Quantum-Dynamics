"""Build the two exchange studies in one Lean environment and audit their stated results."""

import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PARENT = Path(os.environ.get('FOUNDATIONS_LEAN', HERE.parent / 'lean')).resolve()
if not os.environ.get('LEAN_ROOT'):
    raise SystemExit('Set LEAN_ROOT as described in exchange/README.md to run the formal checks.')
TOOLCHAIN = Path(os.environ['LEAN_ROOT']).expanduser().resolve()
LEAN = TOOLCHAIN / 'lean-4.38.0-rc2-linux/bin/lean'
MODEL = 'ca687930debe4d182c68336cb7015f1400d8bea8097e86132da61a332d403ccf'
STUDIES = {'clock-free-exchange': (4, 30), 'energy-distribution': (13, 93)}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def sources():
    model = PARENT / 'Modelos.lean'
    check(hashlib.sha256(model.read_bytes()).hexdigest() == MODEL,
          'Expected the original Foundations 0.16 Modelos.lean')
    modules = {'Modelos': model}
    audit = HERE / 'ExchangeAudit.lean'
    order = re.findall(r'^import (\w+)$', audit.read_text(), re.M)
    listed = re.findall(r'^#print axioms ([\w.]+)$', audit.read_text(), re.M)
    check(not (PARENT / audit.name).exists(), 'ExchangeAudit filename collision')
    names, expected = [], []
    for study, (n_modules, n_results) in STUDIES.items():
        folder = HERE / study
        files = sorted((folder / 'proofs').glob('*.lean'))
        check(len(files) == n_modules, f'{study} module count')
        for path in files:
            check(path.stem not in modules and not (PARENT / path.name).exists(),
                  f'Conflicting module {path.name}')
            modules[path.stem] = path
        group = []
        for stem in order:
            if stem not in modules or modules[stem] not in files:
                continue
            src = modules[stem].read_text()
            namespaces = re.findall(r'^namespace (\w+)$', src, re.M)
            check(len(namespaces) == 1, f'Unexpected namespace layout in {stem}')
            group.extend(namespaces[0] + '.' + n for n in
                         re.findall(r'^(?:theorem|lemma) (\w+)', src, re.M))
        check(len(group) == n_results, f'{study} theorem count')
        names.extend(group)
        lines = (folder / 'lean.txt').read_text().splitlines()
        check(lines[-1] == f'Lean audit passed: {n_results}', f'{study} reference count')
        expected.extend(lines[:-1])
    check(set(order) == set(modules) and len(order) == len(modules), 'Audit imports incomplete')
    check(names == listed and len(set(names)) == len(names), 'Audit theorem coverage')
    return [modules[x] for x in order], audit, listed, expected


def main():
    files, audit, names, expected = sources()
    libs = sorted(TOOLCHAIN.glob('pkgs/*/.lake/build/lib/lean'))
    check(LEAN.is_file() and libs, f'Check LEAN_ROOT at {TOOLCHAIN}')
    with tempfile.TemporaryDirectory(prefix='exchange-lean-') as tmp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp] + list(map(str, libs))))

        def run(*args):
            result = subprocess.run([LEAN, '-j2', '-DwarningAsError=true', *args],
                                    cwd=tmp, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True)
            check(result.returncode == 0, result.stdout)
            return result.stdout.strip()

        for src in files:
            shutil.copyfile(src, Path(tmp) / src.name)
            msg = run('-o', src.stem + '.olean', src.name)
            check(not msg, f'Unexpected diagnostics in {src.name}\n{msg}')
        shutil.copyfile(audit, Path(tmp) / audit.name)
        lines = run(audit.name).splitlines()
        check(len(lines) == len(names), 'Unexpected diagnostics in ExchangeAudit.lean\n' +
              '\n'.join(lines))
        for name, line in zip(names, lines, strict=True):
            found = re.fullmatch("'" + re.escape(name) +
                                 r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                                 line)
            check(found and (not found[1] or set(re.split(r',\s*', found[1])) <= ALLOWED), line)
        check(lines == expected, 'Joint Lean audit differs from archived declarations')
    print(f'Joint import passed for {len(files)} modules (Modelos and 17 study modules).')
    print(f'{len(names)} axiom reports match both archives (30 + 93). No warnings.')


if __name__ == '__main__':
    main()
