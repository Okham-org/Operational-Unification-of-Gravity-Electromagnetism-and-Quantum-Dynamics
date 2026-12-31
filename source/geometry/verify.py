"""Audit this supplement in an isolated output directory using a prebuilt Mathlib."""
import csv
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
modules = ('Operational Surface PhaseTorus Modulus Response Duality FromReadings '
           'OrderTest OrderLimit Propagator BlochOrder ScaleCheck').split()
declaration = re.compile(r'^(?:@\[simp\] )?theorem\s+([^\s(:{]+)')
def inventory():
    yield ('name','source','line')
    for mod in modules:
        file = here / (mod + '.lean')
        lines = file.read_text().splitlines()
        ns, = [line.split()[1] for line in lines if line.startswith('namespace ')]
        for n,line in enumerate(lines,1):
            m = declaration.match(line)
            if m:
                yield ns+'.'+m.group(1), file.name, str(n)
            if line.startswith(('def imageHomeomorphism ', 'noncomputable abbrev unitaryGroupEquiv ')):
                yield ns+'.'+line.split(' :')[0].split()[-1], file.name, str(n)

def audit():
    rows=list(inventory())
    assert rows == list(map(tuple, csv.reader((here/'roots.tsv').open(), delimiter='\t'))), 'index mismatch'
    targets=[r[0] for r in rows[1:]]
    assert len(set(targets))==len(targets)
    lean = os.environ.get('LEAN','lean')
    base = here.parent/'lean'/'Modelos.lean'
    if not base.exists():
        raise FileNotFoundError('Place geometry beside lean/Modelos.lean in the supplied archive.')
    assert hashlib.sha256(base.read_bytes()).hexdigest() == 'ca687930debe4d182c68336cb7015f1400d8bea8097e86132da61a332d403ccf'
    def run(args,path,env):
        p = subprocess.run(args,cwd=path,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if p.returncode or 'warning:' in p.stdout or 'sorryAx' in p.stdout:
            raise RuntimeError(p.stdout)
        return p.stdout
    print(subprocess.check_output([lean,'--version'],text=True).strip())
    with tempfile.TemporaryDirectory(prefix='relational-proof-') as name:
        d=Path(name)
        env=dict(os.environ,LEAN_PATH=name+os.pathsep+os.environ.get('LEAN_PATH',''))
        for mod in ['Modelos']+modules:
            wd=base.parent if mod=='Modelos' else here
            run([lean,'-j1','-o',str(d/(mod+'.olean')),mod+'.lean'],wd,env)
            print('Checked',mod,flush=True)
        (d/'Audit.lean').write_text(''.join(f'import {m}\n' for m in modules)+
                                    ''.join(f'#print axioms {n}\n' for n in targets))
        report=run([lean,'-j1','Audit.lean'],d,env)
        allowed={'propext','Classical.choice','Quot.sound'}
        for target in targets:
            m=re.search("'"+re.escape(target)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",report)
            if not m or (m.group(1) and not set(re.split(r',\s*',m.group(1))).issubset(allowed)):
                raise RuntimeError(target+'\n'+report)
        print(report.strip())
        print('Audited',len(targets),'public declarations in',len(modules),'modules.')
    logs=subprocess.check_output([sys.executable,'-B',str(here/'check.py')],text=True)
    assert 'PASS: 60 synthetic pairs' in logs and 'PASS: 24 additional' in logs
    print('84 simulated pairs pass. Exact match to archived numeric output:',logs==(here/'numerical.txt').read_text())
    extra=subprocess.check_output([sys.executable,'-B',str(here/'predictions.py')],text=True)
    assert 'PASS: two reconstructed moduli and five step comparisons.' in extra
    print('Phase scans and scale checks pass. Exact match to archived output:',extra==(here/'predictions.txt').read_text())
if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O so assertions are active.')
    if sys.argv[1:]==['--index']:
        for row in inventory():
            print('\t'.join(row))
    else:
        audit()
