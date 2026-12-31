"""Rebuild the integrated formal studies and audit its dependencies."""
from pathlib import Path
import tempfile
import re
import sys
import os
import subprocess


here=Path(__file__).resolve().parent
prior=here.parent
modules="AnchorCore Crossings Symmetry InternalClock Exchange Monodromy GravityConjectures JointBounds CoupledAnchor EventTime ClockNetwork ClockSpectra InternalScan PhaseResponse PhaseSolve CommonReadout FreePhase ScaleBalance ScaleData LocalScale ScaleOrbit ScaleNetwork NewtonClock NewtonBridge CurvatureScale ActionDensity FieldCalibration ScaleDegree JointScale".split()
lean=os.environ.get('LEAN','lean')

def index():
    yield 'name\tsource\tline'
    for m in modules:
        path=here/(m+'.lean')
        source=path.read_text()
        ns,=re.findall(r'^namespace (\w+)',source,re.M)
        for n,line in enumerate(source.splitlines(),1):
            t=re.match(r'^theorem ([\w.]+)',line)
            if t:
                yield f'{ns}.{t[1]}\t{path.name}\t{n}'

def check(out,env,*args,wd=None):
    p=subprocess.run([lean,'-j1',*args],cwd=wd or out,env=env,text=True,
                     stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=600)
    if p.returncode or 'warning:' in p.stdout or 'sorryAx' in p.stdout:
        raise RuntimeError(p.stdout)
    return p.stdout

def main():
    if not __debug__:
        raise RuntimeError('Assertions required')
    idx=list(index())
    if sys.argv[1:]==['--index']:
        print('\n'.join(idx))
        return
    assert {p.stem for p in here.glob('*.lean')}==set(modules)
    assert (here/'roots.tsv').read_text().splitlines()==idx
    targets=[line.split('\t')[0] for line in idx[1:]]
    assert len(set(targets))==len(targets)
    print(subprocess.check_output([lean,'--version'],text=True).strip())
    with tempfile.TemporaryDirectory(prefix='relational-tests-') as name:
        d=Path(name)
        env=dict(os.environ,LEAN_PATH=name+os.pathsep+os.environ.get('LEAN_PATH',''))
        jobs=[(prior/a,b) for a,b in (s.split('\t') for s in (here/'prior.tsv').read_text().splitlines())]
        names=[]
        for section in (jobs,[(here,m) for m in modules]):
            for wd,m in section:
                rel=Path(*m.split('.'))
                out=d/rel.with_suffix('.olean')
                out.parent.mkdir(parents=True,exist_ok=True)
                check(d,env,'-o',str(out),str(rel.with_suffix('.lean')),wd=wd)
                names.append(m)
                print('Built',m,flush=True)
            # Import the entire set in one fresh Lean process to detect conflicts.
            (d/'Imports.lean').write_text(''.join(f'import {mod}\n' for mod in names))
            check(d,env,'Imports.lean')
            print('Compatible imports',len(names),flush=True)
        proof=''.join('import '+m+'\n' for m in modules)+''.join('#print axioms '+n+'\n' for n in targets)
        (d/'Audit.lean').write_text(proof)
        log=check(d,env,'Audit.lean')
        allowed={'propext','Classical.choice','Quot.sound'}
        for n in targets:
            m=re.search("'"+re.escape(n)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
            assert m and (not m.group(1) or set(re.split(r',\s*',m[1])).issubset(allowed)),n
        print(log.strip())
        print('Audited',len(targets),'theorem declarations in',len(modules),'new modules.')
    for script in ('trajectories.py','phasecheck.py','scancheck.py','rational.py','newton.py','benchmark.py','jointcheck.py'):
        print(subprocess.check_output([sys.executable,'-B',str(here/script)],text=True).strip())
if __name__=='__main__':
    main()
