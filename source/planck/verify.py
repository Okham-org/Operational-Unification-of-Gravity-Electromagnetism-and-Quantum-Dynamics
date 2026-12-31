"""Recompute the scientific checks with standard Python and optionally compile Lean."""
import argparse,runpy,re,os,shutil,subprocess,sys,tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
def check(ok,why):
    if not ok: raise RuntimeError(why)
def results():
    for label, script in [('identification', 'identify.py'), ('control', 'control.py')]:
        output = subprocess.check_output([sys.executable, '-B', script], text=True, cwd=HERE)
        check(output == (HERE / (label + '.txt')).read_text(), label)
    print('Planck — 89 rational systems and numerical outputs verified.')

def joint():
    previous=runpy.run_path(str(HERE.parent/'exchange/verify-lean.py'))
    files,audit,names,expected=previous['sources']()
    binary,root=previous['LEAN'],previous['TOOLCHAIN']
    check(binary.is_file(),'Set LEAN_ROOT to the directory containing the compiler and pkgs.')
    earlier=HERE.parent/'optical'
    expected.extend((earlier/'verified.txt').read_text().splitlines())
    fwd=HERE.parent/'forward'
    expected.extend((fwd/'verified.txt').read_text().splitlines())
    comp=HERE.parent/'composition'
    expected.extend((comp/'verified.txt').read_text().splitlines())
    therm=HERE.parent/'thermal'
    expected.extend((therm/'verified.txt').read_text().splitlines())
    rec=HERE.parent/'reciprocity'
    expected.extend((rec/'verified.txt').read_text().splitlines())
    before=len(expected)
    seen={p.stem for p in files}
    prior=['AxiomWeights','OpticalResponse','JointRings','WeightTest']
    fw=['SixLaws','SixPaths','ForwardLimits','DriveMap','SixBridge']
    prior_comp=['CouplerComposition','RingClosure','ThermalComposition','SharpFeed',
         'FeedComposition','FixedPower','ThermalLimit','ReviewTests','ClippedPower','FiveReadings']
    prior_th=['ThermalRecords','DirectScan','ReciprocalHeat','ThermalRadiation',
         'PassiveGaps','ThermalBridge','ScaleCatalogue']
    prior_rec=['RectifyingAccount','GroupingHeat','AdditiveContact','LocalResponse',
         'NullContact','ThermalCycle','CycleAudit','PermutationAccount','SwitchBridge']
    new=['ResolutionAccount','DetectorLimit','PhaseResolution','CompactProbe',
         'PlanckWindow','Exposure','ShotBudget','FalseClicks']
    check(set(new)=={f.stem for f in HERE.glob('*.lean')},'new modules')
    for mod in prior+fw+prior_comp+prior_th+prior_rec+new:
        path=(earlier if mod in prior else fwd if mod in fw else comp if mod in prior_comp else therm if mod in prior_th else rec if mod in prior_rec else HERE)/(mod+'.lean')
        check(mod not in seen and not (HERE.parent/'lean'/path.name).exists(),mod)
        files.append(path)
        seen.add(mod)
        txt=path.read_text()
        ns,=re.findall(r'^namespace (\w+)$',txt,re.M)
        names.extend(ns+'.'+x for x in re.findall(r'^(?:theorem|lemma) (\w+)',txt,re.M))
    check(before==462 and len(names)==len(set(names))==539,'declaration coverage')
    with tempfile.TemporaryDirectory(prefix='planck-observation-') as tmp:
        libs=[tmp]+list(map(str,sorted(root.glob('pkgs/*/.lake/build/lib/lean'))))
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(libs))
        def run(*args):
            r=subprocess.run([binary,'-j2','-DwarningAsError=true',*args],cwd=tmp,
                stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,env=env)
            check(r.returncode==0,r.stdout)
            return r.stdout.strip()
        for src in files:
            shutil.copyfile(src,Path(tmp)/src.name)
            msg=run('-o',src.stem+'.olean',src.name)
            check(not msg,msg)
        info=['import '+p.stem for p in files]+['#print axioms '+n for n in names]
        (Path(tmp)/'WeightAudit.lean').write_text('\n'.join(info)+'\n')
        rows=run('WeightAudit.lean').splitlines()
        check(rows[:before]==expected,'previous study audit differs')
        for n,r in zip(names,rows,strict=True):
            m=re.fullmatch("'"+re.escape(n)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",r)
            check(m and (not m[1] or set(re.split(r',\s*',m[1]))<=previous['ALLOWED']),r)
        print(f'{len(files)} modules imported. {before} prior reports unchanged, {len(names)-before} new declarations.')
        print('\n'.join(rows[before:]))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean',action='store_true')
    a=p.parse_args()
    results()
    if a.lean: joint()
