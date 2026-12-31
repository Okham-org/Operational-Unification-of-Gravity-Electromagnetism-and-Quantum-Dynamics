"""Recheck the rational results and test masking of withheld observations."""
from pathlib import Path
from fractions import Fraction as Q
import csv,json,sys
import models

def check(ok,label):
    if not ok:raise RuntimeError(label)
def reduce_rows(rows):
    a=[[Q(e) for e in row] for row in rows]
    piv={}
    for col in range(len(a[0])-1):
        p=len(piv)
        h=next((i for i in range(p,len(a)) if a[i][col]),None)
        if h is None:continue
        a[h],a[p]=a[p],a[h]
        a[p]=[x/a[p][col] for x in a[p]]
        for k,r in enumerate(a):
            if k!=p:a[k]=[x-r[col]*y for x,y in zip(r,a[p])]
        piv[col]=a[p]
    return a,{col:a[j] for j,col in enumerate(piv)}
def verify(r):
    a,piv=reduce_rows(r['augmented'])
    j=r['variables'].index(r['target'])
    if any(not any(v[:-1]) and v[-1] for v in a):answer='inconsistent'
    elif j in piv and sum(v!=0 for v in piv[j][:-1])==1:
        answer='fixed'
        check(piv[j][-1]==Q(r['value']),'wrong fractional value')
    else:answer='free'
    check(r['status']==answer,'wrong status')
    if answer!='inconsistent':
        check(r['dimension']==len(r['variables'])-len(piv),'dimension')
        for field in (['point','direction'] if answer=='free' else ['point']):
            v=list(map(Q,r[field]))
            check(all(sum(x*y for x,y in zip(row[:-1],v,strict=True))==row[-1]*int(field=='point')
                   for row in r['augmented']),'invalid witness')
            if field=='direction':check(v[j]!=0,'irrelevant direction')
def mask(fields,skip=''):
    original=read0
    def changed(name):
        data=original(name)
        for row in data:
            if skip and (row.get('isotope')!=skip or row.get('role')!='reserved'):continue
            for field in fields:
                if field in row:row[field]='INVALID'
        return data
    models.read=changed
read0=models.read
def audit_inputs():
    # Poison every observed Compton photon and each held-out line. A reverse
    # nuclear fold may use the other line and is tested separately.
    baseline=list(models.gauges())
    folds={k:models.joint(k) for k in ['29Si','33S']}
    try:
        mask(['photon_keV','err_photon_keV','err_electron_keV','err_sum_keV',
              'aggregate_gamma_u','published_delta_1e7'])
        check(baseline==list(models.gauges()),'label contamination')
        for key in folds:
            mask(['lambda_trans_pm','lambda_meas_pm'],key)
            check(folds[key]==models.joint(key),'cross target contamination')
            check(baseline==list(models.gauges()),'fixed target contamination')
    finally:models.read=read0
if __name__=='__main__':
    here=Path(sys.argv[1] if len(sys.argv)>1 else '.')
    main=json.loads((here/'systems.json').read_text())
    cross=json.loads((here/'shared.json').read_text())
    matrices=[x for r in main['cases'] for x in [r['base'],r['full'],*r['omit'].values()]]
    matrices.extend(main['controls'].values())
    matrices.extend(x for r in cross for x in [r['full'],*r['predictions']])
    controls=json.loads((here/'limits.json').read_text())
    matrices.extend(x[t] for x in controls for t in ('coarse','resolved_plus','resolved_minus'))
    for m in matrices:verify(m)
    check(len(matrices)==153,'coverage')
    cases=list(models.all_cases())
    check(len(cases)==len(main['cases'])==36,'cases')
    with (here/'comparison.csv').open() as f:
        scores=list(csv.DictReader(f))
    for case,r,line in zip(cases,main['cases'],scores,strict=True):
        check(line['case']==r['id']==case.label,'case')
        y=models.decode(case,Q(r['full']['value']))
        check(y==r['estimate'] and abs(y-float(line['relational']))<=1e-12*max(1,abs(y)),'score')
    audit_inputs()
    print(len(matrices),'systems verified with rational elimination.')
    print('36 predictions agree with the reference calculations. Masking the withheld gamma lines and photon peaks leaves prediction inputs unchanged.')
