"""Boundary scalings in log ratios, with physical inputs indicated explicitly."""
from pathlib import Path
import argparse, json, sys
from itertools import product
from fractions import Fraction as Q
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'exchange'))
from balance import Solver, require

def run(solver,records):
    def call(case,cols,rows,target,expected):
        out=solver.solve(cols,rows,target)
        records.append(dict(test=case,answer=out))
        if expected is None:
            require(out['status']=='free',case)
        else:
            require(out['status']=='fixed' and Q(out['value'])==expected,case)
        return out
    # Dimensional monomials hbar^u G^v c^w E^s (M,L,T). Vary the
    # stipulated energy exponent to see which length can be formed.
    units=[('mass',dict(u=1,v=-1,s=1),0),
           ('length',dict(u=2,v=3,w=1,s=2),1),
           ('time',dict(u=-1,v=-2,w=-1,s=-2),0)]
    for name,s,answer in [('no energy',0,(Q(1,2),Q(1,2),Q(-3,2))),
                          ('energy threshold',1,(0,1,-4)),
                          ('exposure',Q(-1,3),(Q(2,3),Q(1,3),Q(-2,3)))]:
        rows=units+[('prescribed energy exponent',dict(s=1),s)]
        vals=[call(name,list('uvws'),rows,t,v)['value'] for t,v in zip('uvw',answer)]
        print(name,'hbar, G, c, E:',*vals,str(s))
    call('energy unconstrained',list('uvws'),units,'u',None)
    # At the boundary the two energy requirements coincide. These are
    # log changes of positive parameter ratios, not the strict feasible set.
    knobs=list('hgcatkz') # hbar, G, c, threshold angle, fraction, path factor, radius factor
    cols=['x','E']+knobs
    phase=('phase',dict(k=1,E=1,x=1,h=-1,c=-1,a=-1),0)
    gravity=('exterior',dict(g=1,t=1,E=1,c=-4,z=-1,x=-1),0)
    def fixed(active):
        return [(key,{key:int(1)},int(key==active)) for key in knobs]
    slopes=[]
    for key,twice in zip(knobs,[1,1,-3,1,1,-1,-1]):
        rec=call('slope '+key,cols,[phase,gravity]+fixed(key),'x',Q(twice,2))
        slopes.append(rec['value'])
    print('Single-shot length exponents for',*knobs,':',*slopes)
    for name,rows in [('neither',[]),('phase only',[phase]),('exterior only',[gravity])]:
        call(name,cols,rows+fixed(None),'x',None)
    # Condition on hbar,G,c. Four device inputs or either composite ratio
    # A=angle/path and B=fraction/radius may be independently calibrated.
    choices=dict(a=dict(a=1),k=dict(k=1),t=dict(t=1),z=dict(z=1),
                 A=dict(a=1,k=-1),B=dict(t=1,z=-1))
    passed=[]
    for flags in product([False,True],repeat=len(choices)):
        subset=''.join(key for key,flag in zip(choices,flags) if flag)
        rows=[phase,gravity]+fixed(None)[:3]+[(i,choices[i],0) for i in subset]
        ok=('A' in subset or set('ak')<=set(subset)) and ('B' in subset or set('tz')<=set(subset))
        rec=call('fixed inputs '+subset,cols,rows,'x',0 if ok else None)
        if rec['status']=='fixed':passed.append(subset)
    print('Fixed cutoff:',len(passed),'of 64. Minimal:',
          *sorted(x for x in passed if not any(set(y)<set(x) for y in passed)))
    call('product alone',cols,[phase,gravity]+fixed(None)[:3]+[
        ('combined',dict(a=1,k=-1,t=1,z=-1),0)],'x',0)
    # x is log separation change. Keep apparatus and target fixed.
    # q denotes phase, N shot count, W integrated exposure. Balance
    # N*phase^2 is the envelope used for scaling, not the click law.
    rows=[('unit change',dict(x=1),1),('fixed cap fraction',dict(E=1,x=-1),0),
          ('phase',dict(q=1,E=-1,x=-1),0),('envelope',dict(N=1,q=2),0),
          ('exposure',dict(W=1,N=-1,E=-1),0)]
    for t,value in zip('EqNW',[1,2,-4,-3]):
        call('exposure '+t,list('xEqNW'),rows,t,value)
    print('Cap fraction fixed. Energy, phase, shot and exposure slopes: 1 2 -4 -3')
    print('Checked systems:',solver.calls)
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--export',type=Path,help='write the new equations and answers to a fresh path')
    args=parser.parse_args()
    k=Solver()
    records=[]
    run(k,records)
    require(len(records)==k.calls==89,'coverage')
    if args.export:
        with args.export.open('x') as out:
            json.dump(records,out,indent=2)
            out.write('\n')
    else:
        require(records==json.loads((HERE/'matrices.json').read_text()),'different equations or results')

if __name__=='__main__':
    main()
