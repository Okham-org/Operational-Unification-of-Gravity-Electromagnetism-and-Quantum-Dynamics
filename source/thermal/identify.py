"""Check the complete thermal information catalogue with rational elimination and exact rank tests."""
from pathlib import Path
import argparse, json, sys
from itertools import product
from fractions import Fraction as Q
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'exchange'))
from balance import Solver, require

def run(solver,records):
    def call(case,cols,rows,target):
        out=solver.solve(cols,rows,target)
        records.append(dict(test=case,answer=out))
        return out
    # a,b are log scale changes of g1,g2 (also of rises at fixed drive).
    # d and e refer to the bath and the energy gap. Each base column
    # has its meaning even when a particular measurement is absent.
    cols=['a','b','d','e','rel','n1','n2']
    base=[('ratio',{'rel':1,'a':-1,'b':1},0),
          ('first normalized',{'n1':1,'a':-1,'d':1},0),
          ('second normalized',{'n2':1,'b':-1,'d':1},0)]
    choices=dict(R={'a':1,'b':-1}, U={'a':1,'d':-1}, V={'b':1,'d':-1},
                 L={'d':1,'e':-1}, E={'e':1})
    classify={'ratio':{'rel'},'normalized':{'n1','n2'},'absolute':{'a','b'}}
    accepted={k:[] for k in classify}
    for flags in product((False,True),repeat=5):
        label=''.join(x for x,j in zip(choices,flags) if j)
        rows=base+[(x,choices[x],0) for x in label]
        fixed=set()
        for target in ['a','b','rel','n1','n2']:
            rec=call(label or 'empty',cols,rows,target)
            require(rec['status'] in ['free','fixed'],'feasibility')
            if rec['status']=='fixed':
                require(Q(rec['value'])==0,'wrong fixed displacement')
                fixed.add(target)
        for k,subset in classify.items():
            if subset<=fixed:accepted[k].append(label)
    expected=dict(ratio={'R','UV'},normalized={'RU','RV','UV'},
                  absolute={'RULE','RVLE','UVLE'})
    for k,passed in accepted.items():
        minima={s for s in passed if not any(set(x)<set(s) for x in passed)}
        require(minima==expected[k],k)
        print(k,len(passed),'subsets. Minimal:',', '.join(sorted(minima)))
    # Compare contact with isolated heat loss. Variables are log changes
    # for equal thermal powers and unchanged optical readouts.
    cols=['a','b','K','J']
    rows=[('loss 1',{'a':1,'K':1},0),('loss 2',{'b':1,'J':1},0)]
    cases=[('uncoupled',cols,rows,2)]
    cols=cols+['H']
    rows=rows+[('link 1',{'a':1,'H':1},0),('link 2',{'b':1,'H':1},0)]
    cases += [('reciprocal',cols,rows,1),('calibrated',cols,rows+[('anchor',{'H':1},0)],0)]
    for case,cols,rows,nullity in cases:
        out=call(case,cols,rows,'a')
        require(out['dimension']==nullity,case)
        print(case,'unresolved scale dimensions',nullity)
    # Controls with data in normalized units. A generic cubic polynomial
    # has a free coefficient at three points. It ignores the radiative
    # relation between its coefficients. This is a rank control only.
    for n in (3,4):
        rows=[('power '+str(i),dict(a=1,b=i,c=i*i,d=i**3),0) for i in range(1,n+1)]
        out=call('polynomial '+str(n),list('abcd'),rows,'d')
        require(out['dimension']==4-n,'Vandermonde nullity')
        print(n,'samples, unrestricted cubic ambiguity',4-n)
    # Infer a 2 by 2 response from two independent deposited-power trials.
    # (5,2) -> (6,2), (1,7) -> (3,4). Reserve (2,3).
    rows=[]
    for p,q,u,v in [(5,2,6,2),(1,7,3,4),(2,3,None,None)]:
        rows.extend([('first '+str(p),dict(A=p,B=q,**({} if u else {'U':-1})),u or 0),
                     ('second '+str(q),dict(C=p,D=q,**({} if v else {'V':-1})),v or 0)])
    for key,expected_value in [('U',3),('V',2)]:
        result=call('contact holdout',list('ABCDUV'),rows,key)
        require(result['status']=='fixed' and Q(result['value'])==expected_value,'holdout')
        print('Predicted',key,result['value'])
    print('Checked systems:',solver.calls)
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--export',type=Path,help='write the new equations and answers to a fresh path')
    args=parser.parse_args()
    k=Solver()
    records=[]
    run(k,records)
    require(len(records)==k.calls==167,'coverage')
    if args.export:
        with args.export.open('x') as out:
            json.dump(records,out,indent=2)
            out.write('\n')
    else:
        require(records==json.loads((HERE/'matrices.json').read_text()),'different equations or results')

if __name__=='__main__':
    main()
