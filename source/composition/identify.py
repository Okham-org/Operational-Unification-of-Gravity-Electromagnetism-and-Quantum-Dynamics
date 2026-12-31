"""Log changes of positive thermal coefficients at fixed external power. No transmission data."""
from pathlib import Path
import argparse, json, sys
from itertools import product
from fractions import Fraction as Q
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'exchange'))
from balance import Solver, require

def run(solver,records):
    # For each ring retain A = alpha*g^2, B = beta*g^2.
    # Variables are differences of logs, so zero means an unchanged value.
    cols=[key+i for i in '12' for key in ('g','alpha','beta')]
    lines=[(key+' product '+i,{key+i:1,'g'+i:2},0)
           for i in '12' for key in ('alpha','beta')]
    # Relative temperature calibration here means g1/g2 known independently.
    for tie,x,y in product((False,True),repeat=3):
        case=f'fixed ratio={int(tie)}, fixed g1={int(x)}, fixed g2={int(y)}'
        eqs=list(lines)
        if tie:eqs.append(('ratio unchanged',{'g1':1,'g2':-1},0))
        if x:eqs.append(('g1 fixed',{'g1':1},0))
        if y:eqs.append(('g2 fixed',{'g2':1},0))
        d=(0 if x or y else 1) if tie else 2-int(x)-int(y)
        fixed=[]
        for t in cols:
            out=solver.solve(cols,eqs,t)
            records.append(dict(test=case,answer=out))
            require(out['dimension']==d,'independent scales')
            anchor=x if t[-1]=='1' else y
            if anchor or (tie and (x or y)):
                require(out['status']=='fixed' and Q(out['value'])==0,'identified')
                fixed.append(t)
            else:require(out['status']=='free','unresolved')
        print(case,'dimension',d,'invariant',','.join(fixed) or 'none')
    print('Checked systems:',solver.calls)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--export',type=Path,help='write the new equations and answers to a fresh path')
    args=parser.parse_args()
    k=Solver()
    records=[]
    run(k,records)
    require(len(records)==k.calls==48,'coverage')
    if args.export:
        with args.export.open('x') as out:
            json.dump(records,out,indent=2)
            out.write('\n')
    else:
        require(records==json.loads((HERE/'matrices.json').read_text()),'different equations or results')

if __name__=='__main__':
    main()
