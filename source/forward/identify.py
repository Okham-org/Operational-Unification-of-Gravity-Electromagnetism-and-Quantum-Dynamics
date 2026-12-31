"""Which outputs can be recovered without their measured values? No fitted
transmissions or experimental contrasts occur in these equations."""
from pathlib import Path
import argparse, json, sys
from itertools import product
from fractions import Fraction as Q
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'exchange'))
from balance import Solver, require

ends=('12','21','23','32','31','13')
link=('a','a','k','k','b','b')
def run(solver,records):
    def calculate(name,cols,eqs,t):
        out=solver.solve(list(cols),eqs,t)
        records.append(dict(test=name,answer=out))
        return out
    # All launches normalized independently. These are rows of the passive
    # account. The rational solver finds affine constraints only.
    row=[('input '+i,{**{t:1 for t in ends if t[0]==i},'r'+i:1},1) for i in '123']
    residual=('r1','r2','r3')
    for t in ends:
        rec=calculate('passive equations',ends+residual,row,t)
        require(rec['status']=='free' and rec['dimension']==6,'row freedom')
    print('Three balances with unobserved residuals: 6 free fractions, no fixed output.')
    # Compare two positive solutions with the same internal line responses.
    # Columns represent log changes. Zero fixes a change, never a gain value.
    same=[(t+' path',{t:1,l:-1},0) for t,l in zip(ends,link)]
    labels=('a','b','k')
    for flags in product((False,True),repeat=3):
        fixed=[key for key,flag in zip(labels,flags) if flag]
        rows=same+[(key+' fixed',{key:1},0) for key in fixed]
        targets=[]
        for t,l in zip(ends,link):
            z=calculate('fixed links '+','.join(fixed),ends+labels,rows,t)
            require(z['dimension']==3-len(fixed),'link nullity')
            if l in fixed:
                require(z['status']=='fixed' and Q(z['value'])==0,'fixed log change')
                targets.append(t)
            else:require(z['status']=='free','remaining change')
        print('Fixed links',','.join(fixed) or 'none','-> invariant outputs',','.join(targets) or 'none')
    # Combine normalized loss labels
    # (l1,l2) into an actual residual. Pure accounting, no signal specified.
    for i in '123':
        pair=[t for t in ends if t[0]==i]
        cols=pair+['lostA','lostB','reported','total']
        eqs=[('balance',{pair[0]:1,pair[1]:1,'lostA':1,'lostB':1},1),
             ('reported',{pair[0]:1,pair[1]:1,'reported':-1},0),
             ('recombine',{'lostA':1,'lostB':1,'reported':1,'total':-1},0)]
        f=calculate('normalization '+i,cols,eqs,'total')
        require(f['status']=='fixed' and Q(f['value'])==1,'normalization')
    print('All three recombined accounts normalized. Checked systems:',solver.calls)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--export',type=Path,help='write the new equations and answers to a fresh path')
    args=parser.parse_args()
    k=Solver()
    records=[]
    run(k,records)
    require(len(records)==k.calls==57,'coverage')
    if args.export:
        with args.export.open('x') as out:
            json.dump(records,out,indent=2)
            out.write('\n')
    else:
        require(records==json.loads((HERE/'matrices.json').read_text()),'different equations or results')

if __name__=='__main__':
    main()
