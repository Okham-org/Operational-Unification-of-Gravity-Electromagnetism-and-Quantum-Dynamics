"""Measure the freedom of balanced matrices and test which comparisons force symmetry."""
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
    def xy(i,j):return f'L{i+1}{j+1}'
    for n in range(2,7):
        N=range(n)
        cols=[xy(i,j) for i in N for j in N]
        edges=[(i,j) for i in N for j in N if i<j]
        base=[('uniform '+str(i+1),{xy(i,j):1 for j in N},0) for i in N]
        base+=[('conserved '+str(j+1),{xy(i,j):1 for i in N},0) for j in N]
        dim=[]
        for pairs in ([],edges):
            rows=base+[(xy(i,j)+' reciprocal',{xy(i,j):1,xy(j,i):-1},0) for i,j in pairs]
            out=call(f'{n} terminals, {len(pairs)} tests',cols,rows,cols[0])
            dim.append(out['dimension'])
        require(dim==[(n-1)**2,n*(n-1)//2],'dimension')
        print(n,'terminals. Balanced, symmetric and difference:',*dim,dim[0]-dim[1])
        if n>4:continue
        sufficient=0
        minima=[]
        for flags in product((False,True),repeat=len(edges)):
            checked=[edge for edge,b in zip(edges,flags) if b]
            missing=[edge for edge in edges if edge not in checked]
            rows=base+[(xy(i,j)+' reciprocal',{xy(i,j):1,xy(j,i):-1},0) for i,j in checked]
            # Count connected components in the graph of untested pairs.
            labels=list(N)
            for i,j in missing:
                labels=[labels[i] if z==labels[j] else z for z in labels]
            extra=len(missing)-n+len(set(labels))
            case=str(n)+' ports: '+','.join(xy(i,j) for i,j in checked)
            out=call(case,cols,rows,cols[0])
            freedom=out['dimension']-dim[1]
            require(freedom==extra,'cycle criterion')
            if freedom==0:
                sufficient+=1
                if len(checked)==dim[0]-dim[1]:minima.append(case)
        print(n,'terminals.',sufficient,'of',2**len(edges),'sets suffice.',
              len(minima),'have minimum size',dim[0]-dim[1])
    # Interpret Delta X=0 between on/off measurements as a homogeneous
    # constraint on the rise difference U. The coefficients are fixed and
    # positive in this rank control. A leak or input shift can mimic a null.
    rows=[('on minus off 1',dict(U=2,J=1),0),
          ('on minus off 2',dict(V=3,J=-1),0),
          ('same first reading',dict(U=1),0)]
    for tag in ('stable','shifted','two shifts'):
        cols=['U','V','J']
        data=list(rows)
        if tag!='stable':
            cols+=['D']
            data[0]=(data[0][0],dict(U=2,J=1,D=-1),0)
        if tag=='two shifts':
            cols+=['E']
            data[1]=(data[1][0],dict(V=3,J=-1,E=-1),0)
        for both in (False,True):
            probe=data+([('same second reading',dict(V=1),0)] if both else [])
            out=call(tag+(' both' if both else ' first'),cols,probe,'J')
            fixed=tag=='stable' or (tag=='shifted' and both)
            require((out['status']=='fixed' and Q(out['value'])==0) if fixed
                    else out['status']=='free','null')
            print(tag,'both' if both else 'first','null, J',out['status'])
    print('Checked systems:',solver.calls)
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--export',type=Path,help='write the new equations and answers to a fresh path')
    args=parser.parse_args()
    k=Solver()
    records=[]
    run(k,records)
    require(len(records)==k.calls==90,'coverage')
    if args.export:
        with args.export.open('x') as out:
            json.dump(records,out,indent=2)
            out.write('\n')
    else:
        require(records==json.loads((HERE/'matrices.json').read_text()),'different equations or results')

if __name__=='__main__':
    main()
