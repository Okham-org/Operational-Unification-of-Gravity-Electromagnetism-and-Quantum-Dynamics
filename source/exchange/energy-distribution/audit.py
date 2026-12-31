"""Recheck the affine systems and specific physical tests."""
from fractions import Fraction as Q
from pathlib import Path
import math,csv,json
from itertools import product

def check(ok,key):
    if not ok: raise ArithmeticError(key)

def matrices(x):
    if isinstance(x,dict):
        if 'augmented' in x and 'target' in x:yield x
        else:
            for v in x.values():yield from matrices(v)

def rref(matrix):
    a=[[Q(x) for x in r] for r in matrix]
    if not a:return [],[]
    piv=[]
    for j in range(len(a[0])):
        n=len(piv)
        h=next((k for k in range(n,len(a)) if a[k][j]),None)
        if h is None:continue
        a[h],a[n]=a[n],a[h]
        a[n]=[x/a[n][j] for x in a[n]]
        for k,r in enumerate(a):
            if k!=n and r[j]:a[k]=[x-r[j]*y for x,y in zip(r,a[n],strict=True)]
        piv.append(j)
    return piv,a

def audit(r):
    mat=r['augmented']
    width=len(mat[0])
    piv,a=rref(mat)
    j=r['variables'].index(r['target'])
    if width-1 in piv:
        check(r['status']=='inconsistent','last pivot')
        return
    check(r['dimension']==width-1-len(piv),'dimension')
    if j in piv and sum(v!=0 for v in a[piv.index(j)][:-1])==1:
        check(r['status']=='fixed' and Q(r['value'])==a[piv.index(j)][-1],'value')
    else:
        check(r['status']=='free' and Q(r['direction'][j])!=0,'direction')
    for key in ['point','direction']:
        if key not in r:continue
        v=list(map(Q,r[key]))
        check(all(sum(x*y for x,y in zip(row[:-1],v,strict=True))==row[-1]*int(key=='point')
              for row in mat),'witness')

def sensitivity():
    for d in [1,2,3,4,5]:
        i=Q(2*d,3*(d+2))
        u=1/(1+i)
        check(u==Q(3*(d+2),5*d+6),'mass profile')
    # One parameter pair is indistinguishable by ranges at every height.
    check((1-Q(8,155))/(1+Q(2,5))==1/(1+Q(10,21))==Q(21,31),'loss')
    check((Q(10,21)-Q(2,5))*Q(21,31)==Q(8,155),'spin gap')
    # A genuine binary allocation to two nonnegative destinations.
    def split(x):
        f=x*x*(3-2*x)/2
        return f,x-f
    for i in range(101):
        x=Q(i,100)
        check(min(split(x))>=0 and all(a+b==Q(1,2) for a,b in zip(split(x),split(1-x))),'binary')
    check(tuple(3*z for z in split(Q(1,3)))==(Q(7,18),Q(11,18)),'thirds')
    # Rational lattice points supplement the real inequalities proved in Joint.
    for p,q,n in [(7,6,1),(3,2,0),(0,None,1),(7,None,8),(4,6,1)]:
        check(sum(x+y+z==10 and x+y==p and (q is None or y+z==q)
                  for x,y,z in product(range(11),repeat=3))==n,'nonnegative')

if __name__=='__main__':
    a=json.loads(Path('systems.json').read_text())
    b=json.loads(Path('heat/systems.json').read_text())
    batch=[*matrices(a),*matrices(b)]
    check(len(batch)==78,'coverage')
    for r in batch:audit(r)
    # Independent check of identifiability and the held preparation.
    check(a['cross']['point']==['20','30','50','2','4/3'],'intersection')
    check(a['predict_third']['point']==['36','26','38','2/5'],'third')
    check(min(map(Q,a['reverse']['point'][3:5]))<1,'direction')
    check(min(map(Q,a['negative_target']['point'][:3]))<0,'outside')
    check(a['held_violation']['status']=='inconsistent','failed third')
    check(a['cycle']['point']==['1/5','3/10','1/2','15'],'held sixth')
    check(18*40*10==30*16*15 and 36/Q(3,10)>100,'full budget')
    check(a['optical_prediction']['value']=='-503','directional')
    check(173+330+230==733 and a['liu_observed']['status']=='inconsistent','observed')
    sensitivity()
    with Path('ranges.csv').open() as f:
        rows=list(csv.DictReader(f))
        check(len(rows)==20,'range inputs')
        for r in rows:
            d=int(r['exponent'])
            H=int(r['H'])
            pred=float(r['predicted'])
            check(abs(pred-math.sqrt(float(Q(a[f'flight_{d}_{H}']['value']))))<1e-8,'prediction')
            check(pred==float(r['conventional']),'conventional')
    print('78 systems checked by exact rational elimination. Controls passed.')
