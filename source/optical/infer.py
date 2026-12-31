"""Three-port tests in tenths of a decibel. Source in the study guide."""
from pathlib import Path
import json
import sys
import argparse
from fractions import Fraction as Q
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'exchange'))
from balance import Solver, require

def row(name, value): return (name,{name:1},value)

def solve(k, records, label, variables, rows, target):
    outcome=k.solve(variables,rows,target)
    records.append({'test':label,'answer':outcome})
    if outcome['status']=='fixed':return Q(outcome['value'])
    return outcome['status']

def before(k, records, low, middle):
    # No readings at 15 dBm are used here.
    out=[]
    for name,x,y in zip(('12','23','31'),low,middle,strict=True):
        labels=['D11','D13','D15','first','second']
        model=[row('D11',x),row('D13',y),
               ('first shift',dict(D13=1,D11=-1,first=-1),0),
               ('second shift',dict(D15=1,D13=-1,second=-1),0)]
        a=solve(k,records,name+' free',labels,model,'D15')
        require(a=='free','reading was not reserved')
        rule=('invariant step',dict(first=1,second=-1),0)
        b=solve(k,records,name+' equal steps',labels,model+[rule],'D15')
        require(b==2*y-x,'extrapolation')
        for idx in range(len(model)):
            require(solve(k,records,name+' remove '+str(idx),labels,
                          model[:idx]+model[idx+1:]+[rule],'D15')=='free','redundant row')
        out.append(b)
    return out

def cycle(k, records, changes):
    # Log transmission contrasts: source/receiver changes a,b,c and edge
    # changes h12,h23,h31. The sum is identifiable despite free node offsets.
    labels=['a','b','c','h12','h23','h31','sum']
    rows=[('pair 12',dict(a=1,b=-1,h12=1),changes[0]),
          ('pair 23',dict(b=1,c=-1,h23=1),changes[1]),
          ('pair 31',dict(c=1,a=-1,h31=1),changes[2]),
          ('total',dict(h12=1,h23=1,h31=1,sum=-1),0)]
    def test(tag,target,extra=()):
        return solve(k,records,tag,labels,rows+list(extra),target)
    total=test('cycle change','sum')
    require(total==sum(changes),'invariance')
    require(test('stationary edges','sum',[row(x,0) for x in labels[3:6]])=='inconsistent','fixed edges')
    for key in labels[3:6]:
        require(test('individual '+key,key)=='free','spurious identification')
    equal=[('equal corrections 1',dict(h12=1,h23=-1),0),
           ('equal corrections 2',dict(h12=1,h31=-1),0)]
    radius=test('balanced minimax representative','h31',equal)
    require(3*radius==total,'sharpness')
    print('Cycle change and minimum worst edge change, dB:',total/10,radius/10)

def certificate(k,records):
    # Source inequalities justified by the two lower levels in joint.py.
    # Slack signs are external. The equations determine the affine equality.
    labels=['alpha','beta','p','q','base']
    rows=[('11 dBm',dict(alpha=18,beta=120960,p=1),4460),
          ('13 dBm',dict(alpha=19,beta=793880,q=-1),8900)]
    # Obtain the affine intercept and both coefficients by three basis queries.
    def value(p,q):
        return solve(k,records,'two-ring slacks '+str((p,q)),labels[:4],
                     rows+[row('p',p),row('q',q)],'beta')
    base=value(0,0)
    first,second=value(1,0)-base,value(0,1)-base
    require(first>0 and second>0 and base==Q(3773,599580),'positive slopes')
    free=solve(k,records,'unrestricted slack check',labels,rows+[
        ('beta reconstruction',dict(beta=1,p=-first,q=-second,base=-1),0)],'base')
    require(free==base,'slack invariant')
    print('Two-ring inverse floor parameter:',base,'+',first,'p +', second,'q')

def predictions(k,records):
    certificate(k,records)
    return before(k,records,(105,230,150),(125,270,190))

def evaluate(k,records,pred,measured):
    require(pred==[145,310,230],'predicted vector')
    print('Equal steps 12 23 31 in dB:',*(v/10 for v in pred))
    print('Predicted minus reported in dB:',*((v-d)/10 for v,d in zip(pred,measured)))
    # Different test, using two of the three high-power readings.
    a,b,c=measured
    r=solve(k,records,'common weights at 15',['a','b','c','D'],
        [('12',dict(a=1,b=-1),a),('23',dict(b=1,c=-1),b),
         ('31',dict(c=1,a=-1,D=-1),0)],'D')
    require(r==-503,'control')
    print('Static prediction and observed minus predicted in dB:',r/10,(c-r)/10)
    cycle(k,records,[v-u for u,v in zip((105,230,150),measured,strict=True)])

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--export',type=Path,help='write the new equations and answers to a fresh path')
    args=parser.parse_args()
    k=Solver()
    records=[]
    pred=predictions(k,records)
    evaluate(k,records,pred,(173,330,230))
    print('Verified matrices:',k.calls)
    require(len(records)==k.calls==29,'coverage')
    if args.export:
        with args.export.open('x') as out:
            json.dump(records,out,indent=2)
            out.write('\n')
    else:
        require(records==json.loads((HERE/'matrices.json').read_text()),'different equations or results')

if __name__=='__main__':
    main()
