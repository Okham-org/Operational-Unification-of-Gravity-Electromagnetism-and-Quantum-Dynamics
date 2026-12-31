"""Clock-free tests. Only the supplied rows and the nominal inputs enter the equations.
Run with Python 3.11+ from the study directory. Results go to the requested folder.
"""
from balance import Solver, require, Q
from pathlib import Path
from itertools import product
from collections import Counter
import csv, json, math, sys

def row(label,positive,negative=(),total=0):
    c=Counter(positive)
    c.subtract(negative)
    return (label,dict(c),total)

def allocation_grid(k,records):
    N=4
    name=lambda x,c:f'f({x},{c})'
    labels=[name(x,c) for x,c in product(range(N+1),repeat=2)]
    rows=[row('whole',[name(N,N)],total=N)]
    for x,c in product(range(N+1),repeat=2):
        for dx,dc in [(1,0),(0,1)]:
            if x+dx<=N and c+dc<=N:
                rows.append(row('join',[name(x+dx,c+dc)],[name(x,c),name(dx,dc)]))
    def solve(key,extra=()):
        z=k.solve(labels,rows+list(extra),name(N,0))
        records[key]=z
        return z
    a=solve('all_joins')
    require(a['dimension']==1 and a['status']=='free','one remaining parameter')
    for num in (0,1,2,3,4):
        # The same single split (x,c)=(2,0) calibrates the entire grid.
        z=solve('calibration_'+str(num),[row('one reading',[name(2,0)],total=Q(num,2))])
        require(z['dimension']==0,'one reading suffices')
        for i,(x,c) in enumerate(product(range(5),repeat=2)):
            value=Q(z['point'][i])
            require(value==Q(num,4)*x+Q(4-num,4)*c,'held cells')
    eq=solve('unhelpful',[row('proportional block',[name(1,1)],total=1)])
    require(eq['status']=='free','cannot calibrate a proportional input')
    bad=solve('contradiction',[row('proportional block',[name(1,1)],total=2)])
    require(bad['status']=='inconsistent','bad proportional reading')
    print('Grid 5 x 5: nullity after affine normalization = 1. One non-equilibrium reading fixes 24 other cells.')
    print('Five calibrations. 120 held cells matched. A proportional reading leaves nullity 1.')

def single_axis(k,records):
    n=6
    cols=['g'+str(i) for i in range(n+1)]
    pairs=[row('binary',[cols[i],cols[n-i]],total=1) for i in range(n+1)]
    triples=[row('ternary',[cols[i],cols[j],cols[n-i-j]],total=1)
             for i in range(n+1) for j in range(n+1-i)]
    for tag,group in [('pairs',pairs),('triples',pairs+triples)]:
        records[tag]=k.solve(cols,group,cols[2])
    require(records['pairs']['status']=='free','binary freedom')
    require(Q(records['triples']['value'])==Q(1,3),'ternary allocation')
    # Nonlinear rule passes every binary partition in the continuous proof too.
    def g(x):return x*x*(3-2*x)
    require(all(g(Q(i,n))+g(Q(n-i,n))==1 for i in range(n+1)),'binary')
    require(3*g(Q(1,3))==Q(7,9),'counterexample')
    print('Binary test, degrees of freedom',records['pairs']['dimension'],
          'adding all ternary tests',records['triples']['dimension'],'g(1/3)=1/3. Nonlinear control gives 7/9 in thirds.')

def routing(k,records):
    cols=['j11','j12','j21','j22']
    edges=[row('origin1',cols[:2],total=6), row('origin2',cols[2:],total=4),
           row('target1',cols[::2],total=5),row('target2',cols[1::2],total=5)]
    # For equal output weights, changing the first origin's composition
    # changes the flows even when both endpoint totals are the same.
    for tag,extra in [('routes',[]),('anonymous',[row('homogeneous', ['j11']*2,['j21']*3)]),
                      ('diagonal',[row('extra reading',['j11'],total=5)])]:
        records[tag]=k.solve(cols,edges+extra,'j11')
    require(records['routes']['status']=='free','ambiguous routes')
    require(records['anonymous']['point']==['3','3','2','2'],'product')
    require(records['diagonal']['point']==['5','1','0','4'],'second route')
    print('Identical endpoints (6,4)->(5,5). Allowed plans [[3,3],[2,2]] and [[5,1],[0,4]].')
    # Same nonzero mixture coefficient does not imply the same retained amount.
    for x in [Q(6),Q(4)]:
        y=x/2+Q(5,2)
        require(x/2+x/4-x*y/10==x*(1-x/10)/2,'diagonal gap')

def overlap(k,records):
    v=['x','y','z']
    cases=[(7,6),(7,None),(0,None),(3,2),(4,6)]
    for p,q in cases:
        tag='overlap_'+str(p)+'_'+str(q)
        r=[row('total',v,total=10),row('subtotal1',v[:2],total=p)]
        if q is not None:r.append(row('subtotal2',v[1:],total=q))
        z=k.solve(v,r,'x')
        # A separate exact interval calculation enforces nonnegativity in R.
        # y=p-x and z=10-p. The extra subtotal enforces x=10-q.
        lo,hi=(0,p) if q is None else (max(0,10-q),min(p,10-q))
        state='empty' if hi<lo else 'unique' if lo==hi else 'ambiguous'
        z['nonnegative']={'interval_x':[lo,hi],'classification':state}
        if q is not None:
            require(z['point']==list(map(str,[10-q,p+q-10,10-p])),'intersection')
        records[tag]=z
        print('B=10 p=',p,'q=',q,'affine',z['status'],'nonnegative',state,'x bounds',lo,hi)
    require(records['overlap_0_None']['status']=='free','boundary test')

def recover_weights(k,records):
    """Synthetic preparations. No weight, endpoint or mixture coefficient is input."""
    a=((80,10,10),(50,20,30))
    b=((8,70,22),(17,40,43))
    def infer(tag,runs):
        n=len(runs[0][0])
        qs=[f'q{i}' for i in range(n)]
        names=qs+[f't{j}' for j in range(len(runs))]
        B=sum(runs[0][0])
        constraints=[row('total',qs,total=B)]
        for j,(x,y) in enumerate(runs):
            require(sum(x)==sum(y)==B and min(*x,*y)>=0 and x!=y,'initial data')
            for i,(u,v) in enumerate(zip(x,y,strict=True)):
                constraints.append((f'preparation {j} coordinate {i}',{qs[i]:1,f't{j}':u-v},u))
        z=k.solve(names,constraints,qs[0])
        records[tag]=z
        state=z['status']
        if state=='fixed':
            require(z['dimension']==0,'check all coordinates')
            vals=list(map(Q,z['point']))
            state='valid' if min(vals[:n])>=0 and min(vals[n:])>=1 else 'outside'
        z['classification']=state
        return state
    require(infer('one_preparation',[a])=='free','one experiment')
    require(infer('collinear',[a,((50,20,30),(35,25,40))])=='free','parallel')
    require(infer('reverse',[a,b[::-1]])=='outside','reverse branch')
    require(infer('negative_target',[((4,0,0),(1,1,2)),((2,2,0),(0,2,2))])=='outside','outside simplex')
    require(infer('cross',[a,b])=='valid','intersection')
    q1,q2,q3,t1,t2=map(Q,records['cross']['point'])
    print('Synthetic preparations. Common target',q1,q2,q3,'coefficients',1-1/t1,1-1/t2)
    # Reveal only the first output of the third preparation.
    x=(60,20,20)
    xs=['y1','y2','y3']
    rows=[('response', {v:1,'a':q-u}, q) for v,u,q in zip(xs,x,[q1,q2,q3],strict=True)]
    rows.append(row('only first output',xs[:1],total=36))
    pred=k.solve(xs+['a'],rows,'y2')
    records['predict_third']=pred
    require(pred['status']=='fixed' and pred['dimension']==0,'predict')
    print('Third input',x,'observed 36. Outputs and coefficient',pred['point'])
    for key,check_y,expected in [('held_result',[36,26,38],'fixed'),
                                  ('held_violation',[36,27,37],'inconsistent')]:
        require(sum(check_y)==sum(x),'energy')
        z=k.solve(xs+['a'],rows+[row('check',[v],total=h) for v,h in zip(xs[1:],check_y[1:])],'y2')
        records[key]=z
        require(z['status']==expected,'check against held data')
    print('Controls: collinear free, reversed or negative rejected, changed output conserving total rejected.')


def cycle(k,records):
    """Pure-port prediction, then experimental directional ratios in tenths of dB."""
    labels=['p1','p2','p3','y32']
    def prepare(key,u,v,w,z,r):
        # The first two preparations identify relative weights; one reading fixes
        # the scale of the third. The sixth reading is not available here.
        p=k.solve(labels,[row('total',labels[:3],total=1),
            ('source 1',dict(p2=v,p3=-u),0),('source 2',dict(p1=z,p3=-w),0),
            ('source 3',dict(y32=v*w),u*z*r)],'y32')
        records[key]=p
        require(p['status']=='fixed' and p['dimension']==0,'positive cycle')
        x,y,h,last=map(Q,p['point'])
        scales=[u/y,w/x,r/x]
        require(v==h*scales[0] and z==h*scales[1] and last==y*scales[2],'ratios')
        print(key,'weights',x,y,h,'scales',*scales,'sixth',last)
        return last,max(scales)
    require(prepare('cycle',18,30,16,40,10)==(15,80),'synthetic case')
    require(prepare('over_budget',36,60,16,40,10)==(15,120),'cycle alone insufficient for B=100')
    # Liu et al., Sci Rep 5 (2015) 10190, Fig. 5 and discussion.
    # A row-dependent power normalization cancels in the cycle. No measured
    # quantity is a duration. The measured ASE response is used as a proxy
    # for a channel fraction, not as a closed three-reservoir calorimeter.
    known=[('D12',dict(h1=1,h2=-1),173),('D23',dict(h2=1,h3=-1),330),
           ('D31',dict(h3=1,h1=-1,D31=-1),0)]
    cols=['h1','h2','h3','D31']
    z=k.solve(cols,known,'D31')
    records['optical_prediction']=z
    require(z['status']=='fixed' and Q(z['value'])==-503,'cycle dB')
    print('Liu et al. conditional D31 prediction (dB)',Q(z['value'])/10)
    for name,value,expected in [('consistent_control',-503,'fixed'),('liu_observed',230,'inconsistent')]:
        z=k.solve(cols,known+[row('check D31',['D31'],total=value)],'D31')
        records[name]=z
        require(z['status']==expected,'decibel cycle test')
    print('D31 observed +23 dB. Cycle residual +73.3 dB. Diagnostic, not a significance test.')


def get_shares(k,records,d):
    # r^d enclosed mass, unit radius. No empirical range or final split is input.
    rows=[('radial shell moment',{'S':d+2},d),('trace',dict(S=-1,A=1,B=1,C=1),0),
          ('isotropy1',dict(A=1,B=-1),0),('isotropy2',dict(B=1,C=-1),0),
          ('rolling plane',dict(A=1,B=1,I=-1),0)]
    cols=['S','A','B','C','I']
    trace=k.solve(cols,rows,'I')
    records[f'moment_{d}']=trace
    missing=k.solve(cols,rows[:2]+rows[4:],'I')
    require(missing['status']=='free','without isotropy')
    records[f'no_isotropy_{d}']=missing
    I=Q(trace['value'])
    u,v=I.denominator,I.numerator
    cells=['port_'+str(i) for i in range(u+v+1)]
    # Unknown share for each block of i units of response weight, zero fresh input.
    # Only additivity under unit joins and the collective budget are supplied.
    joins=[row('fresh block',[cells[i+1]],[cells[i],cells[1]]) for i in range(u+v)]
    joins.append(row('assigned budget',[cells[-1]],total=1))
    part=k.solve(cells,joins,cells[u])
    records[f'shares_{d}']=part
    advance=Q(part['value'])
    spin=Q(part['point'][v])
    require(advance+spin==1 and spin==I*advance and advance==Q(3*(d+2),5*d+6),'fractions')
    print('exponent',d,'geometric I',I,'advance',advance,'spin',spin)
    return advance

def launch(k,records):
    predictions=[]
    for d in [1,2,3,4,5]:
        advance=get_shares(k,records,d)
        for H in (300,600,800,1000):
            r=k.solve(['K','D2'],[('allocated descent',{'K':1},advance*H),
                    ('spatial law',dict(D2=1,K=-4*828),0)],'D2')
            records[f'flight_{d}_{H}']=r
            predictions.append((d,H,math.sqrt(Q(r['value']))))
    return predictions

def score(predictions,folder):
    # Historical observations are accessed only after all predictions.
    recorded={300:800,600:1172,800:1328,1000:1500}
    with (folder/'ranges.csv').open('w',newline='') as stream:
        w=csv.writer(stream,lineterminator='\n')
        w.writerow(['exponent','H','predicted','conventional','recorded','residual'])
        errors={}
        for d,H,D in predictions:
            g=9.80665
            control=math.sqrt(2*g*H/(1+(2*d/(3*(d+2)))))*math.sqrt(2*828/g)
            require(abs(D-control)<1e-10,'traditional control')
            errors.setdefault(d,[]).append(D-recorded[H])
            w.writerow([d,H,f'{D:.9f}',f'{control:.9f}',recorded[H],f'{D-recorded[H]:+.9f}'])
    print('Only d=3 represents the assumed uniform sphere. Other d values are sensitivity tests.')
    print('RMSE in punti',[(d,round(math.sqrt(sum(e*e for e in es)/len(es)),6)) for d,es in errors.items()])

if __name__=='__main__':
    folder=Path(sys.argv[1])
    records={}
    k=Solver()
    allocation_grid(k,records)
    single_axis(k,records)
    routing(k,records)
    overlap(k,records)
    recover_weights(k,records)
    cycle(k,records)
    predictions=launch(k,records)
    require(k.calls==len(records),'all matrices retained')
    print('Systems solved',k.calls)
    (folder/'systems.json').write_text(json.dumps(records,ensure_ascii=False,indent=1)+'\n')
    score(predictions,folder)
