"""Does one calibration transfer? Uses a held reading per group.
This file is a separate analysis. Do not mix outcomes used for calibration here
with those of the fixed-physics runs in compute.py. All errors are pred - obs.
"""
from balance import Solver,Q,require
from models import read
from itertools import product
from math import sqrt
import json,sys

def nuclear():
    lines=read('capture.csv')
    masses=read('mass.csv')
    # Enumerate correlated boxes using the same D transition in both equations.
    def point(corners):
        a,b,c,d,e,f,g,h=corners
        waves=[1/(Q(row['lambda_trans_pm'])+eps*Q(row['u_lambda_trans_pm']))
               for eps,row in zip((a,b,c,d,e,f),lines)]
        dm=[Q(row['trap_u'])+eps*Q(row['u_trap_u']) for eps,row in zip((g,h),masses)]
        wD,wSi1,wSi2,wS1,wS2,wS3=waves
        return (wSi1+wSi2-wD)*dm[1]/((wS1+wS2+wS3-wD)*dm[0])-1
    control=point([0]*8)
    vertices=[point(t) for t in product([-1,1],repeat=8)]
    # Fractional-linear in each reciprocal and each mass separately; denominators
    # positive throughout. The extrema occur at corners even with D shared.
    low,high=min(vertices),max(vertices)
    require(low<0<high,'reported marginal boxes')
    info=[]
    for m in masses:
        name=m['isotope']
        inv=sum((1 if r['isotope']==name else -1)/Q(r['lambda_trans_pm']) for r in lines
                if r['isotope'] in (name,'2H'))
        info.append((name,int(10**11*Q(m['trap_u'])),round(inv*10**9)))
    return info,[float(x*10**6) for x in (control,low,high)]

def groups():
    # Normalization is constant across the rows of each group. Calibration rows
    # are used as supplied and any measured target is absent from prediction rows.
    yield 'range squared',[(str(h),h,D*D) for h,D in [(300,800),(600,1172),(800,1328),(1000,1500)]]
    yield 'photocell',[(str(l),Q(1,l)-Q(1,568),Q(mv-310,1000))
          for l,mv in [(365,1410),(405,1170),(436,860),(546,430)]]
    yield 'peak energy',[(r['angle_deg'],1,Q(r['electron_keV'])+Q(r['photon_keV']))
                         for r in read('compton.csv')]
    yield 'nuclear',nuclear()[0]

def run():
    k=Solver()
    info=[]
    for tag,group in groups():
        def row(i,x,y):return (i,{'gain':x},y)
        full=k.solve(['gain'],[row(*d) for d in group],'gain')
        require(full['status']=='inconsistent',tag+' central values should differ')
        print(tag,'exact fit to all recorded centers:',full['status'])
        ref,xx,yy=group[0]
        rows=[]
        for i,x,y in group[1:]:
            r=k.solve(['gain','reserve'],[row(ref,xx,yy),(i,{'gain':x,'reserve':-1},0)],'reserve')
            val=Q(r['value'])
            require(val==Q(yy)*x/xx,'single calibration')
            rows.append(r)
            if tag=='range squared':
                print(' H',i,'predicted range',f'{sqrt(val):.5f}','vs',sqrt(y))
            elif tag=='photocell':
                print(' nm',i,'predicted V',f'{float(val)+.31:.6f}','vs',float(y)+.31)
            elif tag=='peak energy':
                print(' degrees',i,'predicted total',float(val),'vs',float(y))
            else:print(' delta ppm',float((val/y-1)*10**6))
        info.append(dict(group=tag,full=full,predictions=rows))
    print('Nuclear (Si/S - 1) ppm, unrounded center and extrema in marginal box',
          *(f'{x:+.7f}' for x in nuclear()[1]))
    # Include the 568 nm reference in the voltage rounding error bound: for
    # each contrast |e_i| <= 2*0.005 V. Wavelengths treated as printed.
    rows=dict(groups())['photocell']
    low=max((y-Q('.01'))/x for _,x,y in rows)
    high=min((y+Q('.01'))/x for _,x,y in rows)
    require(low>high,'fixed wavelengths, rounding only')
    print('Photo common gain (eV nm), necessary lower and upper bounds',float(low),float(high))
    print('Systems solved',k.calls)
    return info
if __name__=='__main__':
    with open(sys.argv[1],'w') as f:json.dump(run(),f,indent=2)

