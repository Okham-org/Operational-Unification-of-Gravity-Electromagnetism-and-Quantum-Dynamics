"""Conventional controls and observations. Run after compute.py.
Every residual below is estimate minus recorded, including for the gamma data.
"""
import math,csv,sys,json
from math import cos,radians,sqrt
from statistics import mean
from pathlib import Path
from mech import control as mech
from models import read
from balance import require

def references():
    conventional={}
    for H,D in zip(mech.RELEASES,mech.RANGES):
        conventional['G'+str(H)]=(mech.launch(H,mech.TABLE),D)
    conventional['J']=(mech.stir(mech.RESISTANCE)[-1],mech.CORRECTED_RISE)
    c,h,e=299792458,6.62607015e-34,1.602176634e-19
    conventional['T']=((9.7979441+9.7965514)*452.596/(2*c*c)*1e18,49337.8)
    photo={365:1.41,405:1.17,436:.86,546:.43}
    for l,V in photo.items():
        conventional['P'+str(l)]=(.31+(h/e)*(c/(l*1e-9)-c/(568e-9)),V)
    for row in read('compton.csv'):
        deg=row['angle_deg']
        obs=float(row['photon_keV'])
        conventional['electron'+deg]=(661.6-float(row['electron_keV']),obs)
        conventional['angle'+deg]=(661.6/(1+661.6/511*(1-cos(radians(float(deg))))),obs)
    spec=read('capture.csv')
    def wave(r):return 1/float(r['lambda_trans_pm'])
    ref,=(wave(r) for r in spec if r['role']=='reference')
    trap={r['isotope']:float(r['trap_u']) for r in read('mass.csv')}
    for name,dm in trap.items():
        known=sum(wave(r) for r in spec if r['isotope']==name and r['role']=='debit')
        held,=(wave(r) for r in spec if r['isotope']==name and r['role']=='reserved')
        conventional[name]=(dm/.0013310250506+ref-known,held)
        other,=(n for n in trap if n!=name)
        inv_k=(sum(wave(r) for r in spec if r['isotope']==other)-ref)/trap[other]
        conventional['cross'+name]=(dm*inv_k+ref-known,held)
        H=931494103.72/(1000*inv_k)
        for l,V in photo.items():
            conventional['bridge'+other+'_'+str(l)]=(.31+H*(1/l-1/568),V)
    return conventional

def report(records,table):
    ref=references()
    cases=records['cases']
    require(len(ref)==len(cases)==len({r['id'] for r in cases}),'cardinality')
    print('Systems solved',records['systems_solved'],'cases',len(cases),'single omissions',records['omissions'])
    writer=csv.writer(table,lineterminator='\n')
    writer.writerow(['case','group','unit','relational','conventional_same_inputs','recorded','residual_relational','residual_conventional','numerical_delta'])
    groups={}
    for r in cases:
        key,group,val=r['id'],r['group'],r['estimate']
        other,obs=ref[key]
        diff=val-other
        require(abs(diff)<(5e-6 if key.startswith('angle') else 1e-7),'calibration or arithmetic mismatch '+key)
        groups.setdefault(group,[]).append((val-obs,other-obs,diff))
        writer.writerow([key,group,r['unit'],*[f'{x:.14g}' for x in (val,other,obs,val-obs,other-obs,diff)]])
    print('Group, N, MAE, RMSE, conventional RMSE, max |numerical difference|, mean signed error')
    for key,rows in groups.items():
        a,b,d=zip(*rows)
        rms=lambda z:sqrt(mean(x*x for x in z))
        print(f'{key:18} {len(a):2d}',*(f'{x:.9g}' for x in (mean(map(abs,a)),rms(a),rms(b),max(map(abs,d)),mean(a))))
    print('Compared at fixed inputs. Different protocols on the same recorded events are not independent.')
    for r in cases:
        if r['id'].startswith('bridge') and r['id'].endswith('_365'):
            from fractions import Fraction
            print('H(eV nm)',r['group'],float(Fraction(r['full']['point'][1])))
    def get(label):return next(r['estimate'] for r in cases if r['id']==label)
    for name in ['29Si','33S']:
        print(name,'cross calibration dE (historical eV)',(get('cross'+name)-ref[name][1])*1239841.91)
    print('Joule % vs raw',100*(get('J')/mech.RAW_RISE-1),'corrected',100*(get('J')/mech.CORRECTED_RISE-1))
    print('Tokyo central discrepancy, in quadrature units assuming no covariance',
          (get('T')-49337.8)/math.hypot(4.3,1.4))
if __name__=='__main__':
    with open(sys.argv[2],'w',newline='') as f:report(json.loads(Path(sys.argv[1]).read_text()),f)
