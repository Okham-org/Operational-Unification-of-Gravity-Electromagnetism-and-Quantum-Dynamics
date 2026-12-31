"""Calibrations in Sections 18.5.1, 18.9.1, 18.11-12, and 19.3.1.
All constants are measured or supplied. Uses only Python's standard library.
"""
from pathlib import Path
from math import hypot, sqrt, log1p, pi, isclose
import csv
from recoil import a, b, r, s, D, c, check, reserve_cs, h, R, e
root=Path(__file__).resolve().parents[1]
def rows(name):
    with (root/'exchange'/'clock-free-exchange'/'quanta'/name).open() as f:
        return list(csv.DictReader(f))

reserve_cs()
lines=rows('capture.csv')
mass=rows('mass.csv')
# Predict each reserved inverse wavelength from the recoil-based scale.
def predict(K):
    out=[]
    for m in mass:
        others=sum(D(1)/D(j['lambda_trans_pm'])*(-1 if j['role']=='reference' else 1)
            for j in lines if j['isotope'] in (m['isotope'],'2H') and j['role']!='reserved')
        out.append(D(m['trap_u'])/K - others)
    return out

predictions=[]
for label,relative,recoil in [('Rb',a,r),('Cs',b,s)]:
    K=relative*recoil/c*10**12
    inv=(c*e/(2*R*relative*recoil)).sqrt()
    pred=predict(K)
    predictions.append(pred)
    print(label,'K pm',f'{K:.14f}','mass kg',f'{h/recoil:.12E}','inverse alpha',f'{inv:.11f}')
    print('held inverse wavelengths, 1/pm',*(f'{z:.12f}' for z in pred))
for m,rb,cs in zip(mass,*predictions,strict=True):
    ref,=(D(j['lambda_trans_pm']) for j in lines if j['isotope']==m['isotope'] and j['role']=='reserved')
    print(m['isotope'],'Rb minus Cs prediction',f'{rb-cs:.8E}','Rb minus observed',f'{rb-1/ref:.8E}')
    check(abs(rb-cs)<abs(rb-1/ref),'relative effect')
C=float(c)
for name,z,u,d in [('Chou',4.1e-17,1.6e-17,.33),('Bothwell',-9.8e-20,2.3e-20,-.001)]:
    print(name,'linear g',C*C*z/d,C*C*u/abs(d))
H,dH=452.596,.013
shift,dr=49337.8e-18,4.3e-18
g=C*C*log1p(shift)/H
sg=hypot(C*C*dr/(1+shift)/H,g*dH/H)
print('Tokyo inverse g, diagonal uncertainty',g,sg)
print('Rb splitting fraction, 2020 recoil',float(r)*6834682610.9043126/C**2)
# Apparatus values as in compatibility/benchmark.py.
B,L,Rb,M=.0465,.05,.00955,1.5
beta=(B/hypot(B,2*L))**3
def infer(f,d):
    return 4*pi*pi*.00540*f*L*B**2*(1+.4*(Rb/L)**2)/(M*(498.2+d)**2*(1-beta))
def scales(G):
    hbar=float(h)/(2*pi)
    length=sqrt(hbar*G/C**3)
    return G,length,length/C,sqrt(hbar*C/G)
ref=scales(6.67430e-11)
for tag,row,base in zip(['G','Planck length','Planck time','Planck mass'],
        zip(*map(scales,[infer(.85,6),infer(1,0),infer(1.15,-6)])),ref):
    print(tag,'center, lower, upper, comparison; deviation (%)',
          *(f'{x:.8e}' for x in [row[1],min(row),max(row),base]),f'{100*(row[1]/base-1):.6f}')
check(isclose(ref[1],1.616255e-35,rel_tol=5e-7),'reference length')
A=[1,.5,-.5]
F=[1,-1,-1]
for v in [A,F]:
    print('log-sensitivity norm',hypot(*v))
print('1% independent log errors, log ratio uncertainty %',hypot(*(A+F)))
for j in [1,10,100]:
    print('one extra count starting at',j,'relative change %',100*(sqrt(j/(j+1))-1))
