"""Stationary synthetic preparation for the five-reading test.
These values exercise the effective equations, not a measured device.
The formal checks of the paths and rejection are in FiveReadings.lean.
"""
from fractions import Fraction as Q
from math import sqrt, isclose
from pathlib import Path
import runpy

heat=runpy.run_path(str(Path(__file__).resolve().parents[1]/'forward/predict.py'))['heat']

def check(close, label):
    if not close:
        raise ArithmeticError(label)

def close(x,y):
    return isclose(x,y,rel_tol=1e-13,abs_tol=1e-15)

def run():
    # Normalized temperature rises. Values 0 and 1 at the cold probe
    # are boundary cases, outside the older interior-only parameter parser.
    A,U,F,L=1.,4.,2.,5/16
    B,V=1600/22739,6/7
    G,m,h=1+B,1/2,1/2
    s=G*(23/24)*sqrt(11/12)
    r=(4/3)*sqrt(7/18)*(1+B*7/18)/G
    check(0<s<1 and 0<r<1,'feeding')
    X=s/(1+B*heat(B,G)**2)
    Y=r*(h+A*heat(A,F)**2)/(1+A*heat(A,F)**2)
    z=[U*heat(A,p)**2 for p in (L*F,F,X*F)]+[V*heat(B,p)**2 for p in (m*G,Y*G,G)]
    check(all(close(x,y) for x,y in zip(z,[1,4,11/3,189/800,1/3,6/7],strict=True)),'detunings')
    x,y,v,w,q,u=z
    values=[.5/(1+x),.5/(1+y),y/(1+y)/(1+q),v/(1+v)/(1+u),.5*u/(1+u),.5*w/(1+w)]
    exact=list(map(Q,('1/4','1/10','3/5','11/26','3/13','189/1978')))
    check(all(close(x,y) for x,y in zip(values,exact,strict=True)),'transmissions')
    j,k,l,n,t,actual=exact
    lower=t/(1-n)
    upper=min(Q(1,2),1-max(j,k/(1-l)))
    a=Q(1,3)
    check(2*a+t*a*a==3*t,'stationary point')
    b=max(lower,min(a,upper))
    threshold=t*b**3/(b-t+b*b*t)
    check(threshold==Q(24,335) and Q(1,15)<Q(7,100)<threshold<actual,'exclusion')
    print('Synthetic preparation, T12 T21 T23 T32 T31 T13:',*exact)
    print('Interval endpoints:',lower,upper,'Threshold:',threshold,'Rejected alternative: 7/100')
if __name__=='__main__':
    run()
