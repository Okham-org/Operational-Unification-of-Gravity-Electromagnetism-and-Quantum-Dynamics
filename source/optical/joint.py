"""Cross-route tests under a single pair of effective floors over the scan.
The exact bounds use outer rational enclosures of the dB conversions.
All inputs are Table 1 pair summaries. See liu_power.py for protocol limits.
"""
from fractions import Fraction as Q
from math import log10, sqrt
from liu_power import power_interval, check

def prepare(rows):
    # Positive oriented ratios. Only 11 and 13 dBm enter this function.
    terms=[]
    for A,B,C in (tuple(10**(d/100) for d in row) for row in rows):
        terms.append((1-1/A,B*(C-1),B-1))
    (p,q,r),(s,t,u)=terms
    det=p*t-q*s
    alpha,beta=(r*t-q*u)/det,(p*u-s*r)/det
    check(alpha>0 and beta>0,'nonpositive inferred parameters')
    print(f'Fixed floor estimates e1={1/(1+alpha):.9f}, e2={beta/(1+beta):.9f}')
    print(f'Central cap on D31: {10*log10(1+1/beta):.6f} dB')
    (a,b,c),(d,e,f)=rows
    def low(x):return power_interval(Q(x-5,100))[0]
    def high(x):return power_interval(Q(x+5,100))[1]
    check(low(a)>=10 and high(b)<224 and low(c)>28, '11 dBm bounds')
    check(high(d)<20 and low(e)>446 and high(f)<90, '13 dBm bounds')
    # 18α+120960β≤4460, 19α+793880β≥8900.
    beta_min=Q(18*8900-19*4460,18*793880-19*120960)
    check(beta_min==Q(3773,599580),'elimination')
    cap=1+1/beta_min
    check(cap<160 and 160**200<10**441,'ratio cap must be below 22.05 dB')
    print(f'Perturbed lower rows only: beta >= {beta_min}, C < {cap} < 160.')
    return alpha,beta

def complete(params,first_two):
    alpha,beta=params
    A,B=[10**(d/100) for d in first_two]
    C=1+(B-1-alpha*(1-1/A))/(beta*B)
    check(C>1,'unphysical solution')
    print(f'With A and B at 15 dBm: conditional D31={10*log10(C):.6f} dB')

def compare(reserved):
    check(power_interval(Q(reserved-5,100))[0]>177,'15 dBm bound')
    print('Third contrast with -0.5 dB perturbation still exceeds 177 in linear units.')
    H=10**(reserved/200)
    print(f'Independent split constraint at the nominal contrast: m < {1/H:.7f}, floor < {1/H**2:.7f}')
    s=sqrt(.001)
    print(f'For a hypothetical floor 0.001: m <= {(1-H*s)/(H-s):.7f}')

if __name__ == '__main__':
    parameters=prepare(((105,230,150),(125,270,190)))
    complete(parameters,(173,330))
    compare(230)
