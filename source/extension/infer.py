"""Exact consistency for equatorial scalar readings. No fitting and no external solver.

Use python3 -B infer.py [case.json]. A case has a nonzero product P,
a common positive normalization W and a nonempty list of observations.
Each observation specifies label, kind (J, M, R, L or kappa), value and
for J/M a signed p. JSON numbers or rational strings are accepted.
The model fixes one common signed slope and one positive coupling.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
from pathlib import Path
import json
import sys

def number(value):
    return Q(str(value))

def polynomial(P,W,row):
    kind=row['kind']
    y=number(row['value'])
    if kind in ('J','M'):
        p=number(row['p'])
        if W<=1+p*p:
            raise ValueError('This protocol needs k squared = W-1-p squared > 0.')
        if kind=='J':
            return (Q(1),-2*p,p*p-16*y/(P*P))
        return (Q(0),Q(1),y/P-p)
    if kind=='R': return (Q(1),Q(0),W*y/(3*P))
    if kind=='L': return (Q(0),Q(1),-y)
    if kind=='kappa': return (Q(1),Q(0),-2*W*y)
    raise ValueError('Unknown kind '+kind)

def roots(equations):
    """Common nonzero real roots of monic linear and quadratic equations."""
    if not equations: return ['any nonzero real']
    a,b,c=equations[0]
    for u,v,w in equations[1:]:
        if not u:
            a,b,c=u,v,w
        elif a:
            # Monic quadratics with distinct linear terms force a single root.
            if v!=b:
                a,b,c=0,Q(1),(w-c)/(v-b)
            elif w!=c: return []
    if not a:
        x=-c/b
        return [str(x)] if x and all((u*x+v)*x+w==0 for u,v,w in equations) else []
    d=b*b-4*c
    if d<0: return []
    z=Q(isqrt(d.numerator),isqrt(d.denominator))
    if z*z==d:
        return [str(x) for x in sorted({(-b+z)/2,(-b-z)/2}) if x]
    return [f'({-b}{s}sqrt({d}))/2' for s in ('-','+')]

def assess(case):
    P,W=number(case['P']),number(case['W'])
    if not P or W<=1: raise ValueError('Require P nonzero and W greater than one.')
    rows=case['observations']
    if not 1<=len(rows)<=16: raise ValueError('Use 1 to 16 inputs for exhaustive subset enumeration.')
    eqs={r['label']:polynomial(P,W,r) for r in rows}
    if len(eqs)!=len(rows): raise ValueError('Observation names must be distinct.')
    conflicts=[]
    fits={}
    for size in range(1,len(eqs)+1):
        for subset in combinations(eqs,size):
            if any(set(prev).issubset(subset) for prev in conflicts): continue
            sol=roots([eqs[k] for k in subset])
            if sol: fits[subset]=sol
            else: conflicts.append(subset)
    print(case.get('name','unnamed case'))
    print('Joint slopes:',fits.get(tuple(eqs),[]))
    print('Minimal conflicts:',conflicts)
    for keys in conflicts:
        for omitted in keys:
            small=tuple(k for k in keys if k!=omitted)
            print('  retain',small,'possible slopes',fits.get(small,roots([])))
    return fits.get(tuple(eqs),[]),conflicts

if __name__=='__main__':
    if len(sys.argv)>1:
        assess(json.loads(Path(sys.argv[1]).read_text(),parse_float=str))
    else:
        if not __debug__: raise RuntimeError('Enable assertions')
        case=json.loads(Path(__file__).with_name('conflict.json').read_text(),parse_float=str)
        assert assess(case)==([],[('A','B','curvature')])
        case['observations'][2]['value']=12
        case['name']='Positive control'
        assert assess(case)==(['1'],[])
        assert len(roots([(Q(1),Q(0),Q(-2))]))==2
        assert not roots([(Q(1),Q(0),Q(0))])
        assert not roots([(Q(1),Q(0),Q(1))])
        assert roots([(Q(1),Q(-3),Q(2)),(Q(0),Q(1),Q(-2))])==['2']
        assert not roots([(Q(1),Q(1),Q(2)),(Q(1),Q(1),Q(3))])
        print('PASS. Exact scalar model with a common signed branch. Synthetic inputs.')

