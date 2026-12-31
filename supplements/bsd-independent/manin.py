"""A rational identity eliminating the central Manin symbol at level 389."""
from fractions import Fraction
from collections import Counter
from math import lcm
N = 389

def index(c, d):
    assert (c % N, d % N) != (0, 0)
    return c * pow(d, -1, N) % N if d % N else N

def rows(include_even=False):
    for kind in (['S', 'R', 'even', 'T2'] if include_even else ['S', 'R', 'T2']):
        seen=set()
        for i in range(N+1):
            c,d=(i,1) if i<N else (1,0)
            if kind=='S':
                terms=[i, index(d,-c)]
            if kind=='R':
                terms=[i,index(d,-c-d),index(-c-d,c)]
            if kind=='even':
                j=index(-c,d)
                if i>=j: continue
                yield (kind,i),{i:1,j:-1}
                continue
            if kind=='T2':
                terms=[i,i,index(2*c,d),index(c,2*d),index(2*c,c+d),index(c+d,2*d)]
            key=tuple(sorted(terms))
            if key not in seen:
                yield (kind,i),dict(Counter(terms))
                seen.add(key)

def add(row,other,t):
    for k,v in other.items():
        w=row.get(k,0)+t*v
        if w: row[k]=w
        else: row.pop(k,None)

def witness(include_even=False):
    table={}
    for name,row in rows(include_even):
        comb={name:1}
        while row:
            i=max(row)
            if i not in table: break
            u,v=table[i]
            z=-row[i]
            add(row,u,z)
            add(comb,v,z)
        if not row: continue
        i=max(row)
        t=Fraction(1,row[i])
        table[i]=({k:w*t for k,w in row.items()},{k:w*t for k,w in comb.items()})
        if i==0:
            den=lcm(*(x.denominator for x in table[i][1].values()))
            return den,{k:int(x*den) for k,x in table[i][1].items()}
    raise ValueError(f"No certificate in span of {len(table)} pivots")


def space(kinds):
    """Integer-in-Q row elimination. Return dimension and whether m_0 is forced to vanish."""
    pivots={}
    for (kind,_),row in rows():
        if kind not in kinds:
            continue
        while row:
            i=max(row)
            if i not in pivots:
                v=Fraction(1,row[i])
                pivots[i]={k:w*v for k,w in row.items()}
                break
            add(row,pivots[i],-row[i])
    return N+1-len(pivots), 0 in pivots


def verify():
    from pathlib import Path
    from ast import literal_eval
    import re
    assert __debug__
    den,c=witness()
    check={}
    for name,row in rows():
        if name in c:
            add(check,row,c[name])
    assert check=={0:den} and den==290
    src=Path(__file__).with_name('Manin389.lean').read_text()
    actual=literal_eval(re.search(r'def witness : Witness := (\[.*?\n\])',src,re.S)[1])
    assert sorted(actual)==sorted((['S','R','T2'].index(k),i,v) for (k,i),v in c.items())
    print("Rational witness matches Lean:", len(c), "rows.", sorted(Counter(k for k,i in c).items()))
    print("Surviving coordinate and weight:",check)
    for ks in [('S','R'), ('S','R','T2')]:
        dim,zero=space(ks)
        print(ks,"dimension:",dim,"central vanishing forced:",zero)
        assert dim>0 and zero==('T2' in ks)
    # Changing a multiplier invalidates the identity.
    first=next(iter(c))
    add(check, dict(rows())[first],1)
    assert check!={0:den}
    print("A changed multiplier is rejected.")

if __name__=="__main__":
    verify()
