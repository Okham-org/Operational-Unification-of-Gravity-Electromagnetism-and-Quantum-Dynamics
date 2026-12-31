"""Two exact counterexamples for a scalar energy record. No experimental data.
Exact elimination checks the projection from the coarse summary to both readouts.
These tests assume the physical preparations and ideal response laws.
"""
from balance import Solver, require
import json

def pair(k,label,coordinate,target,positive,negative):
    # A and B label the two preparations. Occupations form the line segment
    # joining two admissible end states. A pure trial is one endpoint.
    cols=['A','B',coordinate,target]
    core=[('total weight',{'A':1,'B':1},1),
          ('coarse reading',{'A':1,'B':1},1),
          ('resolved witness',{'A':1,'B':-1,coordinate:-1},0),
          ('instrument',{'A':positive,'B':negative,target:-1},0)]
    def test(value):
        return k.solve(cols,core+([] if value is None else [('resolve',{coordinate:1},value)]),target)
    free,hi,lo=test(None),test(1),test(-1)
    require(free['status']=='free' and hi['value']==str(positive) and lo['value']==str(negative),label)
    return dict(name=label,coarse=free,resolved_plus=hi,resolved_minus=lo)

if __name__=='__main__':
    k=Solver()
    # B reverses at fixed charge, fixed perpendicular momentum and |B|.
    # x-basis readout of (|0> +/- |1>)/sqrt(2) at equal energy populations.
    print(json.dumps([pair(k,'magnetic deflection','orientation','signed_bend',1,-1),
                      pair(k,'two-level phase','coherence','bright_probability',1,0)],indent=2))

