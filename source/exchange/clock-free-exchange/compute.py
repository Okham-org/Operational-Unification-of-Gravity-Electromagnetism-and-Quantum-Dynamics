"""Compute all predictions before scoring the observations. Python 3.11+."""
from balance import Solver, require, Q
from models import all_cases, decode
import json


def run():
    k=Solver()
    out=[]
    nremove=0
    for case in all_cases():
        def solve(extra):
            return k.solve(case.variables,case.balances+extra,case.target)
        basic=solve([])
        require(basic['status']=='free',case.label+' bare')
        res=solve(case.closures)
        require(res['status']=='fixed',case.label+' identified')
        reverse=k.solve(case.variables,list(reversed(case.balances+case.closures)),case.target)
        require(res['value']==reverse['value'],'equation order')
        removals={}
        for i,(tag,_,_) in enumerate(case.closures):
            rec=solve(case.closures[:i]+case.closures[i+1:])
            require(rec['status']=='free','unexpected redundancy '+case.label+' '+tag)
            removals[tag]=rec
            nremove+=1
        val=decode(case,Q(res['value']))
        out.append(dict(id=case.label,group=case.group,unit=case.unit,decode=case.decode,
            estimate=val,base=basic,full=res,omit=removals))
    # Controls. Identifiability concerns a reading, even if a split is still free.
    total=[('energy',dict(left=1,right=1),10)]
    w=['left','right','read']
    def observable(u,v):
        return k.solve(w,total+[('readout',dict(read=1,left=-u,right=-v),0)],'read')
    tests={'common':observable(3,3),'distinct':observable(3,2),
           'infeasible':k.solve(['left','right'],total+[('bad',dict(left=1,right=1),11)],'left')}
    require(tests['common']['value']=='30' and tests['common']['dimension']==1,'factor')
    require(tests['distinct']['status']=='free' and tests['infeasible']['status']=='inconsistent','controls')
    # Chain with unresolved distribution and a calibrated loss and two ports.
    # B=7 with 2 lost; the remaining split is unknown until a second detector resolves it.
    links=[('source',{'a':1,'b':1,'loss':1},7),('calibrated loss',{'loss':1},2),
           ('joint response',{'a':1,'b':1,'read':-1},0)]
    chain=['a','b','loss','read']
    for name,target,more in [('chain_total','read',[]),('chain_port','a',[]),
           ('chain_full','a',[('contrast',{'a':1,'b':-1},1)])]:
        tests[name]=k.solve(chain,links+more,target)
    require(tests['chain_total']['value']=='5' and tests['chain_port']['status']=='free'
            and tests['chain_full']['value']=='3','chain')
    result={'systems_solved':k.calls,'cases':out,
            'omissions':nremove,'controls':tests}
    return result
if __name__=='__main__':
    r=run()
    print(json.dumps(r,indent=2,ensure_ascii=False,allow_nan=False))
