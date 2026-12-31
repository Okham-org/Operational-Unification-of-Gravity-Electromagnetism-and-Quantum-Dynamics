"""Conditional six-path prediction. Standard library only, no fitted coefficients.
Call with an independent parameter JSON file or --check for algebraic controls.
Only the named inputs are accepted, with no numerical fallbacks."""
import json,sys,math,itertools
FIELDS='P g1 g2 A B U V L m r s h a b k e f d c'.split()

def require(ok,why):
    if not ok:raise ValueError(why)

def heat(alpha,F):
    # q*(1+alpha*q*q)=F. This branch is monotone. Keep both bracketing endpoints.
    lo,hi=0.0,F
    for _ in range(160):
        q=lo+(hi-lo)/2
        if q==lo or q==hi:break
        if q*(1+alpha*q*q)<F:lo=q
        else:hi=q
    ans=lo+(hi-lo)/2
    require(math.isclose(ans*(1+alpha*ans*ans),F,rel_tol=1e-12),'unresolved thermal root')
    return ans

def prediction(params):
    require(set(params)==set(FIELDS),'Required independent inputs: '+' '.join(FIELDS))
    P,g1,g2,A,B,U,V,L,m,r,s,h,a,b,k,e,f,d,c=[float(params[j]) for j in FIELDS]
    require(all(math.isfinite(float(x)) and float(x)>0 for x in params.values()),'positive finite inputs')
    require(0<m<=0.5 and L<1 and r<1 and s<=1 and h<=1,'pump path factors')
    require(a>=b and a+b<=1 and k<=1 and e+d<=1 and f+c<=1,'passivity or splitter order')
    F,G=P*g1,P*g2
    q12,q23=heat(A,F),heat(B,G)
    H=lambda i,z:(i+z)/(1+z)
    X=s/(1+B*q23*q23)
    Y=r*H(h,A*q12*q12)
    z11,z12,z13=[U*q*q for q in (heat(A,L*F),q12,heat(A,X*F))]
    z21,z22,z23=[V*q*q for q in (heat(B,m*G),heat(B,Y*G),q23)]
    T={'12':a*d/(1+z11),'21':a*d/(1+z12),
       '23':k*H(e,z12)*c/(1+z22),'32':k*c/(1+z23)*H(e,z13),
       '31':b*H(f,z23),'13':b*H(f,z21)}
    require(all(math.isfinite(x) and 0<=x<=1 for x in T.values()),'fractions')
    require(243*m*m*T['31']**3 <= 64*b*b*T['13']*(1+1e-12),'scaled cubic')
    if b<=m:require(243*T['31']**3 <= 64*T['13']*(1+1e-12),'matched cubic')
    return T

def checks():
    # Dimensionless consistency witnesses only. No device values and no observations.
    count=0
    for P,m,loss,probe,scale in itertools.product((.125,1.,2.,8.),(.125,.375),
            (.5,1.),(.125,1.),(.25,1.)):
        p=dict(P=P,g1=1,g2=.5,A=.25,B=1,U=probe,V=2*probe,L=.25,m=m,
               r=.5,s=.75,h=.25,a=.5*loss,b=m*loss,k=loss,e=.25,f=.125,d=.5,c=.75)
        t=prediction(p)
        q=prediction(dict(p,a=p['a']*scale,b=p['b']*scale,k=p['k']*scale))
        require(all(math.isclose(q[i],scale*t[i]) for i in t),'pair scaling')
        require(all(t[i]>t[i[::-1]] for i in ('12','23','31')),'order')
        require(all(sum(y for j,y in t.items() if j[0]==i)<=1 for i in '123'),'balance')
        require(t['21']*(1-t['32'])+t['31']*(1-t['23'])<=(1-t['23'])*(1-t['32']),'joint')
        require(243*t['31']**3<=64*t['13'],'cubic')
        count+=1
    # Counterexample from ForwardLimits.wavelength_control at two wavelengths.
    w=prediction(dict(P=2,g1=1,g2=1,A=1,B=1,U=1,V=2,L=.25,m=17/128,
               r=.5,s=.75,h=.25,a=.5,b=2/5,k=1,e=.25,f=.01,d=.5,c=.75))
    require(243*w['31']**3>64*w['13'],'missing inter-band condition')
    print('Unequal-feed negative control passed.',flush=True)
    print(count,'synthetic algebraic controls passed. No device readings supplied.',flush=True)

if __name__=='__main__':
    if sys.argv[1:]==['--check']:checks()
    elif len(sys.argv)==2:
        with open(sys.argv[1]) as f:print(json.dumps(prediction(json.load(f)),indent=2))
    else:raise SystemExit('Provide a parameter file. Required keys: '+' '.join(FIELDS))
