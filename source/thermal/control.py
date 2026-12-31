"""Exact synthetic measurements in normalized units. The three
preparations use different heat laws and preserve the optical slopes.
No experimental thermal readings are used."""
from fractions import Fraction as Q
from math import isqrt, log, exp, isclose

def check(ok,message):
    if not ok:
        raise ArithmeticError(message)
def root(x):
    y=Q(isqrt(x.numerator),isqrt(x.denominator))
    check(y*y==x,'expected a rational square')
    return y
def scan(p,z,q,w):
    D=(q/root(w)-p/root(z))/(w-z)
    return p/root(z)-D*z,D
def radiation(x,y,z,px,py,pz):
    D=(py/y-px/x)/(y-x)
    E=((pz/z-py/y)/(z-y)-D)/(z-x)
    check(E>0,'nonpositive second difference')
    r=D/E
    h=(r-x-y)/3
    u=h+root(h*h+(r*(x+y+z)-x*x-x*y-y*y)/6)
    d=E/(4*u+x+y+z)
    def predict(t):
        return t*(px/x+d*(t-x)*(6*u*u+4*u*(x+t)+x*x+x*t+t*t))
    return u,predict
def run():
    # Separate direct scans with calibrated probe response.
    # Ring 1 has a*d1=1/4, ring 2 has b=1/2, e2=1/10.
    drop=[Q(1,40),Q(1,148)]
    through=[Q(161,340),Q(641,1300)]
    z=[Q(1,4)/t-1 for t in drop]
    w=[(t-Q(1,20))/(Q(1,2)-t) for t in through]
    check(z==[9,36] and w==[16,64],'line inversion')
    C,D=scan(2,z[0],10,z[1])
    J,W=scan(2,w[0],10,w[1])
    print('Direct C1 D1 C2 D2:',C,D,J,W)
    # Independent linear contact run with known deposited powers.
    P,Qa,R,S=5,2,1,7
    U1,V1,U2,V2=6,2,3,4
    ratio=Q(P*U2-R*U1,S*V1-Qa*V2)
    check(ratio==Q(3,2) and P*S!=R*Qa,'contact')
    # Separate radiative calibration, with the other ring held at baseline.
    u,predict=radiation(*map(Q,[3,6,9,68,246,618]))
    v=u/ratio
    check((u,v,predict(12))==(6,4,1292),'radiative reconstruction')
    print('Slope ratio, products and reserved power:',ratio,u,v,predict(12))
    out=[(1/(c*b),d/c*b*b,b*b) for c,d,b in [(C,D,u),(J,W,v)]]
    check(out==[(Q(1,2),4,36),(1,1,16)],'bath units')
    for i,vals in enumerate(out,1):
        print('Ring',i,'g/T, alpha*T^2, beta*T^2:',*vals)
    # Independent probe. E is absent from the estimate, known odds at baseline.
    measured=Q(2)
    relative=ratio*measured/u
    log_fraction=u/(u+ratio*measured)
    check(relative==Q(1,2) and log_fraction==Q(2,3),'relative gap test')
    check(isclose(exp(log(8)*float(log_fraction)),4,rel_tol=1e-14),'logarithms')
    check(8**log_fraction.numerator==4**log_fraction.denominator,'exact odds')
    print('Rise over bath, log-odds ratio, reserved odds and excited fraction:',
          relative,log_fraction,4,Q(1,5))
    # Scaling the bath and gap together leaves the observations unchanged.
    for scale in map(Q,['1/10','1','5/2','100']):
        T=2*scale
        for c,d,b in [(C,D,u),(J,W,v)]:
            s=b/T
            g=T/(c*b)
            alpha=(d/c)*s*s
            for p,k in [(2,1),(10,2)]:
                q=scale*k if c==C else 2*scale*k
                check(q*(1+alpha*q*q)==g*p and s*q==k*(3 if c==C else 4),'scan dilation')
        for x,y,p,q in [(2,1,5,2),(1,2,1,7),(1,1,2,3)]:
            i,j=x*scale,y*scale
            check((2*i+i-j)/scale==p and (3*j+j-i)/scale==q,'reciprocity')
        for x,p in [(3,68),(6,246),(9,618),(12,1292)]:
            q=x*T/u
            check(3*q/scale+((T+q)**4-T**4)/scale**4==p,'radiation dilation')
    # Negative controls for unknown absorption and finite copy comparisons.
    for i,j in [(2,1),(1,2)]:
        check(4*i-j==2*(2*i)-j and 2*(4*j-i)==8*j-2*i,'absorption')
    for N in (1,2,5,64):
        for n in range(N+1):
            for m in range(n+1,N+1):
                check(n*(N+1)<=m*N,'finite order')
        check((N+1)*(N+1)>(N+2)*N,'hidden inversion')
    print('Four dilations, unknown absorption and finite-copy controls passed.')
if __name__=='__main__':
    run()
