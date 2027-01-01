"""Small rational controls. No data are observations of nature."""
from fractions import Fraction as F

def check(ok):
    if not ok:
        raise ArithmeticError("control failed")

def W(k, e, r):
    return 1-2*k*e/r

for k in (F(9,10), F(1)):
    check(2*W(k,1,3*k)==W(k,1,6*k))
    print("k", k, "W at E=1 and r=5/2", W(k,1,F(5,2)),
          "critical radius", 3*k, "squared ratio", W(k,1,3*k)/W(k,1,6*k))
for r in (F(4), F(8), F(100)):
    # m=1, C=1, strictly beyond r=3m
    L=1+1/(r-3)**2
    dL=-2/(r-3)**3
    w=1-2/r
    B=w*L
    dB=2*L/r**2+w*dL
    A=1/(r-2)
    J=-2*A-A*A
    rho=1-B-r*dB
    pr=2*B*A-1+B
    pt=B*(J+A)+r*dB*(A+1)/2
    check(rho+pr>0 and rho+pt==0 and B!=w)
    print("outer control r",r,"W",w,"B",B,"null sums",rho+pr,rho+pt)
for d in (F(0),F(1)):
    for x in (F(1),F(3,2),F(2)):
        S=d*(1-x**3)/3
        for j in (3,4):
            q=x*x+j*x**4
            dq=2*x+4*j*x**3
            p=(-x*x+j*x**4-d)/3
            rho=q+S
            R=4*q-x*dq
            U=R+d*(4*x**3+2)/3
            f=1+d*x
            check(0<p<rho and R==2*x*x)
            check(x*(dq-d*x*x)==3*(rho+p))
            check(U-R*f+2*q*(f-x*d)==2*rho)
            check(2*x*dq*f==(x*x*dq+4*x*q)*d+6*(rho+p))
        print("cosmology D",d,"x",x,"residual",S)
print("PASS exact controls")
