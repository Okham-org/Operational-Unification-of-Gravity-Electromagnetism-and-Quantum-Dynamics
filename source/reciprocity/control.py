"""Exact synthetic measurements. Units are normalized and chosen here."""
from fractions import Fraction as F
def check(ok):
    if not ok: raise ArithmeticError('failed control')
def link(P,Q,K,L,H,a,b):
    D=K*L+(K+L)*H
    x=((L+H)*P+H*Q)/D
    y=((K+H)*Q+H*P)/D
    check((K*x+H*(x-y), L*y-H*(x-y))==(P,Q))
    return a*x,b*y
def rect(P,Q,off=False):
    return link(P,Q,1,1,F(0) if off else F(1,2) if P>=Q else F(1,4),1,1)
def linear(P,Q,off=False):
    return link(P,Q,F(4,5),1,F(0) if off else F(1,3),F(4,5),1)
def show(z):return tuple(map(str,z))
p,q,r,s=F(5,2),F(1,2),F(3,4),F(9,4)
for P,Q,ans in ((p,q,(2,1)),(r,s,(1,2))):
    check(rect(P,Q)==linear(P,Q)==ans)
    check(rect(P,Q,True)==linear(P,Q,True)==(P,Q))
    print('Both models',show((P,Q)),'->',show(ans))
X,Y=rect(p,q)
U,V=rect(r,s)
ratio=(p*U-r*X)/(s*Y-q*V)
check(p*s!=r*q and ratio==F(4,5))
print('Two-column estimate',ratio,'actual ratios 1 and 4/5')
for fn,ans in ((rect,(1,1)),(linear,(F(20,21),F(22,21)))):
    on,off=fn(F(1),F(1)),fn(F(1),F(1),True)
    check(on==ans and off==(1,1))
    print('Reserved (1,1)',fn.__name__,'on',show(on),'off',show(off))
for fn,t in ((rect,F(1)),(linear,F(4,5))):
    for i in range(1,21):
        for j in range(1,21):
            x,y=fn(F(i),F(j))
            u,v=fn(F(i),F(j),True)
            check((x==u)==(y==v)==(F(i,j)==t))
            if x==u:check(x/y==t)
            # M=1 and m=1/4 are valid for both synthetic contacts.
            check(y*abs(x/y-t)<=4*abs(x-u))
print('800 positive preparations. Null equivalences and tolerance bound verified.')
# A shift in the two deposits of (+1/2,-1/2) hides a transfer of 1/2.
check(rect(F(2),F(1),True)==rect(p,q)==(2,1))
print('Balanced drift control: false null at (2,1), zero total-power change.')
# Reuse the constructed trial in 18.13.26 as a switching test instead.
# In this analysis only the population, not the third contact, is reserved.
for scale in map(F,['1/10','1','5/2','100']):
    K,L,c,d=2/scale,3/scale,3/scale,2/scale
    for H in (F(0),1/scale,F(1,2)/scale,F(1,4)/scale):
        X,Y=link(F(2),F(3),K,L,H,c,d)
        check((X,Y)==(3,2))
        r0=X/Y
        C1,C2=F(1,3),F(1,4)
        check(r0==F(3,2) and C2/(C1*r0)==F(1,2))
        # Given radiation product u=6, v=2 and baseline population odds 8.
        factor=6/(6+r0*2)
        check(8**factor.numerator==4**factor.denominator and F(1,1+4)==F(1,5))
print('Earlier synthetic example. Null X/Y=3/2, g1/g2=1/2, reserved population=1/5.')
