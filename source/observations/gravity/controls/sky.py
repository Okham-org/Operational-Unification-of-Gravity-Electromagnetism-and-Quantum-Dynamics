"""Exact angular checks for Sky.lean; run with python3 check.py."""
from fractions import Fraction as F

xp, xm = (F(1),F(0),F(0)), (F(-1),F(0),F(0))
yp, ym = (F(0),F(1),F(0)), (F(0),F(-1),F(0))
zp, zm = (F(0),F(0),F(1)), (F(0),F(0),F(-1))
xyp, xym = (F(3,5),F(4,5),F(0)), (F(-3,5),F(-4,5),F(0))
yxp, yxm = (F(-4,5),F(3,5),F(0)), (F(4,5),F(-3,5),F(0))
xzp, yzp = (F(3,5),F(0),F(4,5)), (F(0),F(3,5),F(4,5))
stencil = (xp,xm,yp,ym,zp,zm,xyp,xzp,yzp)

def observe(t,n):
    x,y,z = n
    tt,tx,ty,tz,xx,yy,zz,xy,xz,yz = t
    return tt+2*(tx*x+ty*y+tz*z)+xx*x*x+yy*y*y+zz*z*z+2*(xy*x*y+xz*x*z+yz*y*z)

def rebuild(f):
    a,b,c = ((f(p)-f(m))/4 for p,m in ((xp,xm),(yp,ym),(zp,zm)))
    x,y,z = ((f(p)+f(m))/2 for p,m in ((xp,xm),(yp,ym),(zp,zm)))
    def mixed(s,u,v,p,q): return (25*s-30*u-40*v-9*p-16*q)/24
    return (F(0),a,b,c,x,y,z,mixed(f(xyp),a,b,x,y),mixed(f(xzp),a,c,x,z),mixed(f(yzp),b,c,y,z))

def gap(f):
    return sum(map(f,(xp,xm,yp,ym))) - sum(map(f,(xyp,xym,yxp,yxm)))

source = tuple(map(F,(7,1,-2,3,4,5,6,2,-1,1)))
compatible = lambda n: observe(source,n)
representative = rebuild(compatible)
assert representative == tuple(map(F,(0,1,-2,3,11,12,13,2,-1,1)))
assert all(observe(representative,n)==compatible(n) for n in stencil+(xym,yxp,yxm))
assert gap(compatible)==0

quartic = lambda n: 2+2*n[0]**4
interpolant = rebuild(quartic)
assert all(observe(interpolant,n)==quartic(n) for n in stencil)
assert gap(quartic)==F(1152,625)
assert gap(lambda n: observe(interpolant,n))==0
assert abs(gap(quartic))/8==F(144,625)
print('compatible representative:', representative)
print('quartic angular gap:', gap(quartic))
print('uniform error lower bound:', abs(gap(quartic))/8)
