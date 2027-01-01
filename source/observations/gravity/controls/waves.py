"""Finite-difference Rosen R_uu check; standard library only."""
import math

def h(u,a,p,w):
 f=math.cos(a*u)**2; q=math.sqrt(1+p*p)
 return f*(q+p*math.cos(w*u)),f*p*math.sin(w*u),f*(q-p*math.cos(w*u))

def check(a,u,p,w,step=1e-4):
 H,P,M=h(u,a,p,w),h(u+step,a,p,w),h(u-step,a,p,w)
 det=H[0]*H[2]-H[1]**2; inv=(H[2]/det,-H[1]/det,H[0]/det)
 d=tuple((x-y)/(2*step) for x,y in zip(P,M))
 dd=tuple((x-2*z+y)/step**2 for x,z,y in zip(P,H,M))
 def product(x):
  return (inv[0]*x[0]+inv[1]*x[1],inv[0]*x[1]+inv[1]*x[2],inv[1]*x[0]+inv[2]*x[1],inv[1]*x[1]+inv[2]*x[2])
 B,C=product(d),product(dd)
 actual=-(C[0]+C[3])/2+(B[0]**2+2*B[1]*B[2]+B[3]**2)/4
 expected=2*a*a-p*p*w*w/2
 error=abs(actual-expected)
 print(f'a={a} u={u} p={p} w={w}: actual={actual:.9f} expected={expected:.9f} error={error:.2g}')
 assert error<2e-6

for case in [(0.7,0,0.4,2),(0.7,0.2,0.4,2),(-0.3,0.3,-0.8,3),(0.5,-0.15,0,4),(0.7,0.2,2*0.7/3,3)]:
 check(*case)
