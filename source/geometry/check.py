"""Reproduce the two-level tests, Python >=3.10, standard library only.
Use python3 -B check.py with assertions enabled.
Fixed physical preparation of Section 17.22 in the 0.12 preprint.
"""
import cmath
import math
if not __debug__:
    raise RuntimeError("Run without -O")

def character(j, pair):
    n, m = pair
    return cmath.exp(1j*(m*math.sqrt(2)-n*(math.log(3)+j*math.pi)))

def semi(pair):
    return (character(0,pair)+character(1,pair))/2

def sum_pair(a,b):
    return (a[0]+b[0], a[1]+b[1])

lattice = [(n,m) for n in range(-3,4) for m in range(-3,4)]
error = defect = 0.
for a in lattice:
    for b in lattice:
        c=sum_pair(a,b)
        for j in (0,1):
            error=max(error,abs(character(j,c)-character(j,a)*character(j,b)))
        d=(semi(c)-semi(a)*semi(b))**2
        e=(semi(sum_pair(a,a))-semi(a)**2)*(semi(sum_pair(b,b))-semi(b)**2)
        defect=max(defect,abs(d-e))
assert max(error,defect)<1e-12
assert abs(semi((1,1)))<1e-13 and abs(abs(semi((2,2)))-1)<1e-13
print("GL1 pairs",len(lattice)**2,"character error %.3e, trace error %.3e"%(error,defect))
print("one and two coherent traversals, visibility %.3e %.12f"%(abs(semi((1,1))),abs(semi((2,2)))))

# SU(2) is represented by (s, v) for s I - i v . sigma. Integrate the
# Bloch equations and the propagator side by side, without feeding one
# numerical solution to the other. The background depends on the state.
def mult(a,b):
    t,x,y,z=a
    s,u,v,w=b
    return (t*s-x*u-y*v-z*w,t*u+s*x+y*w-z*v,
            t*v+s*y+z*u-x*w,t*w+s*z+x*v-y*u)

def rhs(state,m,g,kappa,clock):
    x,y,p,q,r,ell,u,v,z=state[:9]
    hx,hy,hz=g*x,g*y,m*r
    dot=(p,q,-9*x-g*u,-9*y-g*v,ell,2*kappa*m*z,
         2*(hy*z-hz*v),2*(hz*u-hx*z),2*(hx*v-hy*u))
    # beta=y/x. No reinitialization of fields or Bloch state at the split.
    rate=(q*x-y*p)/(x*x) if clock=="beta" else 1.
    assert rate>0 and r>0
    return tuple(c/rate for c in dot+mult((0.,hx,hy,hz),state[9:]))

def advance(s,dt,m,g,kappa,clock,N):
    h=dt/N
    for _ in range(N):
        k=[]
        for mult_h in (0.,h/2,h/2,h):
            mid=tuple(c+mult_h*d for c,d in zip(s,k[-1])) if k else s
            k.append(rhs(mid,m,g,kappa,clock))
        s=tuple(t+h*(a+2*b+2*c+d)/6 for t,a,b,c,d in zip(s,*k))
    return s

def run(delta,m,g,kappa,sign,clock,N=32,p0=0.):
    initial=(1.,0.,p0,1.,1.,sign*math.sqrt(2*kappa*(10+p0*p0)),0.,1.,0.)
    ident=(1.,0.,0.,0.)
    s=advance(initial+ident,delta,m,g,kappa,clock,N)
    t=advance(s[:9]+ident,delta,m,g,kappa,clock,N)
    A,B=s[9:],t[9:]
    ab,ba=mult(A,B),mult(B,A)
    # Evaluate the vector cross product before summing the common terms.
    # Direct subtraction of whole amplitudes loses precision near the identity.
    _,i,j,k=A
    _,u,v,w=B
    D=(j*w-k*v)**2+(k*u-i*w)**2+(i*v-j*u)**2
    direct=sum((a-b)**2 for a,b in zip(ab,ba))/4
    assert abs(direct-D)<1e-8*D + 1e-28
    trace=(1-A[0]**2)*(1-B[0]**2)-(ab[0]-A[0]*B[0])**2
    assert abs(D-trace)<2e-14
    for state,ref in ((s,delta),(t,2*delta)):
        x,y,p,q,r,ell,u,v,z=state[:9]
        if clock=="beta":
            assert abs(y/x-ref)<1e-11
        assert abs(u*u+v*v+z*z-1)<1e-10
        assert abs(sum(c*c for c in state[9:])-1)<1e-10
        energy=(p*p+q*q+9*(x*x+y*y))/2+m*r*z+g*(x*u+y*v)
        assert abs(ell**2-4*kappa*energy)<1e-9
    # independently compare the net propagator acting on the initial Bloch vector
    rotated=mult(mult(ba,(0,0,1,0)),(ba[0],-ba[1],-ba[2],-ba[3]))
    assert max(abs(j-k) for j,k in zip(rotated[1:],t[6:9]))<2e-10
    # Projection measurement using the two assembled order amplitudes.
    # <+Y|U|+Y> = U[0] - i U[2] in this real parametrization.
    amp=complex(ab[0]-ba[0],ba[2]-ab[2])/2
    joint=abs(amp)**2
    assert abs(joint-(A[3]*B[1]-A[1]*B[3])**2)<1e-8*D + 1e-28
    # Second readout uses only the simulated state at 0, delta and 2*delta.
    area=s[6]*t[8]-s[8]*t[6]
    return (D/delta**6, 12*kappa*m*s[8]/s[4]**3/delta,
            joint/delta**6, (area/(4*delta**3))**2,
            area/delta**3, s[6]/delta, s[8]/delta, initial[2]/initial[3])

def extrapolate(series,index):
    # Quadratic interpolation at zero from delta, 4 delta and 16 delta.
    return (64*series[-1][index]-20*series[-2][index]+series[-3][index])/45

A,B=(0.,1.,0.,0.),(0.,0.,0.,1.)
assert sum((a-b)**2 for a,b in zip(mult(A,B),mult(B,A)))/4==1.
print("orthogonal half turns: D=1; each has the same half trace as its negative")
print("m g kappa sign clock     predicted       last ratio    extrapolated   Ricci slope (numeric)")
for m,g,kappa,sign in [(2,7,.2,1),(2,7,.2,-1),(2,7,0.,1),(0,7,.2,1),(2,0,.2,1),(-1.25,.8,.07,-1)]:
    for clock in ('beta','conformal'):
        pred=g**4+m*m*g*g*(1+20*kappa)
        points=[run(2.**(-j),m,g,kappa,sign,clock) for j in (10,12,14,16,18)]
        last=points[-1][0]
        extrap=extrapolate(points,0)
        slope=extrapolate(points,1)
        assert abs(extrap-pred)<1e-6*max(1,pred)
        assert abs(slope-24*kappa*m*g)<1e-6*max(1,abs(slope))
        assert abs(last-pred)<0.001*max(1,pred)
        selected=extrapolate(points,2)
        state_only=extrapolate(points,3)
        expected=20*kappa*m*m*g*g
        assert abs(selected-expected)<1e-6*max(1,expected), (selected,expected)
        assert abs(state_only-expected)<1e-6*max(1,expected), (state_only,expected)
        if g==0: assert all(x==0 for x,*_ in points)
        if m*g!=0:
            inferred=6*(extrap-g*g*(m*m+g*g))/(5*m*g)
            assert abs(inferred-slope)<2e-4
        if clock=='beta' and m==2 and g==7 and sign==1 and kappa==.2:
            print("beta steps 2^(-10,-12,-14,-16,-18):",*[round(x,6) for x,*_ in points])
        if clock=="beta": print("  selected, state-only, expected: %.9f %.9f %.9f"%(selected,state_only,expected))
        print(m,g,kappa,sign,clock,"%14.6f %15.6f %15.6f %15.6f"%(pred,last,extrap,slope))
print("PASS: 60 synthetic pairs of propagators. Quadratic extrapolation in the step size.")

# Perturb the field velocity. Keep the Einstein constraint, including p0^2.
# The same leading coefficient can be imitated or erased.
for kappa,p0,sgn in ((0.,2.,1),(1/7,2.,1),(1/22,1.,-1),(9/22,1.,1),(.2,0.,1),(.2,0.,-1),(.07,-.35,1),(.07,.35,-1)):
    ell=sgn*math.sqrt(2*kappa*(10+p0*p0))
    coeff=196*(p0-ell)**2
    seq=[run(2.**(-j),2,7,kappa,sgn,'beta',p0=p0) for j in (14,16,18)]
    measured,from_state=[extrapolate(seq,i) for i in (2,3)]
    print("control kappa=%g p0=%g ell=%g  predicted=%g  port=%.10g state=%.10g"%
          (kappa,p0,ell,coeff,measured,from_state))
    assert abs(measured-coeff)<1e-6*max(1,coeff)
    assert abs(from_state-coeff)<1e-6*max(1,coeff)
    M,U,Z=[extrapolate(seq,i) for i in (4,5,6)]
    E_ratio=seq[0][7]
    d_est=E_ratio-M/(U*Z)
    k_est=d_est*d_est/(2*(10+E_ratio*E_ratio))
    print("  signed state estimate with electric reference: ell=%.9g kappa=%.9g"%(d_est,k_est))
    assert abs(d_est-ell)<1.e-6 and abs(k_est-kappa)<1.e-6
print("PASS: 24 additional propagator pairs for field controls and signed recovery.")
