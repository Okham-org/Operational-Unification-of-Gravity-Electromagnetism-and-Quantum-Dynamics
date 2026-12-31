"""Independent, noise-free finite windows for the StateShape relations.
Run with standard Python 3 and assertions enabled. No real data are used.
"""
from decimal import Decimal as D, localcontext
import json

def rhs(Y, par):
    m,g,k,K = par
    x,y,p,q,u,v,z,r,l = Y
    return (p,q,-k*k*x-g*u,-k*k*y-g*v,2*(g*y*z-m*r*v),
            2*(m*r*u-g*x*z),2*g*(x*v-y*u),l,2*K*m*z)

def sample(par,Y,t,n=24):
    h = t/n
    def add(d, factor):
        return tuple(v + factor*dv for v,dv in zip(Y,d))
    for _ in range(n):
        a = rhs(Y,par)
        b = rhs(add(a,h/2),par)
        c = rhs(add(b,h/2),par)
        d = rhs(add(c,h),par)
        Y = add((i+2*j+2*k+l for i,j,k,l in zip(a,b,c,d)),h/6)
    return Y

def angles(Y):
    x,y,p,q,u,v,z,r,l = Y
    return u,z,y/x,p/q

def jets(f1,f2,b1,b2):
    # Quadratic interpolation in the measured coordinate b, with f(0)=0.
    half=(f2/b2 - f1/b1)/(b2-b1)
    return f1/b1 - half*b1, 2*half

def fit(data):
    (u1,z1,b1,e1),(u2,z2,b2,e2) = data
    slope,second=jets(u1,u2,z1,z2)
    d=second/slope
    A=jets(u1,u2,b1,b2)[0]
    C=-jets(e1,e2,b1,b2)[0]
    return d,(A*d)**2/(2*(1+C))

def trial(values,branch,check_scale=False):
    m,g,k,K,a,omega,p=map(D,values)
    par=m,g,k,K
    q=a*omega
    ell=branch*(2*K*(p*p+q*q+k*k*a*a)).sqrt()
    Y0=tuple(map(D,(a,0,p,q,0,1,0,1,ell)))
    coupling=K*m*m/(g*g)
    scale_slope=ell/(2*g*a)
    expected=scale_slope-p/(2*g*a*a)
    rows=[]
    for n in (10,16,22,28,34):
        h=D(2)**(-n)/omega
        samples=[sample(par,Y0,t) for t in (h,2*h)]
        data=[angles(s) for s in samples]
        d, inferred=fit(data)
        z1,z2=[s[6] for s in samples]
        geometric=jets(samples[0][7]-1,samples[1][7]-1,z1,z2)[0]
        if check_scale:
            # Scale h0=4, including k. The clocked states agree after t -> t/4.
            m2,g2,k2,K2=4*m,8*g,4*k,4*K
            T=tuple(map(D,(a/2,0,2*p,2*q,0,1,0,1,4*ell)))
            for t,old in zip((h,2*h),samples):
                new=sample((m2,g2,k2,K2),T,t/4)
                assert max(abs(j-i) for j,i in zip(angles(old)+(old[7],),angles(new)+(new[7],)))<D("1e-48")
        rows.append(dict(log2_window=-n,D=d,shape_error=abs(d-expected),
                         slope_gap=d-geometric,coupling_relative_error=abs(inferred/coupling-1) if p==0 else None))
    assert rows[-1]["shape_error"] < D("1e-7")
    assert rows[-1]["shape_error"] < rows[0]["shape_error"]
    assert abs(rows[-1]["slope_gap"]+p/(2*g*a*a)) < D("1e-7")
    if p==0:
        assert rows[-1]["coupling_relative_error"] < D("1e-7")
        assert rows[-1]["coupling_relative_error"] < rows[0]["coupling_relative_error"]
    else:
        assert abs(rows[-1]["slope_gap"]) > D("0.01")
    return dict(inputs_m_g_k_kappa_a_omega_p=values,ell=ell,coupling=coupling,
                D_exact=expected,geometry_exact=scale_slope,rescale_test=check_scale,windows=rows)

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Run without -O")
    with localcontext() as ctx:
        ctx.prec=64
        base=("2","7","3","0.2","1","1","0")
        other=("1.25","-0.5","2","0.125","1.5","2.25","0")
        cases=[trial(base,1,True),trial(base,-1),trial(other,1),
               trial(base[:-1]+("0.7",),1)]
        print(json.dumps(cases,default=float,indent=2))

