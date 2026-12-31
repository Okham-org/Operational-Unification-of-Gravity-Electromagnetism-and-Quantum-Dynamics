"""Static outward profiles; all numbers are simulated. Python 3, stdlib only."""
import math

def step(f, t, y, h):
    def inc(d, u):
        return tuple(v + d*w for v, w in zip(y, u))
    k1 = f(t, y)
    k2 = f(t + h/2, inc(h/2, k1))
    k3 = f(t + h/2, inc(h/2, k2))
    k4 = f(t + h, inc(h, k3))
    return inc(h/6, (a + 2*b + 2*c + d for a, b, c, d in zip(k1,k2,k3,k4)))

def annulus(w,x0,y0,steps):
    A, B = (1+5*w)/(2*w), (1+w)/2
    c = 4*w/(1+6*w+w*w)
    alpha = 2*w/(1+w)
    def f(t, v):
        x, y, _ = v
        assert 0 < x < 1 and y > 0
        z = (x+w*y)/(2*(1-x))
        return y-x, y*(2-(1+w)*z/w), z
    def L(v):
        x,y,_ = v
        return A*((c-x)-(1-c)*math.log((1-x)/(1-c)))+(y-c)-c*math.log(y/c)
    d = math.log(4)/steps
    v = (x0,y0,0.)
    ratios = []
    for j in range(10):
        y, logN = v[1:]
        for i in range(steps):
            z = step(f, (j*steps+i)*d, v, d)
            assert L(z) <= L(v) + 1e-14
            v = z
        ratio = math.exp(v[2]-logN)
        ref = 4**alpha*(y/v[1])**(w/(1+w))
        assert abs(ratio/ref-1) < 1e-8
        ratios.append(ratio)
    assert abs(ratios[-1]/(4**alpha)-1)<1e-3
    return ratios[0], ratios[-1], v[0], v[1]

def star(q,ds):
    # q=rho_center/rho_surface, s=sqrt(8*pi*rho_surface)*r
    # h=log(N_surface/N), v=(mu=sqrt(8*pi*rho_surface)*m, h).
    def f(s, v):
        mu, h = v
        assert 0 < 2*mu < s
        return s*s*math.exp(4*h)/2, -(mu+s**3*(math.exp(4*h)-math.exp(h))/6)/(s*(s-2*mu))
    # Taylor initial data near the regular center.
    s = ds
    v = q*s**3/6, math.log(q)/4-(2*q-q**0.25)*s*s/12
    while s < 2:
        vn = step(f, s, v, ds)
        assert v[1] > vn[1]
        if vn[1] <= 0:
            lo,hi = 0.,ds
            for _ in range(42):
                mid = (lo+hi)/2
                if step(f, s, v, mid)[1] > 0: lo = mid
                else: hi = mid
            mu, h = step(f, s, v, mid)
            S = s + mid
            compactness = 2*mu/S
            assert abs(h) < 1e-12
            assert S*S/3 < compactness < 1-1/q
            return S, mu, compactness
        s, v = s+ds, vn
    raise AssertionError('No surface found')

def check():
    print('Annulus: w, x0, y0, N(4a)/N(a), N(4^10 a)/N(4^9 a), x_final, y_final')
    for w in [1/3,1/2,1.]:
        for x,y in [(0.2,0.2),(0.5,0.2),(0.2,0.6)]:
            p = annulus(w,x,y,512)
            z = annulus(w,x,y,1024)
            assert max(abs(u-v) for u,v in zip(p,z)) < 1e-8
            print(' '.join(f'{u:.9f}' for u in (w,x,y,*z)))
    print('Finite surface: q, s_surface, mu_surface, 2M/R, max difference after halving step')
    for q in [1.01,2.,4.,16.,64.]:
        p = star(q,1/1024)
        z = star(q,1/2048)
        error = max(abs(u-v) for u,v in zip(p,z))
        assert error < 1e-7
        print(' '.join(f'{u:.9f}' for u in (q,*z)),f'{error:.3g}')
    print('PASS: consistency and step-size checks only; these are not observational data.')

if __name__ == '__main__':
    check()
