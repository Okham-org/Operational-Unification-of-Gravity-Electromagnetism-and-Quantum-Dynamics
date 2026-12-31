"""Compare opposite radial field velocities on the same FLRW branch.

Uses the coupled RK4 implementation in geometry/check.py. The independent
channels share simulated initial data and equations. No experimental data.
"""
import contextlib
import io
from math import sqrt
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
with contextlib.redirect_stdout(io.StringIO()):
    lib = runpy.run_path(str(Path(__file__).resolve().parent.parent/'geometry'/'check.py'))
advance, run = lib['advance'], lib['run']
m, g, kappa = 2., 7., 2/11
h = 1.0
# The supplied field evolution fixes k^2=9. Time and beta have equal
# derivatives at zero, even when the initial radial velocity is nonzero.
def start(p, branch):
    ell = branch*sqrt(2*kappa*(10+p*p))
    return (1., 0., p, 1., 1., ell, 0., 1., 0., 1., 0., 0., 0.)

def sample(step, p, branch):
    init = start(p, branch)
    s = advance(init, step, m, g, kappa, 'beta', 32)
    assert abs(s[1]/s[0]-step)<1e-12
    proj = p*s[2]+s[3]
    assert proj>0
    electric = (p*s[3]-s[2])/proj
    _, ricci, joint, _, area, U, Z, _ = run(step, m, g, kappa, branch, 'beta', p0=p)
    return (electric/step, (s[4]-1)/step, U, Z, joint, area, ricci)

# A second numerical route estimates the Ricci slope from the scale velocity
# alone. Since r(0)=1 and r''(0)=0, dR/dbeta(0)=6 r'''(0) in conformal time.
def scale_curvature(step, p, branch):
    init = start(p, branch)
    s = advance(init, step, m, g, kappa, 'conformal', 64)
    t = advance(s, step, m, g, kappa, 'conformal', 64)
    return 6*(t[5]-2*s[5]+init[5])/step**2

def extrapolate(a,b,c):
    return (64*a-20*b+c)/45

def estimate(p,branch):
    values = [sample(2.**-n,p,branch) for n in (18,16,14)]
    E,L,U,Z,J,M,R = [extrapolate(*column) for column in zip(*values)]
    Rs = extrapolate(*(scale_curvature(2.**-n,p,branch) for n in (13,11,9)))
    P = U*Z
    print(f'{branch:+d} {p:+.0f}   {E:11.7f} {L:11.7f} {P:12.7f} {J:14.7f} '
          f'{M:13.7f} {R:12.7f} {Rs:12.7f}')
    assert abs(E-(9-p*g)/(1+p*p)) < 1e-7
    assert abs(L-2*branch) < 1e-7
    assert abs(P+4*m*g) < 1e-6
    assert abs(J-P**2*(p-L)**2/16) < 2e-5
    assert abs(M-P*(p-L)) < 2e-5
    assert abs(R+6*kappa*P) < 1e-5
    assert abs(Rs-R) < 1e-4
    return E,L,U,Z,J,M,R

print('Branch p    E=dT_E/dbeta   L           P             J             M          R_trace      R_scale')
for sign in (1,-1):
    a,b = estimate(h,sign),estimate(-h,sign)
    wave_sq = (1+h*h)*(a[0]+b[0])/2
    electric_g = (1+h*h)*(b[0]-a[0])/(2*h)
    state_g = (a[3]+b[3])/4
    P = (a[2]*a[3]+b[2]*b[3])/2
    ell = 4*(b[4]-a[4])/(h*P*P)
    total = 1+wave_sq+h*h
    coupling = ell**2/(2*total)
    print(f'k^2={wave_sq:.7f} g_electric={electric_g:.7f} g_state={state_g:.7f} '
          f'ell_order={ell:.7f} kappa_order={coupling:.8f}')
    assert abs(wave_sq-9)<1e-7 and abs(electric_g-state_g)<1e-7
    assert abs(ell-a[1])<1e-6 and abs(ell-b[1])<1e-6
    assert abs(coupling-kappa)<1e-6
    assert abs(a[4]+b[4]-P**2*(h*h+ell**2)/8)<5e-5
    assert abs(a[5]-b[5]-2*h*P)<1e-5
    assert abs(a[5]+b[5]+2*ell*P)<1e-5
print('PASS: electric and state slopes, paired order recovery, scale and trace comparisons.')
