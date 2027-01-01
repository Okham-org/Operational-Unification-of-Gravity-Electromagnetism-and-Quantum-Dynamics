"""Ideal models in SI units. No measured propulsion or shielding result."""
from math import sqrt, isclose
from decimal import Decimal as D, getcontext

getcontext().prec = 50
G = D("6.67430e-11")
r = D("6.371e6")
g = D("9.81")
gamma = g/r
radius = D("0.10")
mass = 2*gamma*radius**3/G
assert abs(G*mass/radius**3 - 2*gamma) < D('1e-49')
print("Four horizontal sources. Newtonian point masses or exterior spheres.")
print(f"gamma {gamma:.8e} s^-2, total mass {mass:.8f} kg, each {mass/4:.8f} kg")

def earth(z):
    return -g*(r/(r+z))**2

def compensation(z, a=radius):
    d2 = a*a+z*z
    return -G*mass*z/(d2*d2.sqrt())

assert compensation(D(0)) == 0
for L in map(D, ("0.0001","0.001","0.01","0.05")):
    # Differential acceleration over the full baseline 2L.
    bare = earth(L)-earth(-L)
    adjusted = bare+compensation(L)-compensation(-L)
    frac = adjusted/bare
    exact = 1-(1-(L/r)**2)**2/(1+(L/radius)**2)**D("1.5")
    assert abs(frac-exact)<D("1e-35")
    far = (bare+2*compensation(L,2*radius))/bare
    assert 0 < frac < far < 1
    print(f"L {L} m, bare {bare:.8e}, compensated {adjusted:.8e} m/s^2, residual {frac:.8e}, twice radius {far:.8e}")
# If all positive masses are at least radius from the centre, |a| <= G M / radius^2.
print(f"Mass lower bound to counter g at this distance {g*radius**2/G:.8e} kg")
print("A bound on acceleration at a point does not imply a stable or self-propelled vehicle.")

c = 299792458
weight = 9.80665
power = weight*c
print(f"Support per kg in W, photon emission {power:.9e}, reflection {power/2:.9e}")
beta = 0.1
doppler = sqrt((1+beta)/(1-beta))
ratio = doppler**2
acc = c**2*(doppler-1)/2
brake = c**2*(1-1/doppler)/2
assert isclose(ratio,11/9) and isclose(acc+brake,c**2*beta/sqrt(1-beta**2))
print(f"Onboard lower bound per final kg: {ratio:.9f} initial kg, {(ratio-1)*c**2:.9e} J")
print(f"External sail incident J/kg: {acc:.9e} + {brake:.9e} = {acc+brake:.9e}")
mu = 3.986e14
rp, ra = 7000000, 8000000
def cycle(L, l, p, a):
    return mu*(L*L-l*l)*(p**-3-a**-3)/4

gain = cycle(20,10,rp,ra)
assert gain == -cycle(10,20,rp,ra) and cycle(20,10,rp,rp) == 0
print(f"Leading tidal orbital energy change {gain:.9e} J/kg")
print("PASS finite-baseline, control, energy and momentum calculations")
