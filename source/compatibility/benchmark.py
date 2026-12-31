"""Reconstruct a low-precision Cavendish value from published Harvard measurements.
See Section 18.9 of the paper and references [72] and [73] for inputs and geometry.
The program never reads a reference value of Newton's constant."""
import math

def run():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    # Harvard Natural Sciences Lecture Demonstrations, Table 1, in SI.
    T, eT = 498.2, 6.0
    theta, eTheta = 5.40e-3, .15  # equilibrium twist, relative angular error
    source, arm, sep = 1.500, .050, .0465
    probe = .0383
    # Nominal sphere radius assumed per PASCO 012-06802B, printed p.10.
    radius=.00955
    beta=(sep/math.hypot(sep,2*arm))**3
    inertia=2*probe*(arm**2+2*radius**2/5)
    stiffness=(2*math.pi/T)**2*inertia
    def infer(angle,period):
        return 4*math.pi**2*angle*sep**2*(arm**2+2*radius**2/5)/(
            period**2*source*arm*(1-beta))
    value=infer(theta,T)
    lo=infer(theta*(1-eTheta),T+eT)
    hi=infer(theta*(1+eTheta),T-eT)
    assert 0<lo<value<hi
    # A separate check against the reported torsion stiffness; no second fit.
    assert abs(stiffness-3.10e-8)<=.10e-8
    torque=2*arm*value*source*probe*(1-beta)/sep**2
    assert math.isclose(stiffness*theta,torque,rel_tol=1e-14)
    # No assumed sphere radius needed if using Harvard's tabulated stiffness.
    kH,ekH=3.10e-8,.10e-8
    em=.0002
    def from_stiffness(k,angle,m):
        return k*angle*sep**2/(2*arm*source*m*(1-beta))
    direct=from_stiffness(kH,theta,probe)
    lower=from_stiffness(kH-ekH,theta*(1-eTheta),probe+em)
    upper=from_stiffness(kH+ekH,theta*(1+eTheta),probe-em)
    assert 0<lower<direct<upper
    assert math.isclose(direct/value,kH/stiffness,rel_tol=1e-14)
    print("Harvard educational torsion balance, SI inputs. No G reference.")
    print(f"Near/far correction beta={beta:.9f}, stiffness={stiffness:.9e} N m per radian")
    print(f"Near masses only: {value*(1-beta):.9e} m^3 kg^-1 s^-2")
    print(f"With far masses:  {value:.9e} m^3 kg^-1 s^-2")
    print(f"Varying only reported angle and period: [{lo:.9e}, {hi:.9e}]")
    print(f"Harvard stiffness without auxiliary radius: {direct:.9e} m^3 kg^-1 s^-2")
    print(f"Varying only reported stiffness, angle and probe mass: [{lower:.9e}, {upper:.9e}]")
    print("PASS. Internal arithmetic. Not a complete experimental uncertainty budget.")

if __name__=="__main__":
    run()
