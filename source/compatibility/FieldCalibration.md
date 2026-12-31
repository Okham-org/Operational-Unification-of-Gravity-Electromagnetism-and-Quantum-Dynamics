# Calibrating the field coefficient through a spatial mode

[Lean declarations](FieldCalibration.lean) · [Electromagnetic energy balance in SI, Fitzpatrick, Eqs. 107–109](https://farside.ph.utexas.edu/teaching/jk1/Electromagnetism/node10.html)

## A measurement that does not use a reference frequency

Take the flat conformal model at the common preparation $r=x=v=1$, $p=y=u=z=0$, $q=Q\ne0$. At this event a comoving orthonormal frame agrees with the coordinate frame. Write the transverse potential of one resolved sector in temporal gauge as $\mathbf A=A_* R(-ks-\theta)(x,y)$, where $s$ is longitudinal distance, $k\ne0$ is an angular wavenumber in inverse metres and $A_*$ is a constant amplitude in tesla metres. The two transverse components of $-\partial_t\mathbf A$ and of $\nabla\times\mathbf A$ give

$$
E^2=Q^2 A_*^2,\qquad B^2=k^2 A_*^2 .
$$

**electric_square** and **magnetic_square** differentiate these components for arbitrary phase. Identify the bare spatial term as $K=c^2k^2$ and use the vacuum Maxwell energy density. The coupled mode need not obey $E=cB$. With $\epsilon_0\mu_0c^2=1$ the per-sector magnetic and electric energies determine the same coefficient

$$
u_B=\frac{B^2}{2\mu_0}=\frac{IK}{2},\qquad
u_E=\frac{\epsilon_0 E^2}{2}=\frac{IQ^2}{2},\qquad
I=\epsilon_0 A_*^2=\frac{2u_B}{c^2k^2}.
$$

**maxwell**, **magnetic** and **electric_test** verify the normalization and the independent consistency condition $u_B=Xu_E$, with $X=K/Q^2$. Both energy densities are in joules per cubic metre. The result $I$ has units kg/m. The spin and interaction energies vanish at this event. For twelve independent equal sectors the initial total is $12(u_B+u_E)$ by **sectors**. A coherent sum of fields generally gives extra interference terms. Measured totals over the twelve independent sectors must first be divided by twelve.

Under the additional flat Friedmann identification, **recover** and **from_readings** give

$$
G=\frac{c^4 k^2\chi}{16\pi u_B}.
$$

A magnetic energy calibration and a spatial phase measurement replace an external frequency standard. They still require physical units. Inferring either input from gravitational dynamics using a tabulated $G$ would defeat this test.

## A separate work measurement

Include the interaction once in the scaled matter energy density of one sector, $\sigma=\varepsilon[mrz+g(xu+yv)]$. The flow gives $\dot\sigma(0)=\varepsilon gQ$, with $\sigma(0)=0$. Thus the derivative of the physical density $\sigma/r^4$ agrees at this event. For a common differentiable clock with nonzero speed, the work per unit displacement in $y$ satisfies

$$
W_y=\frac{\sigma'}{y'}=\varepsilon g=I d,\qquad
W_y=2u_E D,\qquad X W_y=2u_B D,\qquad D=d/Q^2 .
$$

**spin_work**, **displacement** and **work_test** verify these identities with $T=g/d$ and $I=\varepsilon T$. The bare spin energy alone has a different slope. If work transfer is measured independently of the magnetic channel, then **work_inverse** supplies the alternative reconstruction

$$
I=\frac{W_y X}{c^2k^2D},\qquad
G=\frac{c^4 k^2\chi D}{8\pi W_y X}.
$$

The energy and work comparisons can fail before any gravitational fit. To count as independent, the work must come from a separately calibrated channel for net exchange including interaction energy. Computing it from the very field coefficient under test is circular. Physical realization of the sectors, isolation of background gravitating sources, and the proposed measurements remain open. No numerical value of $G$ is inferred here.
