# Periodic modes and the action count

## Inputs

Use the normalized preparation in FieldCalibration and one resolved homogeneous sector per run. Separate experiments may have different kinetic coefficients $I_i$. A coherent sum or an unresolved total energy requires its own field and source analysis. All physical scales below are positive. Denote the axial length by $L$, the shape by $\sigma=V/L^3$ and the matter half-gap frequency by $\mu$. Here $m$ denotes a spatial winding and $N$ counts constituents.

The boundary condition repeats the *entire* transverse frame. Then $kL=2\pi m$ for a unique positive integer $m$ (**winding**). This leaves the transverse area free. In $V=\nu/k^3$ the factor is $\nu=\sigma(2\pi m)^3$. The choice $\sigma=1$ specifies a cube. Given $K=c^2k^2$, $T=g/d$ and $Q\ne0$, the LocalScale ratios give $q=\sqrt{X(QT)^2}=ckT$ (**read_q**). A dimensionless measurement of $q$ leaves $k$ and $T$ individually undetermined.

The extra postulate from ActionDensity is $\varepsilon V=\hbar N$ for the extensive coefficient of the normalized state. It asserts neither path-action quantization nor a photon energy law. With $I=\varepsilon T$,

$$
I=\frac{\hbar N q k^2}{c\nu}
 =\frac{\hbar N q}{2\pi c\sigma m L^2}.
$$

## Predictions across preparations

Impose the particular NewtonBridge identification $c^2\chi=8\pi G I$. The two factors of $\pi$ cancel (**identified**). At common $L,\sigma$,

$$
Y_i=\frac{\sigma\chi_i m_i}{4q_i}=\alpha_L N_i,\qquad
\alpha_L=\frac{G\hbar}{c^3L^2}.
$$

A common positive slope exists uniquely precisely when $Y_i N_o=Y_o N_i$ for all $i$ and a positive reference pair $Y_o,N_o$ (**family**). An independently certified increment $N_2-N_1=1$ gives $\delta=Y_2-Y_1=\alpha_L$, even across different windings (**step**). With the readouts of any matched run this gives a dimensionless coupling at the half-gap (**gap_strength**),

$$
\frac{G(\hbar\mu/c^2)^2}{\hbar c}=(2\pi m)^2\delta\,\frac{U^2}{X}.
$$

Identifying that gap with a specific particle requires additional physics. The data must include an independent gravitational response $\chi$. Assigning $\chi$ from a known $G$ or inferring the unit step from the spacing being tested would be circular.

## Absolute scales and failure tests

A measured $L$ fixes $G=c^3L^2\alpha_L/\hbar$. Alternatively the per-sector magnetic calibration $u_B=Ic^2k^2/2$ implies

$$
u_B L^4=\frac{\pi\hbar c m N q}{\sigma},\qquad
4 G L^2 u_B=\pi c^4\chi m^2.
$$

The first equation determines the positive length with known $N$. The second is independent of the action postulate. Across matched runs it requires $u_{B,i}\chi_j m_j^2=u_{B,j}\chi_i m_i^2$ (**same_length_test**). With an independent unit step one absolute field reading determines the positive $G$ even without an initial count or a measured length (**squared**),

$$
G^2=\frac{\pi c^7\delta\chi m^2}{4\hbar u_B}.
$$

Three exact checks limit the interpretation of these equations.

* **dilation** preserves both reduced equations under $(L,\sigma,G,u_B)\mapsto(bL,s\sigma,sb^2 G,u_B/(sb^4))$. Setting $s=1$ leaves relative data fixed. Setting $s=b^{-4}$ holds the absolute field density fixed when shape is unknown.
* **recount** preserves those equations at fixed shape and field under $(L,G,N)\mapsto(dL,G/d^2,d^4N)$ for positive integer $d$. An unverified count leaves a discrete ambiguity.
* **supercell** repeats the same physical configuration. Then $(L,m,N)\mapsto(dL,dm,d^3N)$ at fixed $G,k$. The quantity $(2\pi m)^2\alpha_L=G\hbar k^2/c^3$ survives this convention change (**wave_strength**). A claimed single increment must specify the physical volume.

ModeCell.lean contains 20 Lean theorems. The physical reductions and scale arguments were proved separately in Lean. No measured data or construction of an experimental count intervention enter these results.
