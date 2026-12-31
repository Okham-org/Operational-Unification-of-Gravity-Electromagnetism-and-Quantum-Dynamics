# Gamma-ray energy balances

Run `python3 -B quanta.py` with the Python standard library. The output is archived in `results.txt`. Every residual is **observed minus predicted**. These are retrospective reconstructions from published summaries. No free parameter is fitted here.

## A line inferred from a neutron-capture cascade

Data are from M. S. Dewey et al., [arXiv:nucl-ex/0507011v1](https://arxiv.org/pdf/nucl-ex/0507011) (2005), [Eqs. 9–10](https://arxiv.org/pdf/nucl-ex/0507011#page=9), [Tables VII–VIII](https://arxiv.org/pdf/nucl-ex/0507011#page=10) and [Table IX](https://arxiv.org/pdf/nucl-ex/0507011#page=12). The corresponding journal paper is [Phys. Rev. C 73, 044303 (2006)](https://doi.org/10.1103/PhysRevC.73.044303). Use the preprint tables for exact replication.

For neutron capture on X = ²⁸Si or ³²S yielding Y = ²⁹Si or ³³S, respectively, use the mass difference Δ = [m(X) − m(Y) + m(D) − m(H)] / mᵤ from Table IX, column 2 (`trap_u` in `mass.csv`). This uses Penning-trap ion ratios and hydrogen isotope masses. Subtracting deuterium binding in Eq. 10 eliminates reliance on a neutron mass that itself incorporates gamma data. In `capture.csv` use the GAMS4 transition wavelengths from Table VII, including its deuterium uncertainty. Reserve the nominal 4934 and 5421 keV lines for comparison.

Write y = 1/λ_trans in pm⁻¹. In units of mᵤc², available energy is Δ + K y_D, the debit is K times the sum of all other transition wavenumbers in the chosen cascade and the readout coefficient is K. The traditional calculation is

    y_pred = Δ / K + y_D − sum(y_other)
    K = h / (mᵤ c) = 0.0013310250506(89) pm.

The historical scale is from Sec. VI (CODATA 2002). Energy displays multiply wavenumbers by the central hc = 1239841.91 eV pm. The paper quotes 0.11 eV pm uncertainty on hc. The display is a change of scale only. Use wavenumber space for uncertainty calculations.

The transition includes nuclear recoil, approximately E_trans = E_γ + E_γ²/(2Mc²), where M is the decaying nucleus mass. The authors discuss incident neutron energy near 0.057 eV and isotropic Doppler averaging. Use their corrected wavelengths directly without extra adjustments. The reserved transition includes its own experimental recoil correction, used only for evaluation. Each reconstruction assumes the indicated cascade exhausts the binding energy.

| Y | Predicted pm⁻¹ | Observed pm⁻¹ | Residual eV | Upper bound on linearized u, eV | Residual neglecting all recoil, eV |
|---|---:|---:|---:|---:|---:|
| ²⁹Si | 3.979864929961 | 3.979860156470 | −5.918 | 6.318 | +628.646 |
| ³³S | 4.372334032139 | 4.372334772289 | +0.918 | 4.520 | +736.435 |

For fixed marginal standard uncertainties, a first-order upper bound on the standard uncertainty of the residual is the sum of u(Δ)/K, |Δ|u(K)/K² and u(λ)/λ² for every line, including D and the reserved line. This follows from the triangle inequality for standard deviations. It is not a confidence interval. Quadrature in the output is a diagonal-covariance illustration. Shared crystal calibration, D and K preclude treating the two comparisons as independent. The uncorrected calculation replaces all transition wavelengths by their measured photon wavelengths, including D.

Table IX columns 3–4 incorporate the reserved line and serve exclusively as a separate arithmetic check. Using their published aggregate values and quadrature for this check gives (gamma − trap)/gamma in units of 10⁻⁷ of −9.54 ± 8.02 and +2.22 ± 5.15. The displayed sulfur energies in Table VII sum to 8,641,639.30 eV while Table VIII reports 8,641,639.8 eV. This difference exceeds the displayed rounding allowance. We keep the printed rows unadjusted. This line reconstruction re-expresses the underlying consistency test and adds no independent experiment.

## Compton coincidence peaks as an instrumental control

[Edwin Ng, MIT laboratory report (7 December 2011)](https://web.stanford.edu/~edwin98/compton-scattering-paper.pdf#page=3), §§II–IV and Table I, supplies `compton.csv`. This is a student report. Both NaI channels use external calibration lines and fitted offsets. The reported recoil and scattered-photon peaks come from shared coincidences and separate Gaussian fits with background. Keep all seven angles, including a suspect overnight 30° acquisition and the repeated 60° measurement with its reported disagreement.

With incident ¹³⁷Cs energy fixed at the nominal 661.6 keV, subtract the measured recoil electron kinetic energy to predict the photon peak. The readout coefficient is 1. The published photon peak and sum errors are used only for evaluation. No extra incident-energy uncertainty or covariance is inferred. A separate free, stationary electron benchmark uses Eq. 1 with mₑc² ≈ 511 keV,

    E_angle = 661.6 / [1 + (661.6 / 511)(1 − cos θ)] keV.

The interval in the output varies θ by ±4° to reflect the detector-width bound in §IV.1. At 90° the energy balance predicts 308.8 keV against 295.5 keV observed, a residual of −13.3 keV with reported sum error 3.7 keV. The angle benchmark gives 288.3 keV. All seven balance residuals are negative, ranging from −65.9 to −13.3 keV. Calibration, acceptance and peak extraction can bias these summaries. A sum of fitted peak locations need not reproduce the eventwise total energy. Treat this as a failed peak-level reconstruction and keep the discrepancy visible.
