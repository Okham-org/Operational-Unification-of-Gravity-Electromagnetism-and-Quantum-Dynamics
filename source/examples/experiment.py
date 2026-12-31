"""Sensitivity of two 87Rb hyperfine comparisons. Python 3 standard library.

Run python3 -B experiment.py. Inputs are published summaries. No raw-data fit.

G. Rosi et al., Nature Communications 8, 15529 (2017), second experiment,
the state-resolved 1-2 Eotvos ratio, after the detection-channel correction.
https://doi.org/10.1038/ncomms15529
https://arxiv.org/pdf/1704.02296#page=8

J. Guena et al., Phys. Rev. Lett. 109, 080801 (2012), Eq. (4) and preceding
discussion. Use the fixed-phase annual amplitude and positive U = GM_sun/r.
https://doi.org/10.1103/PhysRevLett.109.080801
https://arxiv.org/pdf/1205.4235#page=3

Scale inputs, independent of the two test statistics
BIPM, 87Rb recommended frequency (2021), unperturbed ground-state splitting.
https://www.bipm.org/documents/20126/69375083/87Rb_6.835GHz_2021.pdf/70065a76-1e50-254e-09b6-c29187263da0
R. Bouchendira et al., Phys. Rev. Lett. 106, 080801 (2011), 87Rb recoil h/m.
https://doi.org/10.1103/PhysRevLett.106.080801
https://arxiv.org/pdf/1012.3627#page=3
For a related model-dependent energy weighting, see P. Wolf et al.,
Class. Quantum Grav. 28, 145017 (2011), Eqs. (3.19) and (3.20).
https://arxiv.org/pdf/1012.1194#page=19
"""

from decimal import Decimal as D, localcontext


def main():
    with localcontext() as ctx:
        # Keep small differences of mass ratios well below binary64 precision.
        ctx.prec = 55
        c = D('299792458')               # m/s
        frequency = D('6834682610.9043126')  # Hz
        h_over_m = D('4.5913592729e-9')  # m^2/s, atomic recoil scale
        eps = frequency * h_over_m / c**2
        eta, eta_unc = D('1.0e-9'), D('1.4e-9')
        sensitivity = eta_unc / eps
        print(f'Hyperfine energy fraction = {eps:.8E}')
        print(f'Published Eotvos ratio = ({eta:.1E} +/- {eta_unc:.1E})')
        print(f'Differential coefficient sensitivity, linearized = {sensitivity:.5E}')

        # For each type of mass j, m_j(2)/m_j(1) = 1 + b_j * eps.
        # Use magnitudes, since a signed coupling is not inferred.
        for bp, bi in [(0, 0), (1, 1), (2, 2), (1, 0), (0, 1)]:
            ratio = (1 + bp * eps) / (1 + bi * eps)
            via_accel = 2 * abs(ratio - 1) / (ratio + 1)
            exact = 2 * abs(bp - bi) * eps / (2 + (bp + bi) * eps)
            assert abs(via_accel - exact) < D('1e-50')
            if bp == bi:
                assert exact == 0
            else:
                assert abs(exact - eps) < eps**2
        print('Common coefficients 0, 1 and 2 all give zero differential acceleration.')

        # Same isotope and transition, but a different experiment and observable.
        modulation, modulation_unc = D('0.18e-16'), D('1.71e-16')
        solar_potential_amplitude = D('1.65e-10')  # Delta U / c^2
        differential = modulation / solar_potential_amplitude
        unc = modulation_unc / solar_potential_amplitude
        print(f'Rb/Cs logarithmic response per U/c^2 = ({differential:.5E} +/- {unc:.5E})')
        assert round(eps * D('1e16'), 2) == D('3.49')
        assert round(sensitivity / D('1e6'), 2) == D('4.01')
        assert round(differential * D('1e6'), 2) == D('0.11')
        assert round(unc * D('1e6'), 2) == D('1.04')
        print('Published differential clock result reproduced at quoted precision.')
        print('The sensitivity conversion is conditional and is not a confidence limit.')


if __name__ == '__main__':
    main()
