"""Clock gradients and radial distances. Python 3 standard library only.

Run python3 -B examples/clocks.py in the extracted supplement.
All models use rate of the upper clock / rate of the lower clock.
The example sphere is a controlled comparison, not a terrestrial gravity fit.
Independent observed values and units are documented at each comparison.
"""
from decimal import Decimal as D, localcontext


def sphere(places):
    with localcontext() as ctx:
        ctx.prec = places
        r0, g, c = D("6371000"), D("9.80"), D("299792458")
        k = g / c**2
        a = k*r0
        # Select m=GM/c² so that m/(r0² sqrt(1-2m/r0))=k exactly.
        m = r0*a/((1+a*a).sqrt()+a)

        def lapse(r):
            return (1-2*m/r).sqrt()

        n0 = lapse(r0)
        tol = D(10)**(12-places)
        assert abs(k-m/(r0*r0*n0)) < tol

        def proper(r):
            n = lapse(r)
            return (r*n-r0*n0 +
                    2*m*((r/r0).sqrt()*(1+n)/(1+n0)).ln())

        def radar(r):
            # Base proper time times c/2 for outgoing and returning radial light.
            return n0*(r-r0+2*m*((r-2*m)/(r0-2*m)).ln())

        def ratio(h, system):
            r = r0+h
            for _ in range(10):
                delta = system(r)-h
                if abs(delta) < tol:
                    break
                dr = lapse(r) if system is proper else lapse(r)**2/n0
                r -= delta*dr
            assert r > 2*m and abs(system(r)-h) < tol
            # Verify a rationalized subtraction independently.
            out = lapse(r)/n0
            shift = 2*m*(r-r0)/(r*r0*n0*(lapse(r)+n0))
            assert abs(out-1-shift) < tol
            return out

        ans = {"k": k, "m": m}
        for height in ("0.001", "0.33", "452.596", "1000", "10000000", "20200000"):
            h = D(height)
            exp = (k*h).exp()
            linear = 1+k*h
            schw = ratio(h, proper)
            schw_radar = ratio(h, radar)
            assert 1 < schw < linear < exp
            assert schw < schw_radar < exp
            assert abs((k*(linear.ln()/k)).exp()-linear) < tol
            # For a different comparison set the BASE radar distance D = h numerically.
            # Rindler reads exp(kD). The proper-height exponential model reads
            # 1/(1-kD), because D = integral(exp(-kz) dz, 0..z).
            assert k*h < 1
            proper_exp_at_radar = 1/(1-k*h)
            assert proper_exp_at_radar > exp
            ans[height] = (exp-1, schw-1, exp-linear, exp-schw,
                           exp-schw_radar, proper_exp_at_radar-schw_radar)

        # Three stationary clocks at 0, d, 2d. Clock rates normalized to the first.
        d = D(1000)
        low, high = ratio(d, proper), ratio(2*d, proper)
        exp1, exp2 = (k*d).exp(), (2*k*d).exp()
        ans["three"] = (high-2*low+1, exp2-2*exp1+1, high-low**2)
        assert ans["three"][0] < 0 < ans["three"][1]
        assert abs(exp2-exp1**2) < tol

        # Chou et al., Science 329 (2010), Fig. 3. Position with respect to the
        # stationary reference changed from -17 cm to +16 cm. This is a difference
        # of two rates relative to that reference, NOT a new origin 33 cm lower.
        # https://tsapps.nist.gov/publication/get_pdf.cfm?lang=en&pub_id=905055#page=3
        # Extending the idealized exterior 17 cm below r0 assumes a vacuum patch.
        h0,h1 = D("-0.17"), D("0.16")
        x = (k*h1).exp()-(k*h0).exp()
        y = ratio(h1,proper)-ratio(h0,proper)
        ans["chou"] = (x-k*(h1-h0), x-y, abs(x-y)/D("1.6e-17"))

        # Bothwell et al., Nature 602 (2022), Fig. 3. A reported fitted
        # gradient per mm in a downward coordinate, not a pair 1 mm apart.
        # https://arxiv.org/pdf/2109.12238#page=6
        ans["bothwell"] = (-k/1000,(D("-9.8e-20")+k/1000)/D("2.3e-20"))

        # Takamoto et al., Nature Photonics 14 (2020), pp. 3, 4 and 7 of the paper.
        # https://doi.org/10.1038/s41566-020-0619-8
        # https://materias.df.uba.ar/l5a2022v/files/2022/02/TEP-Grupo-8-Relojes-opticos-transportables.pdf
        # Independent gravimeters at both levels, laser survey. The quoted height
        # approximates proper height here. Use the same height for both models.
        # The second prediction is a trapezoidal estimate, not the exact field.
        g0,g1,H = D("9.7979441"),D("9.7965514"),D("452.596")
        measured, sigma = D("49337.8"), D("4.3")
        def shift_units(g_local):
            return ((g_local*H/c**2).exp()-1)*D("1e18")
        uniform = shift_units(g0)
        sampled = shift_units((g0+g1)/2)
        ans["tower"] = (uniform,sampled,uniform-sampled,
                        (measured-uniform)/sigma,(measured-sampled)/sigma)
        assert abs(sampled-D("49337.1")) < D("0.05")
        # No propagation of height, g or model uncertainty into these residuals.
        return ans


def main():
    a,b = sphere(70),sphere(100)
    for key in b:
        def values(v):
            return v if isinstance(v,tuple) else (v,)
        for x,y in zip(values(a[key]),values(b[key])):
            assert abs(x-y) < abs(y)*D("1e-22")
    print("Stationary spherical model with equal basal g and upward proper height")
    print("k per m",f"{b['k']:.12E}", "m=GM/c^2 in metres",f"{b['m']:.12E}")
    print("height(m)  exp-1   Schwarzschild-1   exp-Rindler   exp-Schwarzschild   Rindler-Schwarzschild(radar)   proper_exp-Schwarzschild(radar)")
    for h,v in b.items():
        if h[0].isdigit():
            print(h,*(f"{x:+.9E}" for x in v))
    print("The last two columns use a common base radar distance numerically equal to the first column.")
    print("Three clocks, d=1 km. Schwarzschild and exponential second differences, Schwarzschild multiplicative defect")
    print(*(f"{v:+.9E}" for v in b["three"]))
    print("Chou. exp-linear, exp-Schwarzschild, absolute model gap / quoted uncertainty")
    print(*(f"{v:+.9E}" for v in b["chou"]))
    print("Bothwell. Common local slope per downward mm and (observation-model)/quoted uncertainty")
    print(*(f"{v:+.9E}" for v in b["bothwell"]))
    print("Tokyo Skytree. Uniform, trapezoid, gap in 1e-18. Then (observation-model)/clock uncertainty only")
    print(*(f"{v:+.6f}" for v in b["tower"]))
    print("PASS. Cross-checked at 70 and 100 decimal places.")


if __name__ == "__main__":
    main()
