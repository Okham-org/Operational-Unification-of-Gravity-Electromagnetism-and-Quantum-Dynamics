# A reflected Mellin check of the conductor-389 example in the strong Birch and Swinnerton-Dyer conjecture

Alejandro Teixeira Muñoz · Independent Researcher · OKHAM · v0.3 · 28 December 2026  
ORCID 0009-0004-0151-035X

We study the conductor-389 example in OpenAI’s preprint on the strong Birch and Swinnerton-Dyer conjecture. Reflected Mellin integrals enclose the relative leading coefficient between 0.074325392 and 0.074325420. A common two-descent determines the ranks of 389a1 and its twists by −2 and −1. For the twists, Gross–Zagier and a finite height test give Heegner indices 1 and 2 over the quadratic field of discriminant −7. Combining the descent with the theorem of Matar and Nekovář at odd primes gives trivial Tate–Shafarevich groups over the rationals for both twists and establishes their full leading-coefficient formulas.

For the remaining rank-two curve we express the analytic coefficient as a reflected area and the regulator as a determinant of elliptic Green values. The parametrized arc can be recovered from differences of translated Green values. The finite moment test explains the role of modular time. The refined calculation gives |D − 1| < 4 × 10⁻⁷². Any rational D different from one would have denominator greater than 2.5 × 10⁷¹.

## New in version 0.3

Sections 11–15 give the arc reconstruction, refined enclosure, quadratic comparisons, degree-97 multiplier and exact trace lattices. Over the cyclic field F of degree 97 the normalized coefficient omitting the Tate–Shafarevich term is M²D for M = 187022866628199982766488387. If this coefficient is rational with denominator at most 10¹⁸, then D = 1. Neither the denominator condition nor the finiteness of the Tate–Shafarevich group of 389a1 is proved.

## Reproduction

Unpack the complete archive. Run the following in the directory containing main.tex using CPython 3.14.4 (tested on Linux). The scripts use only Python's standard library. The -E option ignores Python environment variables and -B avoids writing bytecode. Keep assertions enabled. Do not pass -O or -OO.

~~~
sha256sum -c SHA256SUMS
python3 -E -B certificates/certificate.py
python3 -E -B certificates/gaussian_box_certificate.py
python3 -E -B certificates/paper_v_certificate.py
python3 -E -B certificates/paper_v_descent_certificate.py
python3 -E -B certificates/paper_v_denominator_certificate.py
python3 -E -B certificates/secant_rank_certificate.py
python3 -E -B certificates/quadratic_certificate.py
python3 -E -B certificates/paper_v_base_change_certificate.py
python3 -E -B certificates/real_norm_certificate.py
python3 -E -B certificates/comparison_389_integrality.py
~~~

Each command must exit with status zero. Compare its standard output with the matching text file under results/. The scripts share utilities, so keep them together. Some shared scripts also print additional control cases. Printed approximations marked “rounded” are for display. The decisive comparisons use integer or rational arithmetic.

The interval calculation uses the minimal real periods of both components. The finite computations support the proofs in the paper. In particular, a two-descent alone cannot exclude odd-order Tate–Shafarevich elements.

The unrounded interval calculation for the relative ratio in paper_v_certificate.txt precedes the two exact identities. Once both auxiliary factors are one, the row labelled “389a1 normalized without Sha” gives the first improvement. The intermediate bound in Proposition 10.1 comes from paper_v_denominator_certificate.py. It uses a separate quadrature, the arithmetic–geometric mean and 30 doublings. The endpoints have 30 decimal places to show the outward rounding. The proved error is less than 6 × 10⁻¹⁷. The label “Paper V” refers to the work by OpenAI cited in the paper.

The table results/index-sieve.csv gives a, b, W and the residues of W modulo 3, 8 and 13 for all 23 coprime pairs in the proof. To check a row, evaluate W = a³ + 14a²b² − 392ab⁴ + 686b⁶ and compare its residues with the squares modulo each modulus. Every row fails at least one test. The additional coordinates (−1391/64, 38151/512) can be checked directly on the model C. The Heegner point arguments and the rank-two identities are mathematical arguments in the manuscript.

The four added scripts check the twist by −14 and split reductions, compute the degree-97 winding norm, recompute it via a dimension-48 real resultant, and carry out the higher-precision separation test. The two determinants share their winding input. The first output row of the winding calculation gives the first five coefficients after substituting 1 + T. The real resultant script prints M. In comparison_389_integrality.py, the working unit is 10⁻²⁴⁰ and the display unit is 10⁻⁷². Two meshes use the same algorithm. The strict bound in Proposition 12.1 uses unrounded endpoints on the second mesh.

## Typesetting

Run the following command at the same location with Tectonic 0.17.0, Liberation Serif, Liberation Sans, DejaVu Sans and DejaVu Sans Mono. A first run may need to populate Tectonic's TeX package cache. The source does not require network access once those resources and fonts are present.

~~~
tectonic --untrusted main.tex
~~~

The output is main.pdf. Its binary checksum may depend on font, TeX resource and timestamp settings. The manuscript includes its bibliography and the figure is drawn from source.

## Background and terms

The geometric framework and the earlier reflected-pendulum construction are cited for context. Reproduction requires neither of those archives.

- [Previous version 0.2](https://doi.org/10.5281/zenodo.25726519)
- [Companion preprint on Gaussian reconstruction](https://doi.org/10.5281/zenodo.25726753)
- [Geometric framework, v0.6](https://doi.org/10.5281/zenodo.25695067)
- [Variable-geometry pendulums, v0.2](https://doi.org/10.5281/zenodo.25701847)

## Use of generative AI

OpenAI’s ChatGPT and Codex assisted with mathematical exploration, proposing and drafting arguments, preparing the manuscript, writing and running verification code, checking references and internal review. AI agents contributed to the Green function, trace and degree-97 arguments. The author is responsible for the claims, citations, code and final text. The computations are reproducible checks and do not constitute external peer review or formal proof verification. See LICENSE.txt for the CC BY 4.0 manuscript and MIT code terms.
