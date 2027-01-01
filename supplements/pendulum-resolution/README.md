# Can the pendulum choose its own resolution?

[Guía completa en español](README.es.md) · [Lean verification and numerical checks](verification.txt)

This supplement extends the arm calculation in Sections 20.6–20.20 of draft 0.30. An instrument can spend its measurement budget on **more terms** or on **finer readings**. Can it choose between them before it knows the answer?

For the alternating Dirichlet series, we give a stopping rule that uses rounded measurements, including a measurement of the divisor. With a target absolute error of $1/200$ for $\zeta(2)$, the selector uses 32 terms at 15 fractional bits when limited to 15 bits. When allowed 24 bits, it chooses **16 terms at 17 bits**. The chosen cost $M(b+1)$ falls from 512 to 288. This measures the final plan. It excludes the cost of searching, storing winding numbers, generating the signals and performing arithmetic.

## What the instrument reads

Write $s=\sigma+it$, $\sigma>0$. Arm $n$ has height $h_n=n^{-\sigma}$ and direction given by $\phi_n=-t\log n$. The direction is projected onto the boundary of a square. Decoding the direction and multiplying by height gives $z_n=n^{-s}$. The controller can request a fresh measurement of the first $M=2^{k+1}$ terms at grid spacing $q=2^{-b}$. It also needs the **unwrapped** phase of arm 2, including completed turns.

$$
\eta(s)=\sum_{n\ge1}(-1)^{n-1}z_n,\qquad
d=1-2z_2=1-2^{1-s},\qquad \zeta(s)=\eta(s)/d\quad(d\ne0).
$$

The [earlier calculation](../../source/arm/Nested.lean) required a bound for the measurement error. [Grid](Grid.lean) proves that rounding each coordinate to the nearest grid point changes a decoded term by at most $q$. Hence the first $M$ readings contribute at most $Mq$ in the worst case. Doubling the term count and adding one bit leaves this part of the bound unchanged.

## How a reading becomes a decision

A hat denotes a measured quantity. Let $Y$ be the alternating sum of the $M$ decoded readings. Form

$$
H=\widehat h_2+q/2,\quad P=|\widehat\phi_2|+q/2,\quad
L=\widehat h_{M-1}+q/2,\quad v=1-2\widehat z_2,\quad\delta=2q.
$$

Reject a plan if $H\ge1$ or $|v|\le\delta$. Otherwise, with $\widehat Z=Y/v$,

$$
T_M=\frac{|s|}{2\sigma}h_{M-1}\le
T^+=\frac{L}{2}\left(1+\frac{P}{1-H}\right),\qquad
\boxed{|\zeta(s)-\widehat Z|\le
\frac{T^++Mq+\delta|\widehat Z|}{|v|-\delta}}.
$$

Here $T_M$ bounds the omitted tail of $\eta$. The first inequality follows from $-\log h_2\ge 1-h_2$ and $|s|\le \sigma+|t|$. The second follows from $d(\zeta-\widehat Z)=(\eta-Y)-(d-v)\widehat Z$. This accounts for uncertainty in the divisor even when it shares errors with the numerator. The controller accepts a plan if the displayed upper bound is at most the requested tolerance. A failed test only means the bound is insufficient.

For $\zeta(2)$ at $10^{-4}$ the pilot eliminates all six rows from 2 through 64 terms before summation. With 128 terms, the bound is about $1.24712\cdot10^{-4}$ at 22 bits and $9.33504\cdot10^{-5}$ at 23. The independent integral test bounds the actual error for the accepted plan by $6.07\cdot10^{-5}$.

## Proof map and scope

| Question | Where to check |
|---|---|
| Can exact pilot readings determine the tail factor and the divisor? | [Sensor](Sensor.lean), [Plan](Plan.lean) and [ClosedLoop](ClosedLoop.lean) |
| What if even the pilot is rounded? | [Probe](Probe.lean), [Ratio](Ratio.lean) and [FinitePilot](FinitePilot.lean) prove the acceptance guarantee. |
| Will a sufficient scale ever be reached? | [Scale](Scale.lean), [Limits](Limits.lean) and [Termination](Termination.lean) show that $b=2k+1$ eventually works for every positive tolerance if $\sigma>0$ and $d\ne0$. |
| Can the controller skip plans and select the cheapest passing one? | [Screen](Screen.lean) proves a necessary condition. [Selector](Selector.lean) proves optimality within a finite grid when the acceptance bit faithfully implements the test. [Demo](Demo.lean) runs eight rational examples. |
| Can several bit requests be combined? | [ResolutionJoin](ResolutionJoin.lean) restates eight integer identities checked with OKHAM and proves the common depth test. The analytic proofs are separate. |
| Can positions alone suffice? | [Alias](Alias.lean) proves that $t\mapsto t+2\pi j/\log 2$ for integer $j$ preserves all dyadic positions while the tail prefactor can grow without bound. [Blind](Blind.lean) shows why convergence alone cannot certify stopping from a finite prefix. |

The model assumes a stable signal, repeatable measurements at finer resolution, bounded rounding, and exact decoding, summation, division and comparisons. The winding count is an input. A zero divisor prevents this conversion to $\zeta$, while the bound for $\eta$ still applies. These are mathematical statements. No physical apparatus or claim about the zeros of $\zeta$ is being tested.

## Reproduction

Run these commands from this directory. The numerical control needs only the Python 3 standard library.

```bash
sha256sum --quiet -c SHA256SUMS
python3 -I -S -B controller.py
```

The [controller](controller.py) receives the sensor and resource limits. The nine real examples have rational readings and independent integral-test enclosures computed after selection. The two complex examples use binary64 and an Euler–Maclaurin estimate as diagnostics. Exhaustive comparisons test the Python priority queue separately. The formal guarantee for the selector assumes an accurate acceptance bit. The simulator and Python implementation have not been formally verified end to end.

For the full check, use Lean 4.38.0-rc2 and prebuilt [Mathlib](https://github.com/leanprover-community/mathlib4/tree/3b556f815b813d7d43e156c4ffc2c07abb413ce0) with its dependencies on `LEAN_PATH`. Run `bash verify.sh` from this directory. The script checks the manifests, rebuilds 15 public dependencies in `../../source/arm`, checks 94 declarations including supporting lemmas, runs eight Lean examples and repeats the Python checks. You can set `ARM_BASE` to the absolute path of a separate copy of the same arm sources. No OKHAM service is required.
