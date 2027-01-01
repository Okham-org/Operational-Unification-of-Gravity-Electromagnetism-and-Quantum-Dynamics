# Arm calculations and learning from exchange

This is the reproducible companion to Sections 20.6–20.20 and 21.3.13 of *On the Relational Foundations of Physical Reality*, draft 0.30. The construction begins with an observation and ends with a test on a new preparation. [Guía en español](README.es.md) · [Reading 10](https://github.com/Okham-org/Operational-Unification-of-Gravity-Electromagnetism-and-Quantum-Dynamics/blob/main/readings/v0.30/10-arm.pdf)

## A worked example

Three consecutive readings (4,0), (3,2) and (5/2,3) are sufficient to identify a fixed real linear map of the plane because the first two states span the plane. The inferred conserved reading is (2x+y)/8. Its weights come from the changes, and its normalisation sets the initial reading to one. Starting instead at (0,4), the inferred map gives (1/2,3). A nonlinear alternative agreeing on the whole initial trajectory gives (3/4,3). The withheld preparation tests the model class.

## Reading the proofs

| Question | Lean entry points | Independent numerical check |
| --- | --- | --- |
| What does the forecast preserve? | [ArmEcho](ArmEcho.lean), [Square](Square.lean) | [Two-step return](revision.py) |
| Can a direction represent an arbitrary integer harmonic? | [Multiples](Multiples.lean), [SquareMultiples](SquareMultiples.lean) | [Rational examples](square.py) |
| Can a finite expression feed another? | [Calculator](Calculator.lean), [Nested](Nested.lean) | [A 130-arm calculation](cube.py) |
| How accurate is the alternating sum? | [CubeScale](CubeScale.lean), [CubeProduct](CubeProduct.lean), [TailBound](TailBound.lean) | [Truncation and rounding](cube.py) |
| Which rules need revision? | [Revision](Revision.lean), [ArmRevision](ArmRevision.lean) | [4,608 edge updates](revision.py) |
| How much history can future tests distinguish? | [Continuations](Continuations.lean), [FiniteDiscovery](FiniteDiscovery.lean) | Sharp bound proved for all finite state counts |
| What transfers to a new preparation? | [Discovery](Discovery.lean), [Joint](Joint.lean), [Counterexample](Counterexample.lean) | [540 state comparisons](identify.py) |
| Can one change the next state? | [Intervention](Intervention.lean), [PairExchange](PairExchange.lean), [Symmetry](Symmetry.lean) | See the analytical example above |

[KernelChecks](KernelChecks.lean) restates thirteen elementary integer identities originally checked with OKHAM and three additional deductions in Lean. All new files can be checked without private software. The term “kernel” in this filename refers to the provenance of these elementary identities. The classification and control theorems were developed in Lean.

## Reproduce the results

From this directory use Python 3.10 or later. These four commands use only the standard library. The printed error bounds in the program are rounded to the nearest displayed digits. Section 20.12 rounds its bounds upwards.

```sh
sha256sum --quiet -c SHA256SUMS
python3 -B identify.py
python3 -B revision.py
python3 -B square.py
python3 -I -S -B cube.py
```

For a fresh build, put Lean 4.38.0-rc2 on PATH. Set LEAN_PATH to the absolute build directories of [Mathlib at this revision](https://github.com/leanprover-community/mathlib4/tree/3b556f815b813d7d43e156c4ffc2c07abb413ce0) and its dependencies. Use the same toolchain for both. Then run `bash verify.sh`. A temporary directory receives the compiled objects. The script first checks and builds the seven public prerequisites from [the earlier arm study](https://github.com/Okham-org/Operational-Unification-of-Gravity-Electromagnetism-and-Quantum-Dynamics/tree/a3f70b14e8b319b7012460fb1ec754f8162f6d48/supplements/pendulum-projection), bundled in [projection](projection/). It then compiles twenty modules, checks the axiom reports and runs the four Python controls. See the [build transcript](verification.txt).

The 158 declarations include auxiliary lemmas and an equivalence of boundaries. The verification concerns the stated mathematical models. An actuator, the choice of observations and a precision budget require separate justification in a physical experiment. The integer harmonics and finite arithmetic constructions do not establish universal computation or an efficiency advantage.
