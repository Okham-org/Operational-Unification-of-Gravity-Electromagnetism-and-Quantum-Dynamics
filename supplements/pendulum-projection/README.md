# What one pendulum arm can predict

[Two-page appendix](Pendulum_Projection.pdf) · [Guía en español](README.es.md) · [Manuscript, draft 0.29](https://github.com/Okham-org/Operational-Unification-of-Gravity-Electromagnetism-and-Quantum-Dynamics/blob/4ef0b076122f4b62fe7a76b759d8e8e49186c843/On_the_Relational_Foundations_of_Physical_Reality_v0.29_Draft.pdf) · [TeX source](Pendulum_Projection.tex)

What information is lost when a rotating arm is seen through a single projection? This supplement connects Sections 6.2, 9, 11, 17.5 and A.1 of the manuscript. It uses the original [arm definition](base/Eta.lean#L14) from the [pendulum paper](https://doi.org/10.5281/zenodo.25757383). The parameter in the complex exponent carries no assumed unit of physical time.

## From the arm to the detector

1. **State.** [Projection.lean](Projection.lean) proves when two records yield the same result after every sequence of holds and quarter turns. The record consists of readings one actual quarter turn apart. A repeated observation while holding the phase does not replace the second coordinate.
2. **Geometry.** [Sampling.lean](Sampling.lean) classifies the homogeneous quadratic forms invariant on the whole plane under a fixed step. A positive definite form exists precisely when the sine of the step is nonzero. Its overall scale remains free.
3. **Prediction.** [Fringe.lean](Fringe.lean) assumes the balanced analyzer law. Four equally spaced exact probabilities determine the fifth for nonzero stable amplitude and a nondegenerate increment. A physical probability at every phase requires visibility at most one. For the synthetic sequence 0.9, 0.58, 0.196, 0.0552, the predicted result is 1689/6250. Near degeneracy a small measurement error may be amplified.
4. **Logic.** A threshold reads NAND from two controlled pulses. [Circuits.lean](Circuits.lean) and [Projection.lean](Projection.lean) establish finite Boolean expressiveness with reset, a true constant, reusable inputs and wiring. These statements give neither a physical implementation of cascading nor a bound on efficiency.

The sinusoidal recurrence is familiar in [signal processing, Section 2.2](https://web.eecs.umich.edu/~aey/eng100/e100.pdf#page=9). Related work includes [four-step phase estimation](https://arxiv.org/abs/1203.1947) and [cascaded mechanical gates](https://doi.org/10.1088/1361-6439/aaf0e6). The present test uses the known offset of a balanced port. It makes no priority claim. All numerical observations here are synthetic.

## Reproduce the checks

Run these commands from this directory after extracting the archive. The first two need only GNU coreutils and Python 3 with the standard library.

```sh
sha256sum -c SHA256SUMS
python3 -B controls.py
```

[controls.py](controls.py) checks 125 synthetic sequences, an exact complex example, a three-sample ambiguity and 2,048 input evaluations across all 256 three-input Boolean functions. The last digits of floating-point residuals can vary.

For the full check put Lean 4.38.0-rc2 on PATH. Set LEAN_PATH to absolute build directories for [Mathlib at the tested revision](https://github.com/leanprover-community/mathlib4/tree/3b556f815b813d7d43e156c4ffc2c07abb413ce0) and its dependencies. From a matching, already built Mathlib checkout, one option is to run `lake env printenv LEAN_PATH` and resolve any relative paths against that checkout before exporting them. The archive includes the original mathematical dependency and its [license](base/LICENSE). No private service is required.

```sh
bash verify.sh
```

[verify.sh](verify.sh) checks the source hash, builds Eta and the four local modules in a temporary directory, checks the axiom reports for 35 declarations and runs the Python controls. Compare with [verification.txt](verification.txt). Lean checks the mathematical implications under their hypotheses. The physical analyzer law and the laboratory performance of gates remain separate questions.

To typeset the note, use Tectonic with Liberation Serif, Liberation Sans and DejaVu Sans Mono installed. The command is `tectonic Pendulum_Projection.tex`.
