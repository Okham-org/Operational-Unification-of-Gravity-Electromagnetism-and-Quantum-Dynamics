# From pendulum readings to adaptive control

[Six-page appendix](Pendulum_Projection.pdf) · [Guía en español](README.es.md) · [Manuscript, draft 0.29](https://github.com/Okham-org/Operational-Unification-of-Gravity-Electromagnetism-and-Quantum-Dynamics/blob/4ef0b076122f4b62fe7a76b759d8e8e49186c843/On_the_Relational_Foundations_of_Physical_Reality_v0.29_Draft.pdf) · [TeX source](Pendulum_Projection.tex)

What information is lost when a rotating arm is seen through a single projection? This supplement connects Sections 6.2, 9, 11, 17.5 and A.1 of the manuscript. It uses the original [arm definition](base/Eta.lean#L14) from the [pendulum paper](https://doi.org/10.5281/zenodo.25757383). The parameter in the complex exponent carries no assumed unit of physical time.

## From the arm to the detector

1. **State.** [Projection.lean](Projection.lean) proves when two records yield the same result after every sequence of holds and quarter turns. The record consists of readings one actual quarter turn apart. A repeated observation while holding the phase does not replace the second coordinate.
2. **Geometry.** [Sampling.lean](Sampling.lean) classifies the homogeneous quadratic forms invariant on the whole plane under a fixed step. A positive definite form exists precisely when the sine of the step is nonzero. Its overall scale remains free.
3. **Prediction.** [Fringe.lean](Fringe.lean) assumes the balanced analyzer law. Four equally spaced exact probabilities determine the fifth for nonzero stable amplitude and a nondegenerate increment. A physical probability at every phase requires visibility at most one. For the synthetic sequence 0.9, 0.58, 0.196, 0.0552, the predicted result is 1689/6250. Near degeneracy a small measurement error may be amplified.
4. **Logic.** A threshold reads NAND from two controlled pulses. [Circuits.lean](Circuits.lean) and [Projection.lean](Projection.lean) establish finite Boolean expressiveness with reset, a true constant, reusable inputs and wiring. These statements give neither a physical implementation of cascading nor a bound on efficiency.

The sinusoidal recurrence is familiar in [signal processing, Section 2.2](https://web.eecs.umich.edu/~aey/eng100/e100.pdf#page=9). Related work includes [four-step phase estimation](https://arxiv.org/abs/1203.1947) and [cascaded mechanical gates](https://doi.org/10.1088/1361-6439/aaf0e6). The present test uses the known offset of a balanced port. It makes no priority claim. All numerical observations here are synthetic.

## Feedback, correction and limits

The controller is given the goal and a rule for responding to observations. It can select a successful command without identifying every hidden property of the actuator.

| Question | Result and assumptions | Files |
|---|---|---|
| Can a forecast act on the state? | With reusable unit rotations, the predicted quarter turn can itself be the command. From two initial readings the loop computes $z^+=iz^2$. The full class under finite composition alone is $e^{i\alpha}z^m$ for nonnegative integers $m$. | [Composition](Composition.lean), [classification](Word.lean), [controls](feedback.py) |
| Can it stabilize without an orientation label? | A single horizontal sensor cannot distinguish a reflected history. With zero offset, fixed unknown sign and two angular commands per update, the phase converges to zero from every interior phase exactly when $0<\kappa r\le2$ for positive gain. Delay changes the dynamics. | [Symmetry](Identifiability.lean), [feedback](Analog.lean), [threshold](AnalogWide.lean), [delay](Delay.lean), [tests](analog.py) |
| Can it learn which command to use? | With oriented sensor readings and an unknown fixed offset and sign, two probe commands identify the response. One probe cannot guarantee transfer to all new targets. With exact observations, an old command either succeeds or can be corrected in three additional commands. | [Calibration](Calibration.lean), [transfer tests](calibration.py) |
| How accurate must the sensor be? | The two-probe test distinguishes both signs for every admissible angular error exactly below $\pi/8$ per observation. The final angular discrepancy is bounded by $3\varepsilon$ for a known target. | [Angular errors](Noise.lean), [separate scalar tests](blind.py) |
| Can a finite set of candidate policies improve through interaction? | If one candidate always predicts the observed transition exactly and each candidate meets the one-step goal under its own model from any state, eliminating wrong predictions permits at most $m-1$ missed goals from $m$ candidates. | [Selection](Selection.lean) |
| What needs memory or comparison? | A fixed continuous network cannot directly output a nonconstant bit over the full circle. Adding a threshold, reusable gate outputs and a synchronous register gives a representation of any deterministic finite-bit transition. | [Affine limit](AffineLimit.lean), [controller](Controller.lean), [circuits with memory](FeedbackCircuit.lean) |

Pages 4 and 5 use different measurement interfaces. The quarter turn used to define an oriented sensor must be calibrated independently of the actuator being identified. Otherwise a simultaneous reflection can be invisible forever. A fixed target may be another arm's orientation, provided that it is measured in the same frame and held during correction.

The calibration class includes a continuum of offsets. The finite mistake bound is a separate theorem. It does not cover drift or arbitrary noise. The exact retry rule is distinct from the bounded-error command estimate. Neither result establishes the spontaneous emergence of goals or a physical device.

The [orientation note in Spanish](limits.md) and [rational controls](limits.py) explore when an identical fringe history calls for opposite calibrated commands. The note distinguishes analytic extensions from the statements checked by Lean.

## Reproduce the checks

Run these commands from this directory after extracting the archive. The first two need only GNU coreutils and Python 3 with the standard library.

```sh
sha256sum -c SHA256SUMS
python3 -B controls.py
```

[controls.py](controls.py) checks 125 synthetic sequences, an exact complex example, a three-sample ambiguity and 2,048 input evaluations across all 256 three-input Boolean functions. For the other checks run the same Python command with feedback.py, limits.py, analog.py, calibration.py and blind.py. The last digits of floating-point residuals can vary.

For the full check put Lean 4.38.0-rc2 on PATH. Set LEAN_PATH to absolute build directories for [Mathlib at the tested revision](https://github.com/leanprover-community/mathlib4/tree/3b556f815b813d7d43e156c4ffc2c07abb413ce0) and its dependencies. From a matching, already built Mathlib checkout, one option is to run `lake env printenv LEAN_PATH` and resolve any relative paths against that checkout before exporting them. The archive includes the original mathematical dependency and its [license](base/LICENSE). No private service is required.

```sh
bash verify.sh
```

[verify.sh](verify.sh) checks the source hash, builds Eta and the sixteen local modules in a temporary directory, checks the axiom reports for 115 declarations and runs the Python controls. Compare with [verification.txt](verification.txt). Lean checks the mathematical implications under their hypotheses. The physical analyzer law and the laboratory performance of gates remain separate questions.

To typeset the note, use Tectonic with Liberation Serif, Liberation Sans and DejaVu Sans Mono installed. The command is `tectonic Pendulum_Projection.tex`.
