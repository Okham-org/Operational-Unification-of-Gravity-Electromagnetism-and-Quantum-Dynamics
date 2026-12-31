import EchoForm
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! Local two-channel clock response. Generalizes the argument of §16.5
to infinitesimal controls in an arbitrary vector space. Half-round-trip
times do not themselves select a one-way synchronization convention. -/
noncomputable section
namespace Kinematics
open EchoForm

/-- Only composition with the exchanged pair is needed. This is an
independent clock law, not a property of all detection protocols. -/
structure Rule (C : ℝ → ℝ → ℝ) : Prop where
  positive : ∀ a b, 0 < a → 0 < b → 0 < C a b
  calibration : ∀ a, 0 < a → C a a = a
  swap : ∀ a b, 0 < a → 0 < b → C a b = C b a
  compose : ∀ a b, 0 < a → 0 < b → C (a*b) (b*a) = C a b * C b a

variable {C : ℝ → ℝ → ℝ}

theorem square (h : Rule C) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    C a b ^ 2 = a*b := by
  have p := h.compose a b ha hb
  rw [mul_comm b a, h.calibration _ (mul_pos ha hb), ← h.swap _ _ ha hb, ← sq] at p
  exact p.symm

theorem example_rule : Rule (fun a b => Real.sqrt (a*b)) := by
  constructor
  · intro a b ha hb
    exact Real.sqrt_pos.mpr (mul_pos ha hb)
  · intro a ha
    rw [← sq, Real.sqrt_sq ha.le]
  · intro a b _ _
    rw [mul_comm]
  · intro a b ha hb
    rw [mul_comm b a, ← sq, Real.sqrt_sq (mul_pos ha hb).le,
        ← sq, Real.sq_sqrt (mul_pos ha hb).le]

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {Q : V → ℝ}

/-- n is a resting rate in base units. The two input channels below are
measured or postulated, not consequences of the round-trip observable. -/
def tick (C : ℝ → ℝ → ℝ) (n t : ℝ) (Q : V → ℝ) (v : V) :=
  C (n*(t - Real.sqrt (Q v))) (n*(t + Real.sqrt (Q v)))

theorem interval (s : Survey Q) (h : Rule C) {n t : ℝ} {v : V}
    (hn : 0 < n) (inside : Real.sqrt (Q v) < t) :
    0 < tick C n t Q v ∧ (tick C n t Q v)^2 =
        n^2 * (t^2 - optical s v v) := by
  have a := mul_pos hn (sub_pos.mpr inside)
  have b := mul_pos hn (show 0 < t + Real.sqrt (Q v) by
    linarith [Real.sqrt_nonneg (Q v)])
  refine ⟨h.positive _ _ a b, ?_⟩
  unfold tick
  rw [square h a b, represents]
  linear_combination -n^2 * Real.sq_sqrt (nonneg s v)

theorem resting (s : Survey Q) (h : Rule C) {n t : ℝ} (hn : 0 < n) (ht : 0 < t) :
    tick C n t Q 0 = n*t := by
  unfold tick
  rw [zero s, Real.sqrt_zero, sub_zero, add_zero, h.calibration _ (mul_pos hn ht)]

/-- Direct proper-time candidate in base seconds per unit parameter.
Interpretation for matter requires that its moving clocks realize the rule. -/
def rate (n : ℝ) (Q : V → ℝ) (v : V) := n * Real.sqrt (1-Q v)

theorem measured_rate (s : Survey Q) (h : Rule C) {n : ℝ} {v : V}
    (hn : 0 < n) (inside : Q v < 1) :
    tick C n 1 Q v = rate n Q v := by
  have p := interval s h hn (show Real.sqrt (Q v) < 1 by
    nlinarith [Real.sq_sqrt (nonneg s v)])
  have eq := congrArg Real.sqrt p.2
  rw [Real.sqrt_sq p.1.le, represents, one_pow, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hn.le] at eq
  exact eq

/-- Clock readings at rest and round trips cannot rule out a change of time
coordinate t ↦ t + L(v). Future one-way readings require |L(v)| < sqrt(Q v)
for nonzero v in the directions used. -/
def shifted (L : V →ₗ[ℝ] ℝ) (Q : V → ℝ) (t : ℝ) (v : V) := (t - L v)^2 - Q v

theorem synchronization (s : Survey Q) (L : V →ₗ[ℝ] ℝ) (v : V) (t : ℝ) :
    shifted L Q t 0 = t^2 ∧
    shifted L Q (Real.sqrt (Q v) + L v) v = 0 ∧
    shifted L Q (Real.sqrt (Q v) + L (-v)) (-v) = 0 ∧
    (Real.sqrt (Q v) + L v + (Real.sqrt (Q v) + L (-v)))/2 = Real.sqrt (Q v) := by
  simp only [shifted, map_zero, zero s, sub_zero, add_sub_cancel_right,
    Real.sq_sqrt (nonneg s v), flip s v, sub_self, map_neg]
  simp only [true_and]
  ring

theorem mixed (L : V →ₗ[ℝ] ℝ) (Q : V → ℝ) (t : ℝ) (v : V) :
    shifted L Q t v - shifted L Q (-t) v = -4 * t * L v := by
  unfold shifted
  ring

end Kinematics
