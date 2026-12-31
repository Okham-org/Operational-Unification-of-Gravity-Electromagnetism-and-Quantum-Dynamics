import PacketResponse
import PolarizationTest
import ClockSelection

/-!
# Grouping tests for interaction costs on a single loading window

A fixed total H is shared by a probe b and either two or three blocks.
For each block X the additional work J(X,b) is evaluated in a separate
preparation against the same zero background. Comparing their sum with
one joint preparation is an extra experiment beyond associativity.
-/

noncomputable section
namespace GroupingInteraction
open PacketResponse

def J (U : ℝ → ℝ) (x b : ℝ) := pair U 0 x b

/-- Bookkeeping coherence holds for any state function U. -/
theorem regroup (U : ℝ → ℝ) (x y z : ℝ) :
    J U x y + J U (x+y) z = J U y z + J U x (y+z) := by
  unfold J pair
  simp only [zero_add, add_assoc]
  ring

theorem defect (U : ℝ → ℝ) (q a b : ℝ) :
    pair U q a b - pair U 0 a b = J U (q+a) b - (J U q b + J U a b) := by
  unfold J pair
  simp only [zero_add]
  ring

variable {U N : ℝ → ℝ} {H q a b δ ε : ℝ}

theorem grouping_iff : PacketResponse.Pairwise U H ↔
    ∀ q a b, 0 ≤ q → 0 ≤ a → 0 ≤ b → q+a+b ≤ H →
      J U (q+a) b = J U q b + J U a b := by
  constructor
  · intro p q a b hq ha hb hi
    rw [← sub_eq_zero, ← defect, p q a b hq ha hb hi, sub_self]
  · intro g q a b hq ha hb hi
    rw [← sub_eq_zero, defect, g q a b hq ha hb hi, sub_self]

def Two (U : ℝ → ℝ) (H δ : ℝ) : Prop :=
  ∀ b x y, 0 ≤ b → 0 ≤ x → 0 ≤ y → x+y+b = H →
    |J U x b + J U y b - J U (H-b) b| ≤ δ

def Three (U : ℝ → ℝ) (H ε : ℝ) : Prop :=
  ∀ b x y z, 0 ≤ b → 0 ≤ x → 0 ≤ y → 0 ≤ z → x+y+z+b = H →
    |J U x b + J U y b + J U z b - J U (H-b) b| ≤ ε

/-- Cancellation of the spare block and common reference. -/
theorem cancel {T : Type*} [AddCommGroup T] (x z r y w : T) :
    (x+z-r) - (y+w+z-r) = x-(y+w) := by abel

theorem stability (two : Two U H δ) (three : Three U H ε)
    (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) (hi : q+a+b ≤ H) :
    |pair U q a b - pair U 0 a b| ≤ δ + ε := by
  let z := H - (q+a+b)
  have hz : 0 ≤ z := sub_nonneg.mpr hi
  have t := two b (q+a) z hb (add_nonneg hq ha) hz (by unfold z; ring)
  have u := three b q a z hb hq ha hz (by unfold z; ring)
  rw [defect, ← cancel _ (J U z b) (J U (H-b) b)]
  exact (abs_sub _ _).trans (add_le_add t u)

theorem padding (three : Three U H ε) : Two U H ε := by
  intro b x y hb hx hy ht
  have t := three b x y 0 hb hx hy le_rfl (by simpa using ht)
  have zero : J U 0 b = 0 := by simp [J, pair]
  simpa only [zero, add_zero] using t

/-- Three blocks suffice when an empty block is allowed. -/
theorem three_iff : Three U H 0 ↔ PacketResponse.Pairwise U H := by
  constructor
  · intro three q a b hq ha hb hi
    have d := stability (padding three) three hq ha hb hi
    simpa only [add_zero, abs_nonpos_iff, sub_eq_zero] using d
  · intro p b x y z hb hx hy hz ht
    have g := grouping_iff.mp p
    rw [show H-b = x+y+z by linarith,
      g (x+y) z b (add_nonneg hx hy) hz hb ht.le, g x y b hx hy hb (by linarith)]
    simp

theorem equal_steps : Three U H 0 ↔ PolarizationTest.Diagonal U H 0 :=
  three_iff.trans PolarizationTest.equal_steps_iff.symm

theorem clock_iff (cal : Calibration U N H) :
    Three U H 0 ↔ ∃! k : ℝ, Square U N H k :=
  three_iff.trans (characterization cal)

/-- A finite estimate of how systematic background dependence in the
energy comparisons can affect the inferred length per energy. -/
theorem shift (two : Two U H δ) (three : Three U H ε) {R : ℝ}
    (hr : 0 < R) (hq : 0 ≤ q) (ha : 0 < a) (hb : 0 < b) (hi : q+a+b ≤ H) :
    |(-R) * (pair U q a b / (a*b)) - ClockSelection.estimate U R a b| ≤
      R * ((δ+ε) / (a*b)) := by
  have t := stability two three hq ha.le hb.le hi
  rw [ClockSelection.estimate, ← mul_sub, ← sub_div, abs_mul, abs_neg, abs_of_pos hr,
    abs_div, abs_of_pos (mul_pos ha hb)]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right t (mul_pos ha hb).le) hr.le

end GroupingInteraction
