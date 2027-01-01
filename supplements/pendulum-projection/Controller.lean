import Projection
import FeedbackCircuit

/-! A causal register can hold or skip steps. It keeps the current value
and a forecast, not the last two measurements after a hold or double turn. -/
noncomputable section
namespace ArmFeedback
open Real ArmProjection
abbrev Pair := ℝ × ℝ

def seed (previous current : ℝ) : Pair := (current, 2 - previous)

theorem causal (σ θ : ℝ) :
    seed (readX σ θ) (readX σ (θ + π/2)) = record σ (θ + π/2) := by
  rw [closed]
  rfl

def accept (p : Pair) : Bool := decide (p.2 < 5/4)
def stopBefore (p : Pair) : Pair := if p.2 < 5/4 then turn p else p
def bypass (p : Pair) : Pair := if p.2 < 5/4 then turn p else turn (turn p)

theorem realized (σ θ : ℝ) :
    bypass (record σ θ) =
    record σ (if readX σ (θ + π/2) < 5/4 then θ + π/2 else (θ + π/2) + π/2) := by
  unfold bypass
  change (if readX σ (θ + π/2) < 5/4 then _ else _) = _
  split_ifs <;> simp only [closed]

theorem same_reading (σ : ℝ) (hs : σ ≤ 1) :
    (record σ (π/2)).1 = (record σ (-(π/2))).1 ∧
    accept (record σ (π/2)) = false ∧ accept (record σ (-(π/2))) = true := by
  have hr := radius_min hs
  rw [quadrature, quadrature]
  simp [accept, cos_pi_div_two, sin_pi_div_two, cos_neg, sin_neg]
  constructor <;> linarith

def energy (p : Pair) : ℝ := (p.1-1)^2+(p.2-1)^2

theorem turn_energy (p : Pair) : energy (turn p) = energy p := by
  simp only [energy, turn]
  ring

theorem conserved (p : Pair) :
    energy (stopBefore p) = energy p ∧ energy (bypass p) = energy p := by
  unfold stopBefore bypass
  split_ifs <;> simp [turn_energy]

theorem reachable (p : Pair) (h : 1/8 ≤ energy p)
    (a : p.2 < 5/4) (b : (turn p).2 < 5/4) (c : (turn (turn p)).2 < 5/4) :
    5/4 ≤ (turn (turn (turn p))).2 := by
  by_contra! d
  simp only [turn] at b c d
  unfold energy at h
  have hx := mul_pos (sub_pos.mpr d) (sub_pos.mpr b)
  have hy := mul_pos (sub_pos.mpr a) (sub_pos.mpr c)
  nlinarith only [hx,hy,h]

theorem locked (p : Pair) (h : 5/4 ≤ p.2) : stopBefore p = p :=
  ite_eq_right (not_lt.mpr h)

def third (p : Pair) := stopBefore (stopBefore (stopBefore p))

theorem stop_bound (p : Pair) (h : 1/8 ≤ energy p) :
    5/4 ≤ (third p).2 ∧ stopBefore (third p) = third p := by
  suffices hi : 5/4 ≤ (third p).2 from ⟨hi,locked _ hi⟩
  unfold third
  by_cases a : p.2 < 5/4
  · rw [show stopBefore p = turn p from ite_eq_left a]
    by_cases b : (turn p).2 < 5/4
    · rw [show stopBefore (turn p) = turn (turn p) from ite_eq_left b]
      by_cases c : (turn (turn p)).2 < 5/4
      · rw [show stopBefore (turn (turn p)) = turn (turn (turn p)) from ite_eq_left c]
        exact reachable p h a b c
      · rw [locked _ (le_of_not_gt c)]
        exact le_of_not_gt c
    · rw [locked _ (le_of_not_gt b), locked _ (le_of_not_gt b)]
      exact le_of_not_gt b
  · rw [locked _ (le_of_not_gt a), locked _ (le_of_not_gt a), locked _ (le_of_not_gt a)]
    exact le_of_not_gt a

theorem stop_arm (σ θ : ℝ) (hs : σ ≤ 1) :
    5/4 ≤ (third (record σ θ)).2 ∧
    stopBefore (third (record σ θ)) = third (record σ θ) := by
  apply stop_bound
  unfold energy
  rw [recover]
  nlinarith [radius_min hs]

/-- Terminal readings after successive commands, starting at phase zero.
A double turn still passes through an intermediate phase. -/
theorem cycle (σ : ℝ) (hs : σ ≤ 1) :
    let a := record σ 0
    let b : Pair := (1, 1 + radius σ)
    let c : Pair := (1, 1 - radius σ)
    bypass a = b ∧ bypass b = c ∧ bypass c = a ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  have hr := radius_min hs
  rw [quadrature]
  have low : 1 - radius σ < 5/4 := by linarith
  have high : ¬ 1 + radius σ < 5/4 := by linarith
  have mid : (1:ℝ) < 5/4 := by norm_num
  simp only [cos_zero, sin_zero, mul_one, mul_zero, add_zero, bypass,
    ite_eq_left low, ite_eq_right high, ite_eq_left mid, turn, Prod.mk.injEq, ne_eq]
  push Not
  repeat' constructor
  all_goals
    intros
    linarith

theorem arm_bank {n : ℕ} (f : ArmCircuit.Feedback.Bits n → ArmCircuit.Feedback.Bits n)
    (σ : ℝ) (hs : σ ≤ 1) (e : Bool → Bool → ℝ)
    (he : ∀ a b, |e a b| < 1/4) :
    ∃ bank : ArmCircuit.Feedback.Bank n, ∀ v t,
      ArmCircuit.Feedback.run (gate σ e) bank v t = f^[t] v :=
  ArmCircuit.Feedback.universal _ (nand hs e he) f

#print axioms causal
#print axioms realized
#print axioms same_reading
#print axioms turn_energy
#print axioms conserved
#print axioms reachable
#print axioms locked
#print axioms stop_bound
#print axioms stop_arm
#print axioms cycle
#print axioms arm_bank
end ArmFeedback
