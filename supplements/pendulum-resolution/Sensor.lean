import Nested

/-! Exact probes. The angle of the second arm includes its winding number. -/
noncomputable section
namespace ArmPlan
open ArmCube Okham.Eta

def phase (s : ℂ) : ℝ := -s.im * Real.log 2

def calibrate (h φ : ℝ) : ℂ :=
  ⟨-Real.log h / Real.log 2, -φ / Real.log 2⟩

def factor (h φ : ℝ) : ℝ := ‖calibrate h φ‖ / (2 * (calibrate h φ).re)

def divisor (z : ℂ) := 1 - 2*z

theorem recover (s : ℂ) : calibrate (point s 2).2 (phase s) = s := by
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  apply Complex.ext <;>
    simp only [point, calibrate, phase, Nat.cast_ofNat, Real.log_rpow (by norm_num : (0:ℝ)<2)] <;>
    field_simp

theorem from_two (s : ℂ) :
    divisor (decode (point s 2)) = (1 - (2:ℂ)^(1-s)) := by
  rw [decode_point s (by decide : 1 ≤ (2:ℕ))]
  simp only [divisor, Nat.cast_ofNat, sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num : (2:ℂ) ≠ 0),
    Complex.cpow_one]

theorem sensed (s : ℂ) {N : ℕ} (hn : 1 ≤ N) :
    factor (point s 2).2 (phase s) * (point s (2*N-1)).2 = tailRadius s N := by
  simp only [factor, recover]
  simp [point, tailRadius, Nat.cast_sub (by omega : 1 ≤ 2*N)]

#print axioms recover
#print axioms from_two
#print axioms sensed

end ArmPlan
