import Square
import Multiples

/-! Composition in square coordinates. Neither the product nor the recursion
needs a square root or an angle evaluation. This does not bound bit growth. -/
noncomputable section
namespace ArmSquare
open ArmFeedback ArmProjection ArmMultiples Real

def mulBox (x y : Pair) : Pair := square (compose x y)

theorem ignore_scale (v : Pair) {k : ℝ} (hk : 0 < k) :
    square (k • v) = square v := by
  rw [square, square, box_scale, abs_of_pos hk, smul_smul, mul_inv,
      mul_comm k⁻¹, mul_assoc, inv_mul_cancel₀ hk.ne', mul_one]

theorem scale_compose (x y : Pair) (r s : ℝ) :
    compose (r • x) (s • y) = (r*s) • compose x y := by
  apply Prod.ext <;> simp only [compose, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

theorem box_pos (θ : ℝ) : 0 < box (unit θ) := by
  apply (positive _).1
  intro h
  have hr := unit_radius θ
  rw [h] at hr
  simp [radial] at hr

theorem add_angles (α β : ℝ) :
    mulBox (square (unit α)) (square (unit β)) = square (unit (α+β)) := by
  unfold mulBox
  conv => lhs; arg 1; lhs; unfold square
  conv => lhs; arg 1; rhs; unfold square
  rw [scale_compose, composition, ignore_scale _ (mul_pos (inv_pos.mpr (box_pos α))
    (inv_pos.mpr (box_pos β)))]

def forward (s : Pair) : ℕ → Pair
  | 0 => (1,0)
  | n+1 => mulBox (forward s n) s

def signed (s : Pair) : ℤ → Pair
  | .ofNat n => forward s n
  | .negSucc n => reflect (forward s (n+1))

theorem forward_correct (θ : ℝ) (n : ℕ) :
    forward (square (unit θ)) n = square (unit (n*θ)) := by
  induction n with
  | zero => simp [forward, unit, square, box]
  | succ n ih =>
    rw [forward, ih, add_angles, Nat.cast_succ, add_mul, one_mul]

theorem signed_correct (θ : ℝ) (n : ℤ) :
    signed (square (unit θ)) n = square (unit (n*θ)) := by
  cases n with
  | ofNat n => simpa [signed] using forward_correct θ n
  | negSucc n =>
    have cast : ((Int.negSucc n : ℤ) : ℝ) = - ((n+1 : ℕ) : ℝ) := by simp [Int.cast_negSucc]
    rw [signed, forward_correct, cast, neg_mul]
    simp [square, box, reflect, unit]

theorem bridge (θ : ℝ) (n : ℤ) :
    circle (signed (square (unit θ)) n) = harmonic (unit θ) n := by
  rw [signed_correct, harmonic_law, (from_circle (unit_radius _)).2]

theorem direct_step (θ : ℝ) :
    mulBox (signed (square (unit θ)) 2) (0,1) = onSquare (square (unit θ)) := by
  have quarter : ((0,1) : Pair) = square (unit (π/2)) := by simp [square, box, unit]
  rw [quarter, signed_correct, add_angles, echo_conjugate]
  norm_num

#print axioms ignore_scale
#print axioms scale_compose
#print axioms box_pos
#print axioms add_angles
#print axioms forward_correct
#print axioms signed_correct
#print axioms bridge
#print axioms direct_step
end ArmSquare
