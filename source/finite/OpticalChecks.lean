import Mathlib

/-! The optical model supplies the phase x and total power C.
Angles below are in radians. A spin-two rotation is a physical premise. -/
noncomputable section
namespace OpticalChecks
open Real

def sincR (x : ℝ) := if x = 0 then 1 else sin x / x
def missing (C x : ℝ) := C * (1-(sincR x)^2)

theorem twice (x : ℝ) : sincR (2*x) = sincR x * cos x := by
  by_cases a : x = 0
  · simp [a, sincR]
  · simp only [sincR,ite_eq_right a,ite_eq_right (mul_ne_zero (two_ne_zero) a),sin_two_mul]
    field_simp

theorem gain (C x : ℝ) :
    missing C (2*x) - missing C x = C * (sincR x)^2 * (sin x)^2 := by
  unfold missing
  rw [twice]
  linear_combination -(C*(sincR x)^2) * sin_sq_add_cos_sq x

theorem rejection {C x a b e : ℝ} (hc : 0 ≤ C)
    (ha : |a - missing C x| ≤ e) (hb : |b - missing C (2*x)| ≤ e) :
    -2*e ≤ b-a := by
  have t : 0 ≤ missing C (2*x) - missing C x := by rw [gain]; positivity
  linarith [(abs_le.mp ha).2,(abs_le.mp hb).1]

def falsePower (w a b θ : ℝ) :=
  w*(1-w)*((a - (cos (2*θ)*a-sin (2*θ)*b))^2 +
           (b - (sin (2*θ)*a+cos (2*θ)*b))^2)

theorem screen (w a b θ : ℝ) :
    falsePower w a b θ = 4*w*(1-w)*(a^2+b^2)*(sin θ)^2 := by
  unfold falsePower
  have d : cos (2*θ) = 1-2*(sin θ)^2 := by
    rw [cos_two_mul]
    linarith [sin_sq_add_cos_sq θ]
  linear_combination w*(1-w)*(a^2+b^2)*(sin_sq_add_cos_sq (2*θ)) -
    2*w*(1-w)*(a^2+b^2)*d

theorem example_angle : falsePower (1/2) (√2) 0 (π/4) = 1 := by
  rw [screen, sin_pi_div_four]
  norm_num [div_pow]

#print axioms twice
#print axioms gain
#print axioms rejection
#print axioms screen
#print axioms example_angle
end OpticalChecks
