import Composition

/-! A radial change of coordinates for the pendulum orientation.
The maps below concern boundaries only. They neither equate areas nor
supply any new independent variable. The original radius must be kept
separately if one wants to reconstruct an unnormalized observation. -/
noncomputable section
namespace ArmSquare
open ArmFeedback ArmProjection Real

def box (v : Pair) : ℝ := max |v.1| |v.2|
def radial (v : Pair) : ℝ := √(v.1^2 + v.2^2)
def square (v : Pair) : Pair := (box v)⁻¹ • v
def circle (v : Pair) : Pair := (radial v)⁻¹ • v

theorem positive {v : Pair} (h : v ≠ 0) : 0 < box v ∧ 0 < radial v := by
  by_cases hx : v.1 = 0
  · have hy : v.2 ≠ 0 := fun hy => h (Prod.ext hx hy)
    exact ⟨lt_max_of_lt_right (abs_pos.mpr hy),
      sqrt_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy))⟩
  · exact ⟨lt_max_of_lt_left (abs_pos.mpr hx),
      sqrt_pos_of_pos (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _))⟩

theorem box_scale (v : Pair) (r : ℝ) : box (r • v) = |r| * box v := by
  simp only [box, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul,
    mul_max_of_nonneg _ _ (abs_nonneg r)]

theorem radial_scale (v : Pair) (r : ℝ) : radial (r • v) = |r| * radial v := by
  simp only [radial, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow]
  rw [← mul_add, sqrt_mul (sq_nonneg r), sqrt_sq_eq_abs]

theorem lands {v : Pair} (h : v ≠ 0) :
    box (square v) = 1 ∧ radial (circle v) = 1 := by
  obtain ⟨a,b⟩ := positive h
  rw [square, circle, box_scale, radial_scale, abs_of_pos (inv_pos.mpr a),
      abs_of_pos (inv_pos.mpr b), inv_mul_cancel₀ a.ne', inv_mul_cancel₀ b.ne']
  exact ⟨rfl,rfl⟩

theorem from_circle {v : Pair} (h : radial v = 1) :
    box (square v) = 1 ∧ circle (square v) = v := by
  have nz : v ≠ 0 := by rintro rfl; simp [radial] at h
  refine ⟨(lands nz).1, ?_⟩
  have a := (positive nz).1
  rw [circle, square, radial_scale, h, mul_one, abs_of_pos (inv_pos.mpr a),
    inv_inv, smul_inv_smul₀ a.ne']

theorem from_square {v : Pair} (h : box v = 1) :
    radial (circle v) = 1 ∧ square (circle v) = v := by
  have nz : v ≠ 0 := by rintro rfl; simp [box] at h
  refine ⟨(lands nz).2, ?_⟩
  have a := (positive nz).2
  rw [square, circle, box_scale, h, mul_one, abs_of_pos (inv_pos.mpr a),
    inv_inv, smul_inv_smul₀ a.ne']

def boundaries : {v : Pair // radial v = 1} ≃ {v : Pair // box v = 1} where
  toFun v := ⟨square v.val, (from_circle v.property).1⟩
  invFun v := ⟨circle v.val, (from_square v.property).1⟩
  left_inv v := Subtype.ext (from_circle v.property).2
  right_inv v := Subtype.ext (from_square v.property).2

theorem unit_radius (θ : ℝ) : radial (unit θ) = 1 := by
  simp only [unit, radial, Real.cos_sq_add_sin_sq, sqrt_one]

def onSquare (v : Pair) := square (echo (circle v))

theorem echo_conjugate (θ : ℝ) :
    onSquare (square (unit θ)) = square (unit (2*θ + π/2)) := by
  rw [onSquare, (from_circle (unit_radius θ)).2, echo, composition, composition]
  ring_nf

theorem record_recovery (σ θ : ℝ) :
    let r := radius σ
    let s := square (direction r (record σ θ))
    box s = 1 ∧ encode r (circle s) = record σ θ ∧
      encode r (circle (onSquare s)) = selfStep r (record σ θ) := by
  dsimp only
  rw [read_direction, (from_circle (unit_radius θ)).2, echo_conjugate,
      (from_circle (unit_radius (2*θ+π/2))).2, read_pair, read_pair, self_law]
  exact ⟨(from_circle (unit_radius θ)).1, rfl, rfl⟩

#print axioms positive
#print axioms box_scale
#print axioms radial_scale
#print axioms lands
#print axioms from_circle
#print axioms from_square
#print axioms boundaries
#print axioms unit_radius
#print axioms echo_conjugate
#print axioms record_recovery
end ArmSquare
