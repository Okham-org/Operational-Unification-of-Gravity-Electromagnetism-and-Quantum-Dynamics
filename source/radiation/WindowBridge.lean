import Mathlib

/-!
Two-window identification and a reserved third-window test.
The assumed response is X = M + f C, with the same material contrast M
and optical amplitude C in every preparation. The weights and phases
are treated as exact. The algebra does not establish this physical law.
-/
noncomputable section
namespace WindowBridge

open Real

/-- θ = νw in radians. The sinc convention is sin u / u for u ≠ 0. -/
def weight (θ : ℝ) : ℝ := 1 - (Real.sinc (θ/2))^2

def material (f g x y : ℝ) := (g*x-f*y)/(g-f)
def optical (f g x y : ℝ) := (y-x)/(g-f)
def amplification (f g : ℝ) := (|g|+|f|)/|g-f|

variable {M C f g t x y z u v e₁ e₂ e₃ : ℝ}

/-- The two expressions form an inverse in both directions. -/
theorem recover (hg : g ≠ f) :
    (x = M+f*C ∧ y = M+g*C) ↔
      (M = material f g x y ∧ C = optical f g x y) := by
  have hd := sub_ne_zero.mpr hg
  constructor
  · rintro ⟨rfl,rfl⟩
    constructor
    · unfold material; field_simp; ring
    · unfold optical; field_simp; ring
  · rintro ⟨rfl,rfl⟩
    constructor <;> unfold material optical <;> field_simp <;> ring

/-- A third reading is compatible precisely when it satisfies a
linear relation independent of both fitted coefficients. -/
theorem held_out (hg : g ≠ f) :
    (∃ M C : ℝ, x = M+f*C ∧ y = M+g*C ∧ z = M+t*C) ↔
      (g-f)*z = (g-t)*x + (t-f)*y := by
  constructor
  · rintro ⟨M,C,rfl,rfl,rfl⟩
    ring
  · intro h
    obtain ⟨a,b⟩ := (recover (x := x) (y := y) hg).mpr ⟨rfl,rfl⟩
    refine ⟨_,_,a,b,?_⟩
    apply mul_left_cancel₀ (sub_ne_zero.mpr hg)
    rw [h]
    unfold material optical
    have hd := sub_ne_zero.mpr hg
    field_simp
    ring

/-- Independent absolute budgets on the two readings, with exact weights. -/
theorem material_error (hg : g ≠ f) (hx : x = M+f*C) (hy : y = M+g*C)
    (hu : |u-x| ≤ e₁) (hv : |v-y| ≤ e₂) :
    |material f g u v - M| ≤ (|g| * e₁+|f| * e₂)/|g-f| := by
  have hm := ((recover hg).mp ⟨hx,hy⟩).1
  rw [hm, material, material, ← sub_div, abs_div]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  rw [show g*u-f*v-(g*x-f*y) = g*(u-x)-f*(v-y) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hv (abs_nonneg _))

theorem common_budget (hg : g ≠ f) (hx : x = M+f*C) (hy : y = M+g*C)
    (hu : |u-x| ≤ e₁) (hv : |v-y| ≤ e₁) :
    |material f g u v - M| ≤ amplification f g * e₁ := by
  exact (material_error hg hx hy hu hv).trans_eq (by unfold amplification; ring)

/-- Half a turn, one turn and one and a half turns. -/
theorem weights :
    weight π = 1-4/π^2 ∧ weight (2*π) = 1 ∧ weight (3*π) = 1-4/(9*π^2) := by
  refine ⟨?_,?_,?_⟩
  · rw [weight, Real.sinc_apply, ite_eq_right (by positivity), Real.sin_pi_div_two]
    field_simp
    ring
  · rw [weight, show 2*π/2 = π by ring, Real.sinc_apply, ite_eq_right Real.pi_ne_zero,
        Real.sin_pi]
    norm_num
  · rw [weight, Real.sinc_apply, ite_eq_right (by positivity),
        show 3*π/2 = π/2+π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
    field_simp
    ring

theorem ordered : 0 < weight π ∧ weight π < weight (2*π) := by
  rw [weights.1, weights.2.1]
  constructor
  · rw [sub_pos, div_lt_one (by positivity)]
    nlinarith [Real.pi_gt_three]
  · exact sub_lt_self _ (by positivity)

/-- The third window tests a prediction from the first two, with no
free coefficients left. Necessity and sufficiency hold for real M,C. -/
theorem turns :
    (∃ M C : ℝ, x = M+weight π*C ∧ y = M+weight (2*π)*C ∧
        z = M+weight (3*π)*C) ↔ 9*z = x+8*y := by
  rw [held_out ordered.2.ne', weights.1, weights.2.1, weights.2.2]
  field_simp
  constructor <;> intro h <;> linarith

theorem factor : amplification (weight π) (weight (2*π)) = π^2/2-1 := by
  rw [amplification, abs_of_pos (ordered.1.trans ordered.2),
    abs_of_pos ordered.1, abs_of_pos (sub_pos.mpr ordered.2), weights.1, weights.2.1,
    sub_sub_cancel]
  field_simp
  ring

/-- Opposed offsets attain the material error factor with either sign. -/
theorem sharp (x y e : ℝ) :
    material (weight π) (weight (2*π)) (x+e) (y-e) -
      material (weight π) (weight (2*π)) x y = (π^2/2-1)*e := by
  rw [← factor, amplification, abs_of_pos (ordered.1.trans ordered.2),
    abs_of_pos ordered.1, abs_of_pos (sub_pos.mpr ordered.2)]
  unfold material
  ring

/-- The third-window residual has an exact test even with independent
error boxes on all three observations. -/
theorem turns_errors (h₁ : 0 ≤ e₁) (h₂ : 0 ≤ e₂) (h₃ : 0 ≤ e₃) :
    (∃ M C : ℝ, |M+weight π*C-x| ≤ e₁ ∧ |M+weight (2*π)*C-y| ≤ e₂ ∧
        |M+weight (3*π)*C-z| ≤ e₃) ↔
      |9*z-x-8*y| ≤ e₁+8*e₂+9*e₃ := by
  constructor
  · rintro ⟨M,C,hx,hy,hz⟩
    have h := turns.mp (show ∃ a b : ℝ, M+weight π*C = a+weight π*b ∧
        M+weight (2*π)*C = a+weight (2*π)*b ∧
        M+weight (3*π)*C = a+weight (3*π)*b from ⟨M,C,rfl,rfl,rfl⟩)
    obtain ⟨lx,ux⟩ := abs_le.mp hx
    obtain ⟨ly,uy⟩ := abs_le.mp hy
    obtain ⟨lz,uz⟩ := abs_le.mp hz
    rw [abs_le]
    constructor <;> linarith
  · intro h
    let r := 9*z-x-8*y
    let d := e₁+8*e₂+9*e₃
    have hr : |r| ≤ d := h
    have hd := (abs_nonneg r).trans hr
    obtain ⟨s,hs,eq⟩ : ∃ s : ℝ, |s| ≤ 1 ∧ s*d = r := by
      rcases hd.eq_or_lt with he|hp
      · have hz := abs_nonpos_iff.mp (hr.trans_eq he.symm)
        exact ⟨0, by norm_num, by rw [hz,zero_mul]⟩
      · exact ⟨r/d, by rw [abs_div, abs_of_pos hp, div_le_one hp]; exact hr,
          div_mul_cancel₀ _ hp.ne'⟩
    unfold r d at eq
    obtain ⟨M,C,hx,hy,hz⟩ := turns.mpr (show
        9*(z-s*e₃) = (x+s*e₁)+8*(y+s*e₂) by linarith)
    refine ⟨M,C,?_,?_,?_⟩
    · rw [← hx, add_sub_cancel_left, abs_mul, abs_of_nonneg h₁]
      exact mul_le_of_le_one_left h₁ hs
    · rw [← hy, add_sub_cancel_left, abs_mul, abs_of_nonneg h₂]
      exact mul_le_of_le_one_left h₂ hs
    · rw [← hz, sub_right_comm, sub_self, zero_sub, abs_neg, abs_mul, abs_of_nonneg h₃]
      exact mul_le_of_le_one_left h₃ hs

#print axioms recover
#print axioms held_out
#print axioms material_error
#print axioms common_budget
#print axioms weights
#print axioms ordered
#print axioms turns
#print axioms factor
#print axioms sharp
#print axioms turns_errors

end WindowBridge
