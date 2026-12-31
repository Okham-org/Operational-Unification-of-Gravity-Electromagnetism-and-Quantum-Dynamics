import Ejemplos

/-! Reconstruction, a test with a held-out face and an invariant witness.
Larger products act last on the left. No trajectory parameter is used. -/
namespace Lazos
open Transporte Ejemplos

variable {G X : Type*} [Group G]

/-- Three based faces determine the fourth, transported to the base.
This kinematic identity holds even for unrelated edge configurations. -/
theorem cara (U : X → X → G) (hu : Orientado U) (p x y z : X) :
    triangulos p U z x * triangulos p U y z * triangulos p U x y =
      (U p x)⁻¹ * triangulos x U y z * U p x := by
  simp only [triangulos, camino, hu.2 p x, hu.2 p y, hu.2 p z]
  group

/-- Comparison of two full holonomies needs one common frame. -/
theorem relativo (a b g : G) :
    (g * a * g⁻¹)⁻¹ * (g * b * g⁻¹) = g * (a⁻¹*b) * g⁻¹ := by group

theorem misma_identidad (a b g : G) :
    (g * a * g⁻¹)⁻¹ * (g * b * g⁻¹) = 1 ↔ a⁻¹ * b = 1 := by
  rw [inv_mul_eq_one, inv_mul_eq_one, mul_left_inj, mul_right_inj]

/-- Reversing two factors always gives conjugates. -/
theorem permutar (a b : G) : b*a = b*(a*b)*b⁻¹ := by group

theorem testigo (a b : G) (h : a * b ≠ b * a) :
    a⁻¹ * a = 1 ∧ a⁻¹ * (b*a*b⁻¹) ≠ 1 := by
  refine ⟨inv_mul_cancel _, ?_⟩
  intro e
  have he := inv_mul_eq_one.mp e
  apply h
  calc a*b = (b*a*b⁻¹)*b := congrArg (· * b) he
       _ = b*a := by group

theorem doble (a b : G) (h : a * b ≠ b * a) :
    ∀ g : G, (g*a*g⁻¹)⁻¹ * (g*(b*a*b⁻¹)*g⁻¹) ≠ 1 := by
  intro g e
  exact (testigo a b h).2 ((misma_identidad a _ g).mp e)

noncomputable section
open Matrix
def traza (u : SU2) : ℂ := u.val 0 0 + u.val 1 1

/-- A₂ and its conjugate by B₂ have identical trace. -/
theorem traza_sola :
    traza A₂ = 0 ∧ traza (B₂*A₂*B₂⁻¹) = 0 := by
  change _ ∧ traza (B₂*A₂*star B₂) = 0
  simp only [traza, Submonoid.coe_mul, Matrix.specialUnitaryGroup.coe_star, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
  norm_num [A₂, B₂]

theorem traza_relativa :
    traza (A₂⁻¹ * A₂) = 2 ∧ traza (A₂⁻¹ * (B₂*A₂*B₂⁻¹)) = -2 := by
  rw [inv_mul_cancel]
  change _ ∧ traza (star A₂ * (B₂*A₂*star B₂)) = -2
  simp only [traza, Submonoid.coe_mul, Matrix.specialUnitaryGroup.coe_star, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
  norm_num [A₂, B₂]
end
end Lazos
