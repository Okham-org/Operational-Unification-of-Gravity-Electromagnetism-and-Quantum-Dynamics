import Mechanics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
Two frequencies in a reduced coupled model. The curves are defined on ℝ.
Only intervals where the scale is strictly positive allow the scale-factor
interpretation.
-/
noncomputable section
namespace Modes
open Mechanics Real

def a : Curve where
  x t := 4 * cos t + cos (2 * t)
  v t := -4 * sin t - 2 * sin (2 * t)
  dx := by
    intro t
    convert ((hasDerivAt_cos t).const_mul 4).add (((hasDerivAt_id' t).const_mul 2).cos)
      using 1
    ring
  cv := by fun_prop

def A : Curve where
  x t := -cos t - cos (2 * t)
  v t := sin t + 2 * sin (2 * t)
  dx := by
    intro t
    convert (hasDerivAt_cos t).neg.sub (((hasDerivAt_id' t).const_mul 2).cos) using 1
    ring
  cv := by fun_prop

def b (t : ℝ) : ℝ := -4 * cos t - 4 * cos (2 * t)
def B (t : ℝ) : ℝ := cos t + 4 * cos (2 * t)

theorem cb : Continuous b := by unfold b; fun_prop
theorem cB : Continuous B := by unfold B; fun_prop

theorem da (t : ℝ) : HasDerivAt a.v (b t) t := by
  simp only [a, b]
  convert ((hasDerivAt_sin t).const_mul (-4)).sub
    ((((hasDerivAt_id' t).const_mul 2).sin).const_mul 2) using 1
  ring

theorem dA (t : ℝ) : HasDerivAt A.v (B t) t := by
  simp only [A, B]
  convert (hasDerivAt_sin t).add
    ((((hasDerivAt_id' t).const_mul 2).sin).const_mul 2) using 1
  ring

theorem grav (t : ℝ) : 6 * b t = 24 * A.x t := by
  simp only [b, A]
  ring

theorem field (t : ℝ) : B t + 5 * A.x t = -(a.x t) := by
  simp only [B, A, a]
  ring

theorem initial :
    3 * (a.v 0)^2 - 24 * ((A.v 0)^2 / 2 + 5 * (A.x 0)^2 / 2 + a.x 0 * A.x 0) = 0 := by
  norm_num [a, A]

/-- Direct verification, independent of propagation by conservation. -/
theorem constraint (t : ℝ) :
    3 * (a.v t)^2 - 24 * ((A.v t)^2 / 2 + 5 * (A.x t)^2 / 2 + a.x t * A.x t) = 0 := by
  simp only [a, A]
  linarith only [sin_sq_add_cos_sq t, sin_sq_add_cos_sq (2 * t)]

def witness : ℝ := arccos (1 / 3)

theorem at_witness :
    a.x witness = 5 / 9 ∧ A.x witness = 4 / 9 ∧ 0 < A.v witness := by
  have hc : cos witness = 1 / 3 := cos_arccos (by norm_num) (by norm_num)
  have hs : 0 < sin witness := sin_pos_of_pos_of_lt_pi (arccos_pos.mpr (by norm_num))
    (arccos_lt_pi.mpr (by norm_num))
  simp only [a, A, cos_two_mul, sin_two_mul, hc]
  constructor
  · norm_num
  constructor
  · norm_num
  · linarith only [hs]

theorem nonzero : ∃ t, 0 < a.x t ∧ 0 < A.x t ∧ A.v t ≠ 0 := by
  refine ⟨witness, ?_, ?_, ne_of_gt at_witness.2.2⟩
  · rw [at_witness.1]; norm_num
  · rw [at_witness.2.1]; norm_num


/-- The nonzero coupling persists locally with a decreasing scale and
increasing potential, away from zeros of the scale. -/
theorem active_interval : ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t - witness| < ε →
    0 < a.x t ∧ 0 < A.x t ∧ a.v t < 0 ∧ 0 < A.v t := by
  have hc : cos witness = 1 / 3 := cos_arccos (by norm_num) (by norm_num)
  have hs : 0 < sin witness := sin_pos_of_pos_of_lt_pi (arccos_pos.mpr (by norm_num))
    (arccos_lt_pi.mpr (by norm_num))
  have hv : a.v witness < 0 := by
    simp only [a, sin_two_mul, hc]
    linarith only [hs]
  let S := {t : ℝ | 0 < a.x t ∧ 0 < A.x t ∧ a.v t < 0 ∧ 0 < A.v t}
  have hz : Continuous (fun _ : ℝ => (0 : ℝ)) := continuous_const
  have ho : IsOpen S := (isOpen_lt hz (cx a)).inter
    ((isOpen_lt hz (cx A)).inter
      ((isOpen_lt a.cv hz).inter (isOpen_lt hz A.cv)))
  have ht : witness ∈ S := ⟨by rw [at_witness.1]; norm_num,
    by rw [at_witness.2.1]; norm_num, hv, at_witness.2.2⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho witness ht
  exact ⟨ε, hε, fun t h => hball (Metric.mem_ball.mpr (by rwa [Real.dist_eq]))⟩

end Modes

