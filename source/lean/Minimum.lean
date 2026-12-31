import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace MinimumStudy

variable {ι : Type} [Fintype ι]

/-- A pinned quadratic field energy and a proposed exponential coupling.
The loads are supplied independently of the variable potential. -/
def action (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (E u : ι → ℝ) : ℝ :=
  (∑ i, u i * L u i) / 2 + ∑ i, E i * (Real.exp (u i) - 1)

theorem quadratic_continuous (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    Continuous (fun u : ι → ℝ => ∑ i, u i * L u i) :=
  continuous_finsetSum _ fun i _ =>
    (continuous_apply i).mul ((continuous_apply i).comp L.continuous_of_finiteDimensional)

theorem action_continuous (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (E : ι → ℝ) :
    Continuous (action L E) := by
  unfold action
  apply Continuous.add ((quadratic_continuous L).div_const 2)
  exact continuous_finsetSum _ fun i _ => continuous_const.mul
    ((Real.continuous_exp.comp (continuous_apply i)).sub continuous_const)

theorem quadratic_scale (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (u : ι → ℝ) (t : ℝ) :
    ∑ i, (t • u) i * L (t • u) i = t^2 * ∑ i, u i * L u i := by
  rw [map_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Positivity away from zero supplies its own uniform constant by compactness.
This also covers the zero-dimensional space, whose unit sphere is empty. -/
theorem coercive_bound (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (positive : ∀ u : ι → ℝ, u ≠ 0 → 0 < ∑ i, u i * L u i) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : ι → ℝ, c * ‖u‖^2 ≤ ∑ i, u i * L u i := by
  have lower : ∃ c : ℝ, 0 < c ∧ ∀ u ∈ Metric.sphere (0 : ι → ℝ) 1,
      c ≤ ∑ i, u i * L u i := by
    by_cases h : (Metric.sphere (0 : ι → ℝ) 1).Nonempty
    · obtain ⟨x, hx, hmin⟩ :=
        (isCompact_sphere _ _).exists_isMinOn h (quadratic_continuous L).continuousOn
      have xn : x ≠ 0 := by
        intro z
        simp [z] at hx
      exact ⟨_, positive x xn, isMinOn_iff.mp hmin⟩
    · exact ⟨1, zero_lt_one, fun u hu => (h ⟨u, hu⟩).elim⟩
  obtain ⟨c, hc, h⟩ := lower
  refine ⟨c, hc, fun u => ?_⟩
  by_cases z : u = 0
  · simp [z]
  have hn := norm_pos_iff.mpr z
  let y := ‖u‖⁻¹ • u
  have hy : y ∈ Metric.sphere (0 : ι → ℝ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    simp only [y, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have eq := quadratic_scale L y ‖u‖
  have eu : ‖u‖ • y = u := smul_inv_smul₀ hn.ne' u
  rw [eu] at eq
  rw [eq, mul_comm c]
  exact mul_le_mul_of_nonneg_left (h y hy) (sq_nonneg _)

/-- No sign property of the inverse matrix is needed. -/
theorem load_bound (E u : ι → ℝ) (loads : ∀ i, 0 ≤ E i) :
    -(∑ i, E i) ≤ ∑ i, E i * (Real.exp (u i) - 1) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_sub, mul_one]
  linarith only [mul_nonneg (loads i) (Real.exp_pos (u i)).le]

/-- Minimize on a ball containing zero and exclude any improvement outside.
The quadratic bound is derived, rather than imposed as numerical input. -/
theorem global_minimum (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (E : ι → ℝ)
    (positive : ∀ u : ι → ℝ, u ≠ 0 → 0 < ∑ i, u i * L u i)
    (loads : ∀ i, 0 ≤ E i) :
    ∃ u, ∀ v, action L E u ≤ action L E v := by
  obtain ⟨c, hc, h⟩ := coercive_bound L positive
  let R := 1 + (2 * ∑ i, E i) / c
  have ht : 0 ≤ ∑ i, E i := Finset.sum_nonneg fun i _ => loads i
  have hr : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hz : (0 : ι → ℝ) ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall, dist_self]
    exact zero_le_one.trans hr
  obtain ⟨u, _, hu⟩ := (isCompact_closedBall _ _).exists_isMinOn
    ⟨0, hz⟩ (action_continuous L E).continuousOn
  refine ⟨u, fun v => ?_⟩
  by_cases hv : v ∈ Metric.closedBall 0 R
  · exact isMinOn_iff.mp hu v hv
  apply (isMinOn_iff.mp hu 0 hz).trans
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hv
  have hv1 : 1 ≤ ‖v‖ := hr.trans hv.le
  have sq : ‖v‖ ≤ ‖v‖^2 := by nlinarith
  have lower : 2 * ∑ i, E i ≤ c * ‖v‖^2 := by
    rw [mul_comm c, ← div_le_iff₀ hc]
    exact (le_add_of_nonneg_left zero_le_one).trans (hv.le.trans sq)
  have zero : action L E 0 = 0 := by simp [action]
  rw [zero]
  unfold action
  linarith only [lower.trans (h v), load_bound E v loads]

/-- The factor converting a local load to the source in the field equation
is the derivative of the specific coupling, not an assumption about L. -/
theorem first_variation (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (E u w : ι → ℝ)
    (symm : ∀ a b : ι → ℝ, (∑ i, a i * L b i) = ∑ i, b i * L a i) :
    HasDerivAt (fun t : ℝ => action L E (u + t • w))
      (∑ i, w i * (L u i + E i * Real.exp (u i))) 0 := by
  have line (x y : ℝ) : HasDerivAt (fun t : ℝ => x + t * y) y 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const y).const_add x
  have field :
      HasDerivAt (fun t : ℝ => ∑ i, (u i + t * w i) * (L u i + t * L w i))
        (∑ i, (w i * L u i + u i * L w i)) 0 := by
    refine HasDerivAt.fun_sum (fun i _ => ?_)
    simpa only [Pi.mul_def, zero_mul, add_zero] using
      (line (u i) (w i)).mul (line (L u i) (L w i))
  have coupling :
      HasDerivAt (fun t : ℝ => ∑ i, E i * (Real.exp (u i + t * w i) - 1))
        (∑ i, E i * (Real.exp (u i) * w i)) 0 := by
    refine HasDerivAt.fun_sum (fun i _ => ?_)
    simpa only [zero_mul, add_zero] using
      ((line (u i) (w i)).exp.sub_const 1).const_mul (E i)
  simp only [action, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  apply ((field.div_const 2).add coupling).congr_deriv
  simp only [Finset.sum_add_distrib, symm u w, mul_add]
  have commute : ∑ i, E i * (Real.exp (u i) * w i) =
      ∑ i, w i * (E i * Real.exp (u i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [commute]
  ring

variable [DecidableEq ι]

theorem equilibrium (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (E u : ι → ℝ)
    (symm : ∀ a b : ι → ℝ, (∑ i, a i * L b i) = ∑ i, b i * L a i)
    (best : ∀ v, action L E u ≤ action L E v) :
    ∀ i, L u i + E i * Real.exp (u i) = 0 := by
  intro i
  let w : ι → ℝ := Pi.single i 1
  have localMin : IsLocalMin (fun t : ℝ => action L E (u + t • w)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa only [zero_smul, add_zero] using best (u + t • w)
  have z := localMin.hasDerivAt_eq_zero (first_variation L E u w symm)
  simpa [w, Pi.single_apply] using z

/-- A global minimum and its coupled source equation, in all finite dimensions. -/
theorem minimum (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (E : ι → ℝ)
    (symm : ∀ u v : ι → ℝ, (∑ i, u i * L v i) = ∑ i, v i * L u i)
    (positive : ∀ u : ι → ℝ, u ≠ 0 → 0 < ∑ i, u i * L u i)
    (loads : ∀ i, 0 ≤ E i) :
    ∃ u, (∀ v, action L E u ≤ action L E v) ∧ (∀ i, L u i + E i * Real.exp (u i) = 0) := by
  obtain ⟨u, h⟩ := global_minimum L E positive loads
  exact ⟨u, h, equilibrium L E u symm h⟩

end MinimumStudy
end
