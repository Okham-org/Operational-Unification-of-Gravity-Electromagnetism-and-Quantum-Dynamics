import Minimum

namespace EnvelopeStudy
open MinimumStudy
noncomputable section

variable {ι : Type} [Fintype ι]

/-- A quantitative comparison valid against every competing potential.
The field contributes the full quadratic gap. The nonnegative loads only
increase it through the tangent inequality for the exponential. -/
theorem gap (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (E u : ι → ℝ)
    (symm : ∀ a b : ι → ℝ, (∑ i, a i * L b i) = ∑ i, b i * L a i)
    (loads : ∀ i, 0 ≤ E i)
    (h : ∀ i, L u i + E i * Real.exp (u i) = 0) (v : ι → ℝ) :
    action L E u + (∑ i, (v-u) i * L (v-u) i) / 2 ≤ action L E v := by
  have point (i : ι) :
      E i * (Real.exp (u i) - 1) ≤
      E i * (Real.exp (v i) - 1) + (v i - u i) * L u i := by
    have tangent := Real.add_one_le_exp (v i - u i)
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at tangent
    rw [eq_neg_of_add_eq_zero_left (h i)]
    linarith only [mul_le_mul_of_nonneg_left tangent (loads i)]
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)
  rw [Finset.sum_add_distrib] at sum
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib] at sum
  unfold action
  simp only [map_sub, Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
  linarith only [sum, symm u v]

theorem strict (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (E u : ι → ℝ)
    (symm : ∀ a b : ι → ℝ, (∑ i, a i * L b i) = ∑ i, b i * L a i)
    (positive : ∀ a : ι → ℝ, a ≠ 0 → 0 < ∑ i, a i * L a i)
    (loads : ∀ i, 0 ≤ E i)
    (h : ∀ i, L u i + E i * Real.exp (u i) = 0)
    (v : ι → ℝ) (ne : v ≠ u) :
    action L E u < action L E v := by
  have pos := positive (v-u) (sub_ne_zero.mpr ne)
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (half_pos pos)) (gap L E u symm loads h v)

theorem unique (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (E u v : ι → ℝ)
    (symm : ∀ a b : ι → ℝ, (∑ i, a i * L b i) = ∑ i, b i * L a i)
    (positive : ∀ a : ι → ℝ, a ≠ 0 → 0 < ∑ i, a i * L a i)
    (loads : ∀ i, 0 ≤ E i)
    (h : ∀ i, L u i + E i * Real.exp (u i) = 0)
    (hv : ∀ i, L v i + E i * Real.exp (v i) = 0) :
    u = v := by
  by_contra ne
  exact lt_asymm (strict L E u symm positive loads h v (Ne.symm ne))
    (strict L E v symm positive loads hv u ne)

theorem component (f : ℝ → ι → ℝ) (df : ι → ℝ) (t₀ : ℝ)
    (hf : HasDerivAt f df t₀) (i : ι) :
    HasDerivAt (fun t => f t i) (df i) t₀ := by
  let eval : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  exact eval.hasFDerivAt.comp_hasDerivAt t₀ hf

/-- Only the equation at the evaluation point is needed. The derivative
through the potential cancels even for paths away from equilibrium. -/
theorem envelope (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (E u : ℝ → ι → ℝ) (t₀ : ℝ) (dE du : ι → ℝ)
    (symm : ∀ a b : ι → ℝ, (∑ i, a i * L b i) = ∑ i, b i * L a i)
    (h : ∀ i, L (u t₀) i + E t₀ i * Real.exp (u t₀ i) = 0)
    (hE : HasDerivAt E dE t₀) (hu : HasDerivAt u du t₀) :
    HasDerivAt (fun t => action L (E t) (u t))
      (∑ i, dE i * (Real.exp (u t₀ i) - 1)) t₀ := by
  have hL : HasDerivAt (fun t => L (u t)) (L du) t₀ :=
    (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt t₀ hu
  have field :
      HasDerivAt (fun t => ∑ i, u t i * L (u t) i)
        (∑ i, (du i * L (u t₀) i + u t₀ i * L du i)) t₀ :=
    HasDerivAt.fun_sum fun i _ =>
      (component u du t₀ hu i).fun_mul (component _ _ _ hL i)
  have coupled :
      HasDerivAt (fun t => ∑ i, E t i * (Real.exp (u t i) - 1))
        (∑ i, (dE i * (Real.exp (u t₀ i) - 1) +
               E t₀ i * (Real.exp (u t₀ i) * du i))) t₀ :=
    HasDerivAt.fun_sum fun i _ =>
      (component E dE t₀ hE i).fun_mul ((component u du t₀ hu i).exp.sub_const 1)
  apply ((field.div_const 2).fun_add coupled).congr_deriv
  simp only [Finset.sum_add_distrib, symm (u t₀) du]
  have cancel : (∑ i, du i * L (u t₀) i) + ∑ i, E t₀ i * (Real.exp (u t₀ i) * du i) = 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [eq_neg_of_add_eq_zero_left (h i)]
    ring
  linarith only [cancel]

end
end EnvelopeStudy
