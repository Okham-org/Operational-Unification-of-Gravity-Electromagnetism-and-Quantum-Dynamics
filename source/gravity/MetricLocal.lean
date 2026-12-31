import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.LinearCombination

/- The two trace identities, two 00 identities and evolution equation
   are inputs. These arguments concern their mathematical consequences. -/
noncomputable section
namespace MetricLocal
open Set

/-- Two preparations with distinct squared expansion rates and one
    shared nonzero curvature velocity determine the four coefficients. -/
theorem eliminate {L₁ L₂ c v f₀ f₁ f₂ f₃ lam : ℝ}
    (hne : L₁^2 ≠ L₂^2) (hc : 0 < c) (hv : v ≠ 0)
    (tr₁ : 2*c^2*f₀ - 12*f₂*L₁*v + 3*f₃*v^2 = 0)
    (tr₂ : 2*c^2*f₀ - 12*f₂*L₂*v + 3*f₃*v^2 = 0)
    (tt₁ : 3*(f₁-lam)*L₁^2 = -c^2*f₀/2 - 3*L₁*f₂*v)
    (tt₂ : 3*(f₁-lam)*L₂^2 = -c^2*f₀/2 - 3*L₂*f₂*v) :
    f₂ = 0 ∧ f₀ = 0 ∧ f₃ = 0 ∧ f₁ = lam := by
  have hd : L₁ - L₂ ≠ 0 := sub_ne_zero.mpr (fun h => hne (by rw [h]))
  have h₂ : f₂ = 0 := by
    apply mul_right_cancel₀ (show 12*(L₁ - L₂)*v ≠ 0 by positivity)
    linear_combination tr₂ - tr₁
  rw [h₂] at tr₁ tt₁ tt₂
  have h₁ : f₁ = lam := by
    apply mul_right_cancel₀ (mul_ne_zero (show (3:ℝ) ≠ 0 by norm_num) (sub_ne_zero.mpr hne))
    linear_combination tt₁ - tt₂
  rw [h₁] at tt₁
  have h₀ : f₀ = 0 := by
    apply mul_right_cancel₀ (show c^2 ≠ 0 by positivity)
    linear_combination 2*tt₁
  rw [h₀] at tr₁
  refine ⟨h₂,h₀,?_,h₁⟩
  apply mul_right_cancel₀ (show 3*v^2 ≠ 0 by positivity)
  linear_combination tr₁

/-- Zero Cauchy data for D'' = H D' - 2 H' D force D = D' = 0 on any
    interval of validity. Using U = D' + 2 H D makes the matrix depend
    continuously on H alone, without a separate continuity bound on H'. -/
theorem zero_solution {s : Set ℝ} (hs : s.OrdConnected) {t₀ : ℝ} (ht : t₀ ∈ s)
    {H H' D D' : ℝ → ℝ}
    (hH : ∀ t ∈ s, HasDerivAt H (H' t) t)
    (hD : ∀ t ∈ s, HasDerivAt D (D' t) t)
    (ode : ∀ t ∈ s, HasDerivAt D' (H t * D' t - 2 * H' t * D t) t)
    (hz : D t₀ = 0) (hz' : D' t₀ = 0) :
    ∀ x ∈ s, D x = 0 ∧ D' x = 0 := by
  let Y := fun t => (D t, D' t + 2 * H t * D t)
  let row : ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun t =>
    ContinuousLinearMap.snd ℝ ℝ ℝ - (2 * H t) • ContinuousLinearMap.fst ℝ ℝ ℝ
  let A : ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ) := fun t => (row t).prod ((3 * H t) • row t)
  have ih : Y t₀ = (0 : ℝ × ℝ) := by simp [Y,hz,hz']
  have sol : ∀ t ∈ s, HasDerivAt Y (A t (Y t)) t := by
    intro t ht
    have hu := (ode t ht).fun_add (((hH t ht).const_mul 2).fun_mul (hD t ht))
    apply ((hD t ht).prodMk hu).congr_deriv
    change (_,_) = (D' t + 2*H t*D t - 2*H t*D t,
      3*H t*(D' t + 2*H t*D t - 2*H t*D t))
    apply Prod.ext <;> dsimp <;> ring
  have ca : ContinuousOn A s := by
    have ch := HasDerivAt.continuousOn hH
    have cr : ContinuousOn row s :=
      continuousOn_const.sub ((continuousOn_const.mul ch).smul continuousOn_const)
    have cr' : ContinuousOn (fun t => (3 * H t) • row t) s :=
      (continuousOn_const.mul ch).smul cr
    have cp := (ContinuousLinearMap.prodL (𝕜 := ℝ) (E := ℝ × ℝ)
      (F := ℝ) (G := ℝ) ℝ).continuous.comp_continuousOn (cr.prodMk cr')
    simpa only [Function.comp_def,ContinuousLinearMap.prodL_apply] using cp
  intro x hx
  have seg := hs.uIcc_subset ht hx
  obtain ⟨C,bound⟩ := isCompact_uIcc.exists_bound_of_continuousOn (ca.mono seg)
  have lip (t : ℝ) (h : t ∈ uIcc t₀ x) :
      LipschitzOnWith C.toNNReal (A t) univ :=
    ((A t).lipschitzWith.weaken (NNReal.coe_le_coe.mp
      ((bound t h).trans (Real.le_coe_toNNReal C)))).lipschitzOnWith
  have cy := (HasDerivAt.continuousOn sol).mono seg
  have d0 (t : ℝ) : HasDerivAt (fun _ => (0 : ℝ × ℝ)) (A t 0) t := by
    rw [map_zero]
    exact hasDerivAt_const _ _
  have eq : Y x = (0 : ℝ × ℝ) := by
    rcases le_total t₀ x with h|h
    · rw [uIcc_of_le h] at lip cy seg
      exact ODE_solution_unique_of_mem_Icc_right
        (v := fun t => A t) (s := fun _ => univ) (g := fun _ => 0)
        (fun t ht => lip t (Ico_subset_Icc_self ht)) cy
        (fun t ht => (sol t (seg (Ico_subset_Icc_self ht))).hasDerivWithinAt)
        (fun _ _ => trivial) continuousOn_const (fun t _ => (d0 t).hasDerivWithinAt)
        (fun _ _ => trivial) ih ⟨h,le_rfl⟩
    · rw [uIcc_of_ge h] at lip cy seg
      exact ODE_solution_unique_of_mem_Icc_left
        (v := fun t => A t) (s := fun _ => univ) (g := fun _ => 0)
        (fun t ht => lip t (Ioc_subset_Icc_self ht)) cy
        (fun t ht => (sol t (seg (Ioc_subset_Icc_self ht))).hasDerivWithinAt)
        (fun _ _ => trivial) continuousOn_const (fun t _ => (d0 t).hasDerivWithinAt)
        (fun _ _ => trivial) ih ⟨le_rfl,h⟩
  have dx : D x = 0 := congrArg Prod.fst eq
  exact ⟨dx, by simpa [Y,dx] using congrArg Prod.snd eq⟩

end MetricLocal
