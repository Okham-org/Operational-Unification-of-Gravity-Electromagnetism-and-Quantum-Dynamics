import Observable
import Cases
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Continuous equilibrium readings and a jump in exact dimension

Continuity holds on the closed load orthant for every fixed symmetric
positive definite operator. A fixed-total family of four loads then
distinguishes continuity of the readings from stability of exact rank.
The family parameter indexes equilibria and carries no dynamical law.
-/

namespace ContinuityStudy
noncomputable section
open GeometryStudy PathWorkStudy ResponseStudy ReadingStudy CasesStudy

section General

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
variable (sy : ∀ a b : ι → ℝ, (∑ i, a i * L b i) = ∑ i, b i * L a i)
variable (pos : ∀ w : ι → ℝ, w ≠ 0 → 0 < ∑ i, w i * L w i)

include sy pos

theorem clock_continuous : ContinuousOn (clocks L) {E | ∀ i, 0 ≤ E i} :=
  fun E h => (measured L sy pos E h).continuousWithinAt

theorem hessian_continuous :
    ContinuousOn (fun E => hessian L E (state L E)) {E | ∀ i, 0 ≤ E i} := by
  apply continuousOn_clm_apply.mpr
  intro w
  apply continuousOn_pi.mpr
  intro i
  simp only [hessian_apply]
  have hi : ContinuousOn (fun E => clocks L E i) {E | ∀ i, 0 ≤ E i} :=
    (continuous_apply i).comp_continuousOn (clock_continuous L sy pos)
  exact continuousOn_const.add ((continuous_apply i).continuousOn.mul (hi.mul continuousOn_const))

theorem source_continuous :
    ContinuousOn (fun E => sourceDerivative L E (state L E)) {E | ∀ i, 0 ≤ E i} := by
  apply continuousOn_clm_apply.mpr
  intro w
  apply continuousOn_pi.mpr
  intro i
  simp only [source_apply]
  have hi : ContinuousOn (fun E => clocks L E i) {E | ∀ i, 0 ≤ E i} :=
    (continuous_apply i).comp_continuousOn (clock_continuous L sy pos)
  exact hi.mul continuousOn_const

omit sy pos in
private theorem invert_on {X V : Type} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {A : X → V →L[ℝ] V} {s : Set X} (ha : ContinuousOn A s)
    (hi : ∀ x ∈ s, (A x).IsInvertible) :
    ContinuousOn (fun x => (A x).inverse) s := by
  intro x hx
  have inv := (hi x hx).contDiffAt_map_inverse (n := 0)
  exact inv.continuousAt.comp_continuousWithinAt (ha x hx)

theorem inverse_continuous :
    ContinuousOn (fun E => (hessian L E (state L E)).inverse) {E | ∀ i, 0 ≤ E i} := by
  exact invert_on (hessian_continuous L sy pos) (fun E h => nonsingular L E (state L E) pos h)

theorem response_continuous (v : (ι → ℝ) → ι → ℝ)
    (hv : ContinuousOn v {E | ∀ i, 0 ≤ E i}) :
    ContinuousOn (fun E => responseGram L E (v E)) {E | ∀ i, 0 ≤ E i} := by
  have D := source_continuous L sy pos
  have H := inverse_continuous L sy pos
  exact (D.clm_apply (H.clm_apply (D.clm_apply hv)).neg).neg

theorem signal_continuous : ContinuousOn (signal L) {E | ∀ i, 0 ≤ E i} := by
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  fin_cases j
  · exact (continuous_apply i).comp_continuousOn (clock_continuous L sy pos)
  · exact (continuous_apply i).comp_continuousOn
      (response_continuous L sy pos (fun _ _ => 1) continuousOn_const)
  · exact (continuous_apply i).comp_continuousOn
      (response_continuous L sy pos id continuousOn_id)

end General

def loads (ε : ℝ) (i : Site) := 5/2 + ε * ((i.val : ℝ) - 3/2)

theorem total (ε : ℝ) : ∑ i, loads ε i = 10 := by
  norm_num [Fin.sum_univ_four, Site, loads]
  ring

theorem nonnegative {ε : ℝ} (h : ε ∈ Set.Icc (0 : ℝ) 1) :
    ∀ i, 0 ≤ loads ε i := by
  intro i
  fin_cases i <;> norm_num [loads] <;> linarith [h.1, h.2]

theorem distinct {ε : ℝ} (h : 0 < ε) : Function.Injective (loads ε) := by
  intro i j e
  unfold loads at e
  have eq := mul_left_cancel₀ h.ne' (add_left_cancel e)
  have he : (i.val : ℝ) = (j.val : ℝ) := by linarith only [eq]
  apply Fin.ext
  exact_mod_cast he

theorem jump :
    ContinuousOn (fun ε => signal uniform (loads ε)) (Set.Icc (0 : ℝ) 1) ∧
    (∀ ε, ∑ i, loads ε i = 10) ∧
    minimumAt uniform (loads 0) 0 ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 → minimumAt uniform (loads ε) 3) := by
  refine ⟨?_, total, ?_, ?_⟩
  · have cont : Continuous loads :=
      continuous_pi fun i => continuous_const.add (continuous_id.mul continuous_const)
    exact (signal_continuous uniform (CouplingStudy.symm (1/8))
      (CouplingStudy.positive (r := 1/8) (by norm_num [Site]))).comp cont.continuousOn
      (fun _ h => nonnegative h)
  · have he : loads 0 = (1:ℝ) • point := by
      funext i
      fin_cases i <;> norm_num [loads, point]
    rw [he]
    exact (redistribution _ one_pos).1
  · intro ε h h'
    have dim := ObservableStudy.dimension (r := 1/8) (by norm_num [Site])
      (loads ε) (nonnegative ⟨h.le, h'⟩)
    have card : (Finset.univ.image (loads ε)).card = 4 := by
      rw [Finset.card_image_of_injective _ (distinct h)]
      norm_num [Site]
    rw [card] at dim
    exact dim

/-- No positive tolerance in the array of readings separates the two dimensions. -/
theorem arbitrarily_close {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ minimumAt uniform (loads ε) 3 ∧
      dist (signal uniform (loads ε)) (signal uniform (loads 0)) < δ := by
  obtain ⟨ρ, hp, hn⟩ := Metric.continuousWithinAt_iff.mp
    (jump.1 0 (by simp)) δ hd
  let ε := min (ρ/2) 1
  have he : 0 < ε := lt_min (half_pos hp) one_pos
  have hb : ε ≤ 1 := min_le_right _ _
  refine ⟨ε, he, hb, jump.2.2.2 ε he hb, hn ⟨he.le, hb⟩ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos he]
  exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hp)

end
end ContinuityStudy
