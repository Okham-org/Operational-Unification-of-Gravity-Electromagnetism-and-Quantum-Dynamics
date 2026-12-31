import Operational
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Any finite sample admits arbitrary first and second derivatives

An extra real protocol label is supplied to index the clocks. This is
not an assertion that the operational axioms supply a physical distance.
The result extends v0.10 §16.1 from one remote reading to an arbitrary
finite survey, with simultaneous control of two local derivatives.
-/

namespace SparseClocks
noncomputable section
open scoped ContDiff
open Operational

theorem interpolate (S : Finset ℝ) (Q : ℝ → ℝ) :
    ∃ p : ℝ → ℝ, ContDiff ℝ ω p ∧ ∀ x ∈ S, p x = Q x := by
  classical
  induction S using Finset.induction_on generalizing Q with
  | empty => exact ⟨fun _ => 0,contDiff_const,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨p,hp,e⟩ := ih (fun x => (Q x - Q a)/(x-a))
    refine ⟨fun x => Q a + (x-a)*p x,by fun_prop,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · simp
    · have ne : x ≠ a := fun eq => ha (eq ▸ h)
      dsimp
      rw [e x h,mul_div_cancel₀ _ (sub_ne_zero.mpr ne)]
      ring

def exponent (a b : ℝ) (p : ℝ → ℝ) (x : ℝ) :=
  a*x + (b-a^2)/2*x^2 + x^3*p x

theorem jets (a b : ℝ) {p : ℝ → ℝ} (hp : ContDiff ℝ ω p) :
    HasDerivAt (exponent a b p) a 0 ∧
    HasDerivAt (deriv (exponent a b p)) (b-a^2) 0 := by
  have diff := hp.differentiable (by simp)
  have ex (x : ℝ) : HasDerivAt (exponent a b p)
      (a + (b-a^2)*x + (3*x^2*p x + x^3*deriv p x)) x := by
    have d := hasDerivAt_id' x
    unfold exponent
    convert ((d.const_mul a).fun_add ((d.fun_pow 2).const_mul ((b-a^2)/2))).fun_add
      ((d.fun_pow 3).fun_mul (diff x).hasDerivAt) using 1
    ring
  refine ⟨by simpa using ex 0,?_⟩
  rw [show deriv (exponent a b p) = _ from funext (fun x => (ex x).deriv)]
  have d := hasDerivAt_id' (0 : ℝ)
  have dp := (diff 0).hasDerivAt
  have hp2 : ContDiff ℝ 2 p := hp.of_le (by simp)
  have ddp := (hp2.differentiable_deriv_two 0).hasDerivAt
  convert (((d.const_mul (b-a^2)).const_add a).fun_add
    ((((d.fun_pow 2).const_mul 3).fun_mul dp).fun_add ((d.fun_pow 3).fun_mul ddp))) using 1
  norm_num


theorem finite_rates (S : Finset ℝ) (q : ℝ → ℝ)
    (pos : ∀ x ∈ S, 0 < q x) (unit : q 0 = 1) (a b : ℝ) :
    ∃ r : Profile (0 : ℝ), ContDiff ℝ ω r.rate ∧
      (∀ x ∈ S, r.rate x = q x) ∧ HasDerivAt r.rate a 0 ∧ HasDerivAt (deriv r.rate) b 0 := by
  obtain ⟨p,hp,e⟩ := interpolate S
    (fun x => (Real.log (q x) - (a*x + (b-a^2)/2*x^2))/x^3)
  let g := exponent a b p
  have smooth : ContDiff ℝ ω g := by unfold g exponent; fun_prop
  have g0 : g 0 = 0 := by simp [g,exponent]
  let r : Profile (0 : ℝ) := ⟨fun x => Real.exp (g x),fun x => Real.exp_pos _,by simp [g0]⟩
  obtain ⟨dg,ddg⟩ := jets a b hp
  have d : HasDerivAt r.rate a 0 := by
    change HasDerivAt g a 0 at dg
    simpa [r,g0] using dg.exp
  refine ⟨r,smooth.exp,?_,d,?_⟩
  · intro x hx
    by_cases h : x = 0
    · exact h ▸ (r.unit.trans unit.symm)
    change Real.exp (exponent a b p x) = q x
    unfold exponent
    rw [e x hx,mul_div_cancel₀ _ (pow_ne_zero 3 h),add_sub_cancel,Real.exp_log (pos x hx)]
  · have eq : deriv r.rate = fun x => r.rate x * deriv g x :=
      funext fun x => ((smooth.differentiable (by simp) x).hasDerivAt.exp).deriv
    rw [eq]
    change HasDerivAt g a 0 at dg
    change HasDerivAt (deriv g) (b-a^2) 0 at ddg
    convert d.fun_mul ddg using 1
    rw [r.unit,dg.deriv]
    ring

/-- Even the entire family of paired transitions on finitely many
surveyed sites admits every slope and second derivative at the base. -/
theorem finite_survey (S : Finset ℝ) (q : Profile (0 : ℝ)) (a b : ℝ) :
    ∃ r : Profile (0 : ℝ), ContDiff ℝ ω r.rate ∧
      survey (↑S : Set ℝ) r = survey (↑S : Set ℝ) q ∧
      HasDerivAt r.rate a 0 ∧ HasDerivAt (deriv r.rate) b 0 := by
  obtain ⟨r,h,e,d,dd⟩ := finite_rates S q.rate (fun x _ => q.pos x) q.unit a b
  exact ⟨r,h,(survey_eq _ r q).mpr e,d,dd⟩

end
end SparseClocks
