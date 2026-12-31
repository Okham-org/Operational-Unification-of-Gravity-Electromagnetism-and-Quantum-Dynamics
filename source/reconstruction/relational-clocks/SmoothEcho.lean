import EchoForm
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# A two-control regularity criterion for quadratic echo time

The station controls form a real vector space with no assigned norm.
Only the two real knobs used to mix a pair of controls carry a topology.
The response below is the squared infinitesimal echo time. No finite
propagation distance is assumed to obey the same scaling.
-/
noncomputable section
namespace SmoothEcho
open Filter
open scoped Topology

abbrev Knobs := ℝ × ℝ

/-- Local regularity of a response to joint, independent variations.
Smoothness along each straight line alone would be insufficient. -/
structure Twice (H : Knobs → ℝ) : Prop where
  first : ∀ᶠ p in 𝓝 (0 : Knobs), DifferentiableAt ℝ H p
  second : DifferentiableAt ℝ (fderiv ℝ H) 0

def hessian (H : Knobs → ℝ) := fderiv ℝ (fderiv ℝ H) 0

/-- Compare the second derivative of an actual control sweep with the
second Fréchet derivative at zero. No Taylor coefficients are prescribed. -/
theorem radial {H : Knobs → ℝ} (h : Twice H)
    (scale : ∀ t : ℝ, ∀ w, H (t • w) = t^2 * H w) (w : Knobs) :
    hessian H w w = 2 * H w := by
  have line (t : ℝ) : HasDerivAt (fun u : ℝ => u • w) w t := by
    simpa using (hasDerivAt_id' t).smul_const w
  have near : ∀ᶠ t : ℝ in 𝓝 0, DifferentiableAt ℝ H (t • w) := by
    have a := (line 0).continuousAt.tendsto
    simp only [zero_smul] at a
    exact a.eventually h.first
  have along : (fun t : ℝ => fderiv ℝ H (t • w) w) =ᶠ[𝓝 0]
      fun t => 2 * t * H w := by
    filter_upwards [near] with t ht
    have r := ht.hasFDerivAt.comp_hasDerivAt t (line t)
    simp only [Function.comp_def, scale] at r
    apply r.unique
    simpa using ((hasDerivAt_id' t).fun_pow 2).mul_const (H w)
  have a := h.second.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line 0) (by simp)
  have b := a.clm_apply (hasDerivAt_const (0 : ℝ) w)
  simp only [Function.comp_apply, map_zero, add_zero] at b
  apply b.unique
  exact (show HasDerivAt (fun t : ℝ => 2 * t * H w) (2 * H w) 0 by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const (H w)).congr_of_eventuallyEq
      along

theorem test {H : Knobs → ℝ} (h : Twice H)
    (scale : ∀ t : ℝ, ∀ w, H (t • w) = t^2 * H w) (e f : Knobs) :
    H (e+f) + H (e-f) = 2 * (H e + H f) := by
  let A := hessian H
  have b : A (e+f) (e+f) + A (e-f) (e-f) = 2 * (A e e + A f f) := by
    rw [map_add A, map_sub A]
    change (A e (e+f) + A f (e+f)) + (A e (e-f) - A f (e-f)) = _
    simp only [map_add, map_sub]
    ring
  simp only [A, radial h scale] at b
  linarith

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {Q : V → ℝ}

def mix (Q : V → ℝ) (x y : V) (p : Knobs) : ℝ := Q (p.1 • x + p.2 • y)

structure Response (Q : V → ℝ) : Prop where
  scale : ∀ t : ℝ, ∀ x, Q (t • x) = t^2 * Q x
  regular : ∀ x y, Twice (mix Q x y)

theorem mixed_scale (h : Response Q) (x y : V) :
    ∀ t : ℝ, ∀ z, mix Q x y (t • z) = t^2 * mix Q x y z := by
  intro t z
  simp only [mix, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← smul_smul,
    ← smul_add, h.scale]

theorem parallelogram (h : Response Q) (x y : V) :
    Q (x + y) + Q (x - y) = 2 * (Q x + Q y) := by
  simpa [mix, sub_eq_add_neg] using
    test (h.regular x y) (mixed_scale h x y) (1,0) (0,1)

/-- Continuity of mixed scans follows from the actual Hessian. -/
theorem line (h : Response Q) (x y : V) : Continuous (fun t : ℝ => Q (t • x + y)) := by
  let A := hessian (mix Q x y)
  have e : (fun t : ℝ => Q (t • x + y)) = fun t => A (t,1) (t,1) / 2 := by
    funext t
    simp [A, radial (h.regular x y) (mixed_scale h x y), mix]
  rw [e]
  have p : Continuous (fun t : ℝ => (t, (1 : ℝ))) := continuous_id.prodMk continuous_const
  exact ((A.continuous.comp p).clm_apply p).div_const _

theorem survey (h : Response Q) (positive : ∀ x, x ≠ 0 → 0 < Q x) :
    EchoForm.Survey Q :=
  ⟨positive, line h, parallelogram h⟩

/-- On every ray the squared taxicab response is exactly a polynomial
in the control amplitude, yet the joint regularity test fails. -/
theorem rays_insufficient :
    let H : Knobs → ℝ := fun z => (|z.1| + |z.2|)^2
    (∀ t : ℝ, ∀ z, H (t • z) = t^2 * H z) ∧ ¬ Twice H := by
  intro H
  have scale : ∀ t : ℝ, ∀ z, H (t • z) = t^2 * H z := by
    intro t z
    simp only [H, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul,
      ← mul_add, mul_pow, sq_abs]
  refine ⟨scale, fun hh => ?_⟩
  have p := test hh scale (1,0) (0,1)
  norm_num [H] at p

end SmoothEcho
