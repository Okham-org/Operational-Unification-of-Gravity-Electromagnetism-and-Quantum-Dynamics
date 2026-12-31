import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Distinct routes to the factor E times N

No clock profile is assumed at the start. The three roles of energy are
(i) a local amount, (ii) an amount evaluated by a common reference,
(iii) the coefficient in the first variation with respect to a field.
Only the matter term of the energy is varied here. The field term is separate.
-/
namespace ConjugateStudy
noncomputable section
open Real

/-- A tick label can change by N times the base label. Invariance of a
phase or action increment under the two descriptions is an extra input.
This argument applies to the conjugate coefficient per label, not to
a count of particles and not to a power. -/
theorem conjugate_factor {e r n x y : ℝ} (step : x ≠ 0) (tick : y = n*x) :
    r*x = e*y ↔ r = e*n := by
  rw [tick, ← mul_assoc]
  exact ⟨fun h => mul_right_cancel₀ step h, fun h => by rw [h]⟩

/-- Work relative to the zero-load value. Signed loads are used for
the derivative. Marginal conversion to base energy is a separate
physical condition at every fixed field label. -/
structure Cost (N : ℝ → ℝ) (W : ℝ → ℝ → ℝ) : Prop where
  empty : ∀ u, W u 0 = 0
  marginal : ∀ u e, HasDerivAt (W u) (N u - 1) e

variable {N : ℝ → ℝ} {W : ℝ → ℝ → ℝ}

theorem cost_formula (p : Cost N W) (u e : ℝ) :
    W u e = e * (N u - 1) := by
  have d (z : ℝ) : HasDerivAt (fun x => W u x - x*(N u - 1)) 0 z := by
    simpa using! (p.marginal u z).sub ((hasDerivAt_id' z).mul_const (N u - 1))
  have h := is_const_of_deriv_eq_zero (fun z => (d z).differentiableAt)
    (fun z => (d z).deriv) e 0
  simpa [p.empty, sub_eq_zero] using h

theorem base_total (p : Cost N W) (u e : ℝ) : e + W u e = e * N u := by
  rw [cost_formula p]
  ring

theorem active (p : Cost N W) {u : ℝ} (h : DifferentiableAt ℝ N u) (e : ℝ) :
    HasDerivAt (fun x => W x e) (e * deriv N u) u := by
  have eq : (fun x => W x e) = fun x => e * (N x - 1) :=
    funext fun x => cost_formula p x e
  rw [eq]
  exact (h.hasDerivAt.sub_const 1).const_mul e

theorem local_criterion (p : Cost N W) {u e : ℝ}
    (h : DifferentiableAt ℝ N u) (hne : e ≠ 0) :
    deriv (fun x => W x e) u = e + W u e ↔ deriv N u = N u := by
  rw [(active p h e).deriv, base_total p]
  exact ⟨mul_left_cancel₀ hne, fun h => by rw [h]⟩

/-- The factor for the derivative is the logarithmic slope of N.
A unit change of the field coordinate is an additional calibration. -/
theorem log_slope (p : Cost N W) {u : ℝ} (pos : 0 < N u)
    (h : DifferentiableAt ℝ N u) (e : ℝ) :
    deriv (fun x => W x e) u =
      (e + W u e) * deriv (fun x => log (N x)) u := by
  rw [(active p h e).deriv, base_total p, (h.hasDerivAt.log pos.ne').deriv]
  field_simp

/-- Equal field increments give equal ratios, independently of the
starting point. Differentiation at the origin propagates its slope.
This implication uses no exponential function. -/
theorem translate_derivative {k : ℝ}
    (translation : ∀ u h, N (u+h) = N u * N h)
    (cal : HasDerivAt N k 0) (u : ℝ) : HasDerivAt N (N u * k) u := by
  have eq : N = fun x => N u * N (x-u) := by
    funext x
    rw [← translation, add_sub_cancel]
  have p := (hasDerivAt_id' u).sub_const u
  have h : HasDerivAt N k (u-u) := by simpa
  have q := (h.comp (h := fun y : ℝ => y-u) u p).const_mul (N u)
  rw [show (fun x => N u * (N ∘ (fun y => y-u)) x) = N from eq.symm] at q
  simpa using q

/-- A direct deduction from composition and calibration, without
specifying or solving for a clock profile. -/
theorem source_from_increments (p : Cost N W)
    (translation : ∀ u h, N (u+h) = N u * N h)
    (cal : HasDerivAt N 1 0) (u e : ℝ) :
    HasDerivAt (fun x => W x e) (e * N u) u := by
  have h := translate_derivative translation cal u
  simpa only [h.deriv, mul_one] using active p h.differentiableAt e

/-- Conversely, asking for the same nonzero load to source its full
converted energy at every label determines the calibrated clock profile. -/
theorem forced_profile (p : Cost N W) (anchor : N 0 = 1)
    (smooth : Differentiable ℝ N) {e : ℝ} (ne : e ≠ 0)
    (same : ∀ u, deriv (fun x => W x e) u = e + W u e) (u : ℝ) :
    N u = exp u := by
  have ode (x : ℝ) := (local_criterion p (smooth x) ne).mp (same x)
  have d (x : ℝ) : HasDerivAt (fun t => N t / exp t) 0 x := by
    have r := (smooth x).hasDerivAt.fun_div (hasDerivAt_exp x) (exp_pos x).ne'
    rw [ode x] at r
    convert r using 1
    ring
  have a := is_const_of_deriv_eq_zero (fun z => (d z).differentiableAt)
    (fun z => (d z).deriv) u 0
  simp only [anchor, exp_zero, div_one] at a
  exact (div_eq_one_iff_eq (exp_pos u).ne').mp a

theorem source_iff_translation (p : Cost N W)
    (anchor : N 0 = 1) (smooth : Differentiable ℝ N) (cal : HasDerivAt N 1 0)
    {e : ℝ} (ne : e ≠ 0) :
    (∀ u, deriv (fun x => W x e) u = e + W u e) ↔
      ∀ u h, N (u+h) = N u * N h := by
  constructor
  · intro same u h
    simp only [forced_profile p anchor smooth ne same, exp_add]
  · intro law u
    rw [(source_from_increments p law cal u e).deriv, base_total p]

end
end ConjugateStudy
