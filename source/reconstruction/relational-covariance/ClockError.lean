import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination

/-!
Finite changes in the complex clock amplitude with phase held fixed.
The input lapse N, common duration T and frequencies are supplied data.
No linearization of the exponential is used in the error bounds.
-/
noncomputable section
namespace ClockError
open Set

def F (a ω φ t : ℝ) : ℂ :=
  Complex.exp (↑(φ - a*t) * Complex.I) * (1 + Complex.exp (↑(-ω*t) * Complex.I)) / 2

def factor (a ω : ℝ) : ℝ := (|a| + |a+ω|)/2

theorem factor_nonneg (a ω : ℝ) : 0 ≤ factor a ω :=
  div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)

def wave (a φ t : ℝ) : ℂ := Complex.exp (↑(φ - a*t) * Complex.I)

theorem split_wave (a ω φ t : ℝ) :
    F a ω φ t = (wave a φ t + wave (a+ω) φ t)/2 := by
  unfold F wave
  rw [mul_add, mul_one, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  rw [show φ - a*t + -ω*t = φ - (a+ω)*t by ring]

theorem wave_bound (a φ t u : ℝ) :
    ‖wave a φ t - wave a φ u‖ ≤ |a| * |t-u| := by
  have eq : wave a φ t - wave a φ u =
      wave a φ u * (Complex.exp (Complex.I * ↑(a*(u-t))) - 1) := by
    unfold wave
    rw [mul_sub, mul_one, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [eq, norm_mul, wave, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_sub_comm u t]

theorem finite_error (a ω φ t u : ℝ) :
    ‖F a ω φ t - F a ω φ u‖ ≤ factor a ω * |t-u| := by
  rw [split_wave, split_wave, ← sub_div, add_sub_add_comm, norm_div, Complex.norm_ofNat]
  apply le_trans (div_le_div_of_nonneg_right ((norm_add_le _ _).trans
    (add_le_add (wave_bound a φ t u) (wave_bound (a+ω) φ t u))) (by norm_num))
  exact le_of_eq (by unfold factor; ring)

/-- For fixed h this interpolates between the linear prediction at 0 and
the true value at h. Its derivative only involves the second derivative. -/
def tangent (N d : ℝ → ℝ) (h x : ℝ) : ℝ := N x + (h-x)*d x

variable {N d dd : ℝ → ℝ} {M h : ℝ}

theorem tangent_derivative {x : ℝ} (h : ℝ) (h₁ : HasDerivAt N (d x) x)
    (h₂ : HasDerivAt d (dd x) x) :
    HasDerivAt (tangent N d h) ((h-x)*dd x) x := by
  have H := h₁.fun_add (((hasDerivAt_id' x).const_sub h).fun_mul h₂)
  rw [show d x + (-1 * d x + (h-x)*dd x) = (h-x)*dd x by ring] at H
  exact H

theorem tangent_continuous (h₁ : ∀ x ∈ Icc 0 h, HasDerivAt N (d x) x)
    (hc : ContinuousOn d (Icc 0 h)) : ContinuousOn (tangent N d h) (Icc 0 h) := by
  have n : ContinuousOn N (Icc 0 h) := fun x hx => (h₁ x hx).continuousAt.continuousWithinAt
  exact n.add ((continuousOn_const.sub continuousOn_id).mul hc)

/-- The weighted integral is the exact remainder whenever it is integrable. -/
theorem integral_remainder (hh : 0 ≤ h) (h₁ : ∀ x ∈ Icc 0 h, HasDerivAt N (d x) x)
    (hc : ContinuousOn d (Icc 0 h)) (h₂ : ∀ x ∈ Ioo 0 h, HasDerivAt d (dd x) x)
    (hi : IntervalIntegrable (fun x => (h-x)*dd x) MeasureTheory.volume 0 h) :
    N h - N 0 - d 0 * h = ∫ x in (0:ℝ)..h, (h-x)*dd x := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh (tangent_continuous h₁ hc)
    (fun x hx => tangent_derivative h (h₁ x (Ioo_subset_Icc_self hx)) (h₂ x hx)) hi]
  unfold tangent
  ring

/-- This form needs no integrability assumption on the second derivative. -/
theorem point_remainder (hh : 0 < h) (h₁ : ∀ x ∈ Icc 0 h, HasDerivAt N (d x) x)
    (hc : ContinuousOn d (Icc 0 h)) (h₂ : ∀ x ∈ Ioo 0 h, HasDerivAt d (dd x) x) :
    ∃ x ∈ Ioo 0 h, N h - N 0 - d 0 * h = dd x * h^2/2 := by
  let g : ℝ → ℝ := fun x => (h-x)^2 / (-2)
  have gd (x : ℝ) : HasDerivAt g (h-x) x := by
    have H := ((((hasDerivAt_id' x).const_sub h).fun_pow 2).div_const (-2))
    unfold g
    convert H using 1
    norm_num
  obtain ⟨x,hx,e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (tangent N d h)
    (fun x => (h-x)*dd x) hh (tangent_continuous h₁ hc)
    (fun x hx => tangent_derivative h (h₁ x (Ioo_subset_Icc_self hx)) (h₂ x hx))
    g (fun x => h-x) (fun x _ => (gd x).continuousAt.continuousWithinAt) (fun x _ => gd x)
  refine ⟨x,hx,?_⟩
  apply mul_right_cancel₀ (sub_ne_zero.mpr hx.2.ne')
  unfold tangent g at e
  linear_combination -e

theorem quadratic_remainder (hh : 0 ≤ h) (h₁ : ∀ x ∈ Icc 0 h, HasDerivAt N (d x) x)
    (hc : ContinuousOn d (Icc 0 h)) (h₂ : ∀ x ∈ Ioo 0 h, HasDerivAt d (dd x) x)
    (bound : ∀ x ∈ Ioo 0 h, |dd x| ≤ M) :
    |N h - N 0 - d 0 * h| ≤ M * h^2/2 := by
  rcases hh.eq_or_lt with rfl | pos
  · simp
  obtain ⟨x,hx,e⟩ := point_remainder pos h₁ hc h₂
  rw [e, abs_div, abs_mul, abs_of_nonneg (sq_nonneg h), abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (bound x hx) (sq_nonneg h))
    (by norm_num)

theorem lapse_bound (a ω φ T : ℝ) (hh : 0 ≤ h)
    (h₁ : ∀ x ∈ Icc 0 h, HasDerivAt N (d x) x)
    (hc : ContinuousOn d (Icc 0 h)) (h₂ : ∀ x ∈ Ioo 0 h, HasDerivAt d (dd x) x)
    (bound : ∀ x ∈ Ioo 0 h, |dd x| ≤ M) :
    ‖F a ω φ (T * (N h - N 0)) - F a ω φ (T * d 0 * h)‖ ≤
      factor a ω * |T| * M * h^2/2 := by
  apply (finite_error a ω φ _ _).trans
  rw [mul_assoc T (d 0) h, ← mul_sub, abs_mul, ← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (quadratic_remainder hh h₁ hc h₂ bound)
    (mul_nonneg (factor_nonneg _ _) (abs_nonneg _)))
  exact le_of_eq (by ring)

theorem integral_error (a ω φ T : ℝ) (hh : 0 ≤ h)
    (h₁ : ∀ x ∈ Icc 0 h, HasDerivAt N (d x) x)
    (hc : ContinuousOn d (Icc 0 h)) (h₂ : ∀ x ∈ Ioo 0 h, HasDerivAt d (dd x) x)
    (hi : IntervalIntegrable (fun x => (h-x)*dd x) MeasureTheory.volume 0 h) :
    ‖F a ω φ (T * (N h - N 0)) - F a ω φ (T * d 0 * h)‖ ≤
      factor a ω * |T| * |∫ x in (0:ℝ)..h, (h-x)*dd x| := by
  apply (finite_error a ω φ _ _).trans
  rw [mul_assoc T (d 0) h, ← mul_sub, abs_mul, ← mul_assoc, integral_remainder hh h₁ hc h₂ hi]

/-- Convenience form using the actual first and second derivatives of N. -/
theorem finite_lapse_error (a ω φ T : ℝ) (hh : 0 ≤ h)
    (h₁ : ∀ x ∈ Icc 0 h, DifferentiableAt ℝ N x)
    (h₂ : ∀ x ∈ Icc 0 h, DifferentiableAt ℝ (deriv N) x)
    (bound : ∀ x ∈ Icc 0 h, |deriv (deriv N) x| ≤ M) :
    ‖F a ω φ (T * (N h - N 0)) - F a ω φ (T * deriv N 0 * h)‖ ≤
      factor a ω * |T| * M * h^2/2 :=
  lapse_bound a ω φ T hh (fun x hx => (h₁ x hx).hasDerivAt)
    (fun x hx => (h₂ x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h₂ x (Ioo_subset_Icc_self hx)).hasDerivAt)
    (fun x hx => bound x (Ioo_subset_Icc_self hx))

end ClockError
