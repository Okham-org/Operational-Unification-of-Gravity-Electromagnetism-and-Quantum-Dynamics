import Hydrostatic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
Reconstruction on a regular annulus, conditional on the static equations.
An inner mass is required. No absolute calibration of the lapse is required.
-/
noncomputable section
namespace StellarRates
open Set Real Hydrostatic

variable {N ρ p m : ℝ → ℝ} {a b : ℝ}

def enclosed (ρ : ℝ → ℝ) (a M x : ℝ) : ℝ :=
  M + ∫ r in a..x, 4*π*r^2*ρ r

def prediction (ρ p : ℝ → ℝ) (a M b : ℝ) : ℝ :=
  exp (∫ x in a..b, slope x (enclosed ρ a M x) (p x))

theorem accumulate (h : ∀ x ∈ uIcc a b, Sphere m N ρ p x)
    (hr : ContinuousOn ρ (uIcc a b)) : enclosed ρ a (m a) b = m b := by
  have d : ∀ x ∈ uIcc a b, HasDerivAt m (4*π*x^2*ρ x) x := by
    intro x hx
    rw [← mass (h x hx)]
    exact (h x hx).dm.hasDerivAt
  have c : ContinuousOn (fun x => 4*π*x^2*ρ x) (uIcc a b) :=
    (continuousOn_const.mul (continuousOn_id.pow 2)).mul hr
  unfold enclosed
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d c.intervalIntegrable]
  ring

theorem relative (h : ∀ x ∈ uIcc a b, Sphere m N ρ p x) :
    N b / N a = exp (∫ x in a..b, slope x (m x) (p x)) := by
  have cm : ContinuousOn m (uIcc a b) :=
    fun x hx => (h x hx).dm.continuousAt.continuousWithinAt
  have cp : ContinuousOn p (uIcc a b) :=
    fun x hx => (h x hx).dp.continuousAt.continuousWithinAt
  have c : ContinuousOn (fun x => slope x (m x) (p x)) (uIcc a b) := by
    unfold Hydrostatic.slope
    exact (cm.add ((continuousOn_const.mul (continuousOn_id.pow 3)).mul cp)).div
      (continuousOn_id.mul (continuousOn_id.sub (continuousOn_const.mul cm)))
      (fun x hx => (mul_pos (h x hx).positive (sub_pos.mpr (h x hx).outside)).ne')
  have d : ∀ x ∈ uIcc a b, HasDerivAt (fun y => log (N y)) (slope x (m x) (p x)) x := by
    intro x hx
    rw [← lapse (h x hx)]
    exact (h x hx).dn.hasDerivAt.log (h x hx).clock.ne'
  have ha := (h a left_mem_uIcc).clock
  have hb := (h b right_mem_uIcc).clock
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d c.intervalIntegrable,
      ← Real.log_div hb.ne' ha.ne', Real.exp_log (div_pos hb ha)]

theorem recover (h : ∀ x ∈ uIcc a b, Sphere m N ρ p x)
    (hr : ContinuousOn ρ (uIcc a b)) :
    N b / N a = prediction ρ p a (m a) b := by
  rw [relative h]
  apply congrArg Real.exp
  apply intervalIntegral.integral_congr
  intro x hx
  have s := uIcc_subset_uIcc_left hx
  have e := accumulate (fun y hy => h y (s hy)) (hr.mono s)
  dsimp only
  rw [e]

theorem unique {m' N' : ℝ → ℝ}
    (h : ∀ x ∈ uIcc a b, Sphere m N ρ p x)
    (k : ∀ x ∈ uIcc a b, Sphere m' N' ρ p x)
    (hr : ContinuousOn ρ (uIcc a b)) (inner : m a = m' a) :
    N b / N a = N' b / N' a := by
  rw [recover h hr, recover k hr, inner]

end StellarRates
