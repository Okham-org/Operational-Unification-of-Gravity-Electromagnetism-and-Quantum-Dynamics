import Rigidity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! W=N². The unknown exponent on W is s>0. The orbit condition comes
from an independently located stationary point of W/r². Deducing the
orbit from Schwarzschild first would turn this into a consistency check. -/
noncomputable section
namespace PowerSelection
open Real Set Filter
open scoped Topology

theorem exp_root {s : ℝ} (pos : 0 < s) (h : (2:ℝ)^s = 1+s) : s = 1 := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)] at h
  have t := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have e := Real.exp_log (by norm_num : (0:ℝ) < 2)
  rcases lt_trichotomy s 1 with a|a|a
  · have hs : Real.log 2*s < Real.log 2 := by nlinarith
    have H := strictConvexOn_exp.slope_strict_mono_adjacent (mem_univ _) (mem_univ _)
      (mul_pos t pos) hs
    rw [h,e,Real.exp_zero, sub_zero, div_lt_div_iff₀ (mul_pos t pos) (sub_pos.mpr hs)] at H
    linarith
  · exact a
  · have hs : Real.log 2 < Real.log 2*s := by nlinarith
    have H := strictConvexOn_exp.slope_strict_mono_adjacent (mem_univ _) (mem_univ _) t hs
    rw [h,e,Real.exp_zero, sub_zero, div_lt_div_iff₀ t (sub_pos.mpr hs)] at H
    linarith

variable {W : ℝ → ℝ} {a s R : ℝ}

theorem orbit_condition (ha : 0 < a) (d : DifferentiableAt ℝ W a)
    (orbit : deriv (fun r => W r/r^2) a = 0) : a*deriv W a = 2*W a := by
  have H := (d.hasDerivAt.fun_div ((hasDerivAt_id' a).fun_pow 2) (pow_ne_zero 2 ha.ne')).deriv
  rw [orbit] at H
  dsimp at H
  field_simp at H
  linarith

/-- Among all positive powers that could obey the shell rule, the ratio
and the orbit together select W itself, without assuming B=W. -/
theorem power (hR : 0 ≤ R) (ha : R < a) (hs : 0 < s)
    (shell : Shell.Exterior R (fun t => W t ^ s))
    (hw : 0 < W a) (d : DifferentiableAt ℝ W a)
    (orbit : deriv (fun r => W r/r^2) a = 0) (scan : 2*W a = W (2*a)) :
    s = 1 := by
  have ap := hR.trans_lt ha
  have rate := orbit_condition ap d orbit
  obtain ⟨A,B,h⟩ := (Shell.classification hR).mp shell
  have near : (fun t => W t ^ s) =ᶠ[𝓝 a] (fun t => A+B/t) :=
    Filter.eventually_of_mem (lt_mem_nhds ha) fun t ht => h t ht
  have rhs := ((hasDerivAt_const a B).fun_div (hasDerivAt_id' a) ap.ne').const_add A
  have e := ((d.hasDerivAt.rpow_const (p:=s) (Or.inl hw.ne')).unique
    (rhs.congr_of_eventuallyEq near))
  rw [Real.rpow_sub_one hw.ne'] at e
  have w : 0 < W a ^ s := Real.rpow_pos_of_pos hw _
  have coef : B/a = -2*s*W a^s := by
    field_simp at e ⊢
    apply mul_left_cancel₀ hw.ne'
    linear_combination e - a*s*W a^s*rate
  have e1 : W a ^ s = A+B/a := h a ha
  have e2 : W (2*a) ^ s = A+B/(2*a) := h (2*a) (by linarith)
  rw [← scan,Real.mul_rpow (by norm_num) hw.le] at e2
  rw [show B/(2*a) = B/a/2 by ring,coef] at e2
  rw [coef] at e1
  apply exp_root hs
  apply mul_right_cancel₀ w.ne'
  linarith

/-- Combined selection on a connected ray. m is defined by a=3m with
a the independently identified orbit radius. Only the orbit and the clock
ratio determine the power. The energy conditions then determine B. -/
theorem rigidity {m : ℝ} {L : ℝ → ℝ} (hm : 0 < m) (hs : 0 < s)
    (shell : Shell.Exterior (2*m) (fun t => W t ^ s))
    (hw : 0 < W (3*m)) (d : DifferentiableAt ℝ W (3*m))
    (orbit : deriv (fun r => W r/r^2) (3*m) = 0)
    (scan : 2*W (3*m) = W (6*m)) (normW : Tendsto W atTop (𝓝 1))
    (reg : ∀ r > 2*m, DifferentiableAt ℝ L r) (norm : Tendsto L atTop (𝓝 1))
    (rad : ∀ r > 2*m, Rigidity.radial r (W r) (deriv W r) (L r) (deriv L r) ≥ 0)
    (ang : ∀ r > 2*m, r ≤ 3*m →
      Rigidity.tangential r (W r) (deriv W r) (deriv (deriv W) r) (L r) (deriv L r) ≥ 0) :
    s = 1 ∧ ∀ r > 2*m, W r = Rigidity.base m r ∧ W r * L r = Rigidity.base m r := by
  have one := power (by positivity) (by linarith : 2*m < 3*m) hs shell hw d orbit
    (by rw [show 2*(3*m) = 6*m by ring,scan])
  have rule : Shell.Exterior (2*m) W := by simpa [one] using shell
  exact ⟨one,Rigidity.exterior hm rule normW scan reg norm rad ang⟩
end PowerSelection
