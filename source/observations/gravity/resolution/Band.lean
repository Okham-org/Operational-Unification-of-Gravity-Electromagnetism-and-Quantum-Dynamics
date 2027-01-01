import Waves
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! Exact affine-window readout, for the circular pair from Waves.
The screen frequency is nu, not the coordinate frequency w. -/
noncomputable section
namespace Band
open Waves Real Filter
open scoped Topology

theorem means {ν h : ℝ} (hn : 0 < ν) (hh : 0 < h) (a t : ℝ) :
    avg (x a ν) t h = 2*a*cos (ν*t+ν*h/2)*sinc (ν*h/2) ∧
    avg (y a ν) t h = a*sin (ν*t+ν*h/2)*sinc (ν*h/2) := by
  let m := ν*t+ν*h/2
  let q := ν*h/2
  have hp : ν*(t+h) = m+q := by unfold m q;ring
  have hm : ν*t = m-q := by unfold m q;ring
  have f : sin (ν*(t+h))-sin (ν*t) = 2*cos m*sin q := by
    rw [hp,hm,sin_add,sin_sub]
    ring
  have g : cos (ν*t)-cos (ν*(t+h)) = 2*sin m*sin q := by
    rw [hp,hm,cos_add,cos_sub]
    ring
  unfold avg x y
  rw [sinc_of_ne_zero (by positivity : ν*h/2 ≠ 0)]
  constructor
  · rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left Real.cos hn.ne',smul_eq_mul,integral_cos,f]
    unfold m q
    field_simp
  · rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left Real.sin hn.ne',smul_eq_mul,integral_sin,g]
    unfold m q
    field_simp

theorem response {ν h : ℝ} (hn : 0 < ν) (hh : 0 < h) (a t : ℝ) :
    defect a ν t h = 2*a^2*(1 - sinc (ν*h/2)^2) := by
  obtain ⟨f,g⟩ := means hn hh a t
  rw [defect, power_avg _ _ _ _ hh,f,g,Resolution.shear]
  linear_combination -2*a^2*sinc (ν*h/2)^2 * sin_sq_add_cos_sq (ν*t+ν*h/2)

theorem finite_band {ν h t : ℕ → ℝ} {z : ℝ} (a : ℝ)
    (hn : ∀ n, 0 < ν n) (hh : ∀ n, 0 < h n)
    (cycles : Tendsto (fun n => ν n*h n/2) atTop (𝓝 z)) :
    Tendsto (fun n => defect a (ν n) (t n) (h n)) atTop (𝓝 (2*a^2*(1-sinc z^2))) := by
  have g := ((continuous_sinc.tendsto z).comp cycles).pow 2
  refine ((g.const_sub 1).const_mul (2*a^2)).congr' (Eventually.of_forall fun n => ?_)
  exact (response (hn n) (hh n) a (t n)).symm

theorem resolved {ν h t : ℕ → ℝ} (a : ℝ) (hn : ∀ n, 0 < ν n) (hh : ∀ n, 0 < h n)
    (cycles : Tendsto (fun n => ν n*h n) atTop (𝓝 0)) :
    Tendsto (fun n => defect a (ν n) (t n) (h n)) atTop (𝓝 0) := by
  have g := finite_band (t:=t) a hn hh (cycles.div_const 2)
  simpa only [zero_div,sinc_zero,one_pow,sub_self,mul_zero] using g

theorem full_cycle {ν h : ℝ} (hn : 0 < ν) (hh : 0 < h) (a t : ℝ)
    (c : ν*h=2*π) : defect a ν t h = 2*a^2 := by
  rw [response hn hh,c,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    sinc_of_ne_zero pi_ne_zero,sin_pi]
  ring

end Band
