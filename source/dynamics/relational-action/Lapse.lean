import Conformal

/-!
The conformal lapse B carries no time derivative. For every time interval
vary the same scalar B = 1 + ε throughout that interval. Stationarity on
all intervals is stronger than stationarity on a single fixed interval.
-/
noncomputable section
namespace Lapse
open Mechanics

def intervals (C D F : ℝ → ℝ) (d : ℝ × ℝ) (e : ℝ) : ℝ :=
  ∫ t in d.1..d.2, C t / (1 + e) + D t * (1 + e) + F t

theorem interval_deriv (C D F : ℝ → ℝ)
    (hc : Continuous C) (hd : Continuous D) (hf : Continuous F) (d : ℝ × ℝ) :
    HasDerivAt (intervals C D F d) (∫ t in d.1..d.2, D t - C t) 0 := by
  have split : intervals C D F d = fun e =>
      (∫ t in d.1..d.2, C t) / (1 + e) + (∫ t in d.1..d.2, D t) * (1 + e) +
      (∫ t in d.1..d.2, F t) := by
    funext e
    unfold intervals
    have hc' : Continuous (fun t => C t / (1 + e)) := hc.div_const _
    have hd' : Continuous (fun t => D t * (1 + e)) := hd.mul continuous_const
    have hcd : Continuous (fun t => C t / (1 + e) + D t * (1 + e)) := hc'.add hd'
    rw [intervalIntegral.integral_add (hcd.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
    rw [intervalIntegral.integral_add (hc'.intervalIntegrable _ _) (hd'.intervalIntegrable _ _),
      intervalIntegral.integral_div, intervalIntegral.integral_mul_const]
  rw [split, intervalIntegral.integral_sub (hd.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have he := (hasDerivAt_id' (0 : ℝ)).const_add 1
  have e := (((hasDerivAt_const (0 : ℝ) (∫ t in d.1..d.2, C t)).fun_div he
    (by norm_num)).fun_add (he.const_mul (∫ t in d.1..d.2, D t))).add_const
      (∫ t in d.1..d.2, F t)
  convert e using 1
  ring

theorem interval_iff (C D F : ℝ → ℝ)
    (hc : Continuous C) (hd : Continuous D) (hf : Continuous F) :
    ActionCore.Stationary (intervals C D F) ↔ ∀ t, D t - C t = 0 := by
  rw [ActionCore.stationary_iff (interval_deriv C D F hc hd hf)]
  constructor
  · intro h t
    have hz : (fun b => ∫ s in (0 : ℝ)..b, D s - C s) = fun _ => 0 :=
      funext (fun b => h (0, b))
    have cont : Continuous (fun s => D s - C s) := hd.sub hc
    have deriv := intervalIntegral.integral_hasDerivAt_right
      (cont.intervalIntegrable (0 : ℝ) t)
      (cont.stronglyMeasurableAtFilter _ _) cont.continuousAt
    rw [hz] at deriv
    exact deriv.unique (hasDerivAt_const t (0 : ℝ))
  · intro h d
    simp [h]

variable (Λ κ k : ℝ) (a A : Curve) (u j z : ℝ → ℝ)

def path (d : ℝ × ℝ) (e : ℝ) : ℝ :=
  ∫ t in d.1..d.2, Conformal.density Λ κ k (a.x t) (a.v t) (A.x t) (A.v t)
    (1 + e) (u t) (j t) (z t)

/-- The integrated lapse equation is the pointwise conformal constraint. -/
theorem stationary_iff (cu : Continuous u) (cj : Continuous j) (cz : Continuous z) :
    ActionCore.Stationary (path Λ κ k a A u j z) ↔
      ∀ t, 3 * (a.v t)^2 - Λ * (a.x t)^4 -
        κ * ((A.v t)^2 / 2 + k^2 * (A.x t)^2 / 2 + a.x t * (u t + A.x t * j t)) = 0 := by
  let C := fun t => -3 * (a.v t)^2 + κ * (A.v t)^2 / 2
  let D := fun t => -Λ * (a.x t)^4 - κ * (k^2 * (A.x t)^2 / 2 + a.x t * (u t + A.x t * j t))
  let F := fun t => κ * z t
  have cC : Continuous C := by
    have := a.cv
    have := A.cv
    unfold C
    fun_prop
  have cD : Continuous D := by
    have := cx a
    have := cx A
    unfold D
    fun_prop
  have cF : Continuous F := continuous_const.mul cz
  have split : path Λ κ k a A u j z = intervals C D F := by
    funext d e
    apply intervalIntegral.integral_congr
    intro t _
    simp only [Conformal.density, C, D, F, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [split, interval_iff C D F cC cD cF]
  refine forall_congr' fun t => ?_
  unfold D C
  constructor <;> intro h <;> linarith only [h]

end Lapse

