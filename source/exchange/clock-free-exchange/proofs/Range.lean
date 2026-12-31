import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Here x is horizontal distance and z is downward displacement.
Kx is constant horizontal kinetic energy and w is constant weight.
The spatial slope law is an input. Only order in x is needed.
The endpoint argument squares the mean-value identity, so it requires
no separate sign hypothesis on the derivative and no derivative at zero.
-/
noncomputable section
namespace FlightRange
open Set

variable {Kx w D H h Krot : ℝ} {z : ℝ → ℝ}

/-- The square-root change of variable is valid throughout the open interval. -/
theorem root_slope {x : ℝ} (hz : 0 < z x) (hd : DifferentiableAt ℝ z x)
    (hl : Kx * (deriv z x)^2 = w * z x) :
    4*Kx * (deriv (fun u => Real.sqrt (z u)) x)^2 = w := by
  rw [deriv_sqrt hd hz.ne', div_pow, mul_pow, Real.sq_sqrt hz.le]
  field_simp
  nlinarith

/-- No need to assume z(D) > 0 or a derivative at either endpoint. -/
theorem endpoint (hK : 0 < Kx) (hw : 0 < w) (hD : 0 < D)
    (h0 : z 0 = 0) (hc : ContinuousOn z (Icc 0 D))
    (hd : DifferentiableOn ℝ z (Ioo 0 D))
    (hp : ∀ x ∈ Ioo 0 D, 0 < z x)
    (hl : ∀ x ∈ Ioo 0 D, Kx * (deriv z x)^2 = w * z x) :
    4*Kx*z D = w*D^2 := by
  have diff (x) (hx : x ∈ Ioo 0 D) : DifferentiableAt ℝ z x :=
    (hd x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)
  have hs : DifferentiableOn ℝ (fun x => Real.sqrt (z x)) (Ioo 0 D) := by
    intro x hx
    exact ((diff x hx).hasDerivAt.sqrt (hp x hx).ne').differentiableAt.differentiableWithinAt
  obtain ⟨x, hx, hmv⟩ := exists_deriv_eq_slope _ hD hc.sqrt hs
  have e := root_slope (hp x hx) (diff x hx) (hl x hx)
  rw [hmv, h0, Real.sqrt_zero, sub_zero, sub_zero, div_pow, ← mul_div_assoc,
      div_eq_iff (pow_ne_zero 2 hD.ne')] at e
  have he : 0 < (Real.sqrt (z D))^2 := by
    have Hpos : 0 < 4*Kx * (Real.sqrt (z D))^2 := e.symm ▸ mul_pos hw (pow_pos hD 2)
    exact pos_of_mul_pos_right Hpos (mul_nonneg (by norm_num) hK.le)
  have hz : 0 < z D := by
    by_contra! h
    rw [Real.sqrt_eq_zero_of_nonpos h] at he
    norm_num at he
  rwa [Real.sq_sqrt hz.le] at e

/-- Every shorter spatial interval has the same law, including its endpoint. -/
theorem profile (hK : 0 < Kx) (hw : 0 < w)
    (h0 : z 0 = 0) (hc : ContinuousOn z (Icc 0 D))
    (hd : DifferentiableOn ℝ z (Ioo 0 D))
    (hp : ∀ x ∈ Ioo 0 D, 0 < z x)
    (hl : ∀ x ∈ Ioo 0 D, Kx * (deriv z x)^2 = w * z x) :
    ∀ x ∈ Icc 0 D, 4*Kx*z x = w*x^2 := by
  rintro x ⟨hx, hxD⟩
  rcases hx.eq_or_lt with h | h
  · rw [← h, h0]
    ring
  have sub : Ioo (0 : ℝ) x ⊆ Ioo 0 D := fun _ hy => ⟨hy.1, hy.2.trans_le hxD⟩
  exact endpoint hK hw h h0 (hc.mono fun _ hy => ⟨hy.1, hy.2.trans hxD⟩)
    (hd.mono sub) (fun u hu => hp u (sub hu)) (fun u hu => hl u (sub hu))

/-- The factor 2/5 is the separate rotational calibration of the launcher. -/
theorem eliminate (hw : 0 < w) (flight : 4*Kx*h = w*D^2)
    (balance : Kx + Krot = w*H) (rotation : Krot = (2/5)*Kx) :
    7*D^2 = 20*H*h := by
  have ek : 7*Kx = 5*w*H := by linarith
  apply mul_left_cancel₀ hw.ne'
  calc
    w*(7*D^2) = 7*(w*D^2) := by ring
    _ = 4*(7*Kx)*h := by rw [← flight]; ring
    _ = w*(20*H*h) := by rw [ek]; ring

theorem rolling (hK : 0 < Kx) (hw : 0 < w) (hD : 0 < D)
    (h0 : z 0 = 0) (hc : ContinuousOn z (Icc 0 D))
    (hd : DifferentiableOn ℝ z (Ioo 0 D))
    (hp : ∀ x ∈ Ioo 0 D, 0 < z x)
    (hl : ∀ x ∈ Ioo 0 D, Kx * (deriv z x)^2 = w * z x)
    (balance : Kx + Krot = w*H) (rotation : Krot = (2/5)*Kx) :
    7*D^2 = 20*H*z D :=
  eliminate hw (endpoint hK hw hD h0 hc hd hp hl) balance rotation

/-- The zero branch satisfies the spatial equation without producing a fall. -/
theorem zero_branch (Kx : ℝ) (hw : 0 < w) (hD : 0 < D) :
    ∃ f : ℝ → ℝ, f 0 = 0 ∧ ContinuousOn f (Icc 0 D) ∧
      DifferentiableOn ℝ f (Ioo 0 D) ∧
      (∀ x ∈ Ioo 0 D, Kx * (deriv f x)^2 = w * f x) ∧ 4*Kx*f D ≠ w*D^2 := by
  refine ⟨fun _ => 0, rfl, continuousOn_const, differentiableOn_const _, ?_, ?_⟩
  · intro x _
    simp
  · simpa only [mul_zero] using (mul_pos hw (pow_pos hD 2)).ne

/-- A stronger control with a positive final displacement and a delayed start. -/
def late (x : ℝ) : ℝ := (max (x-1) 0)^2

theorem late_derivative (x : ℝ) : HasDerivAt late (2 * max (x-1) 0) x := by
  have left : ∀ u ∈ Iic (1 : ℝ), late u = 0 := by
    intro u hu
    simp [late, max_eq_right (sub_nonpos.mpr (mem_Iic.mp hu))]
  have right : ∀ u ∈ Ici (1 : ℝ), late u = (u-1)^2 := by
    intro u hu
    simp [late, max_eq_left (sub_nonneg.mpr (mem_Ici.mp hu))]
  have slope : HasDerivAt (fun u : ℝ => (u-1)^2) (2 * (x-1)) x := by
    simpa [Pi.pow_def] using ((hasDerivAt_id x).sub_const 1).pow 2
  rcases lt_trichotomy x 1 with hx | hx | hx
  · rw [max_eq_right (sub_nonpos.mpr hx.le), mul_zero]
    exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iic_mem_nhds hx) left)
  · subst x
    have l : HasDerivWithinAt late 0 (Iic 1) 1 :=
      (hasDerivAt_const (1:ℝ) (0:ℝ)).hasDerivWithinAt.congr left (left 1 (mem_Iic.mpr le_rfl))
    rw [sub_self, mul_zero] at slope
    have r : HasDerivWithinAt late 0 (Ici 1) 1 :=
      slope.hasDerivWithinAt.congr right (right 1 (mem_Ici.mpr le_rfl))
    simpa [Iic_union_Ici] using l.union r
  · rw [max_eq_left (sub_nonneg.mpr hx.le)]
    exact slope.congr_of_eventuallyEq (Filter.eventually_of_mem (Ici_mem_nhds hx) right)

/-- Kx = 1, w = 4, D = 2, Krot = 2/5, H = 7/20. Both launcher balances
hold but the range prediction fails even though the final drop is positive. -/
theorem delayed_branch :
    late 0 = 0 ∧ ContinuousOn late (Icc 0 2) ∧ DifferentiableOn ℝ late (Ioo 0 2) ∧
    (∀ x : ℝ, 0 ≤ late x ∧ 0 ≤ deriv late x ∧ (deriv late x)^2 = 4 * late x) ∧
    late 2 = 1 ∧ (1:ℝ) + 2/5 = 4 * (7/20) ∧
    4*1*late 2 ≠ 4*2^2 ∧ 7*2^2 ≠ 20*(7/20)*late 2 := by
  have hd : Differentiable ℝ late := fun x => (late_derivative x).differentiableAt
  refine ⟨?_, hd.continuous.continuousOn, hd.differentiableOn, ?_, ?_⟩
  · norm_num [late, max_def]
  · intro x
    rw [(late_derivative x).deriv]
    exact ⟨sq_nonneg _, mul_nonneg (by norm_num) (le_max_right _ _), by unfold late; ring⟩
  · norm_num [late, max_def]

end FlightRange
