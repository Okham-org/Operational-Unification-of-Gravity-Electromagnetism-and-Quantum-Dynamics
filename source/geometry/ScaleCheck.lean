import Propagator

/-! A scale prediction that does not require fitting the nonzero coefficient. -/
namespace ScaleCheck
open OrderLimit Propagator Filter Topology

theorem rescale {P : ℝ → ℝ} {J r : ℝ} (hr : 0 < r)
    (law : Tendsto (fun t => P t / t^6) R (𝓝 J)) (hne : J ≠ 0) :
    Tendsto (fun t => P (r*t)/P t) R (𝓝 (r^6)) := by
  have pos : ∀ᶠ t in R, 0 < t := eventually_mem_nhdsWithin
  have hs : Tendsto (fun t => r*t) R R := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : Tendsto (fun t : ℝ => t) R (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using h.const_mul r
    · filter_upwards [pos] with t ht
      exact mul_pos hr ht
  have lim := (((law.comp hs).div law hne).const_mul (r^6))
  rw [div_self hne, mul_one] at lim
  apply lim.congr'
  filter_upwards [pos] with t ht
  change r^6 * (P (r*t) / (r*t)^6 / (P t / t^6)) = P (r*t) / P t
  rw [mul_pow, div_div_div_comm]
  rw [mul_div_cancel_right₀ _ (pow_ne_zero 6 ht.ne'), mul_div_cancel₀ _ (pow_ne_zero 6 hr.ne')]

theorem half {a : ℝ → ℝ} {v H : ℝ → Vec} {m g d c p : ℝ}
    (e : Evolution a v H) (h : Generator H m g d c p)
    (hne : m^2*g^2*(p-d)^2 ≠ 0) :
    Tendsto (fun t => P_Y v (second a v) (t/2) / P_Y v (second a v) t) R (𝓝 (1/64 : ℝ)) := by
  have lim := rescale (r := 1/2) (by norm_num) (fromGenerator e h) hne
  norm_num at lim
  apply lim.congr'
  exact Eventually.of_forall (fun t => by dsimp; rw [show (1:ℝ)/2*t=t/2 by ring])
end ScaleCheck
