import Mathlib

/-! Division when both complex readings have deterministic error bounds.
The pilot measures the denominator first. The numerator may be chosen
later. None of the estimates requires independent errors. -/
namespace ArmPlan

variable {x y d v : ℂ} {R δ B ε : ℝ}

/-- The uncertainty disk of the measured divisor excludes zero. -/
theorem divisor_margin (hdv : ‖d - v‖ ≤ δ) (hov : δ < ‖v‖) :
    0 < ‖v‖ - δ ∧ ‖v‖ - δ ≤ ‖d‖ ∧ d ≠ 0 ∧ v ≠ 0 := by
  have hm : 0 < ‖v‖ - δ := sub_pos.mpr hov
  have hd : ‖v‖ - δ ≤ ‖d‖ :=
    sub_le_iff_le_add.mpr ((norm_le_insert d v).trans (add_le_add le_rfl hdv))
  exact ⟨hm, hd, norm_pos_iff.mp (hm.trans_le hd),
    norm_pos_iff.mp (((norm_nonneg _).trans hdv).trans_lt hov)⟩

/-- After measuring y, use the magnitude of the observed ratio directly. -/
theorem ratio_error (hxy : ‖x - y‖ ≤ R) (hdv : ‖d - v‖ ≤ δ) (hov : δ < ‖v‖) :
    ‖x/d - y/v‖ ≤ (R + δ * ‖y/v‖) / (‖v‖ - δ) := by
  obtain ⟨hm, hd, hd0, hv0⟩ := divisor_margin hdv hov
  have hid : (x/d - y/v) * d = (x - y) - (d - v) * (y/v) := by
    field_simp
    ring
  apply (le_div_iff₀ hm).mpr
  calc
    _ ≤ ‖x/d - y/v‖ * ‖d‖ := mul_le_mul_of_nonneg_left hd (norm_nonneg _)
    _ = ‖(x - y) - (d - v) * (y/v)‖ := by rw [← norm_mul, hid]
    _ ≤ ‖x - y‖ + ‖(d - v) * (y/v)‖ := norm_sub_le _ _
    _ ≤ R + δ * ‖y/v‖ := by
      rw [norm_mul]
      exact add_le_add hxy (mul_le_mul_of_nonneg_right hdv (norm_nonneg _))

/-- Before observing y, bound its norm by the prior bound on x plus R. -/
theorem ratio_prior (hxy : ‖x - y‖ ≤ R) (hdv : ‖d - v‖ ≤ δ) (hov : δ < ‖v‖)
    (hx : ‖x‖ ≤ B) :
    ‖x/d - y/v‖ ≤ (R + δ * ((B + R) / ‖v‖)) / (‖v‖ - δ) := by
  have hy : ‖y‖ ≤ B + R := (norm_le_insert x y).trans (add_le_add hx hxy)
  refine (ratio_error hxy hdv hov).trans ?_
  rw [norm_div]
  exact div_le_div_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hy (norm_nonneg _))
      ((norm_nonneg _).trans hdv))) (sub_pos.mpr hov).le

/-- A tighter prior bound uses the identity with v rather than d on
the left. This avoids charging for the uncertainty in y twice. -/
theorem ratio_prior_tight (hxy : ‖x - y‖ ≤ R) (hdv : ‖d - v‖ ≤ δ) (hov : δ < ‖v‖)
    (hx : ‖x‖ ≤ B) :
    ‖x/d - y/v‖ ≤ (R + δ * B / (‖v‖ - δ)) / ‖v‖ := by
  obtain ⟨hm, hd, hd0, hv0⟩ := divisor_margin hdv hov
  have hid : (x/d - y/v) * v = (x - y) - (d - v) * (x/d) := by
    field_simp
    ring
  apply (le_div_iff₀ (norm_pos_iff.mpr hv0)).mpr
  calc
    _ = ‖(x - y) - (d - v) * (x/d)‖ := by rw [← norm_mul, hid]
    _ ≤ ‖x - y‖ + ‖(d - v) * (x/d)‖ := norm_sub_le _ _
    _ ≤ R + δ * B / (‖v‖ - δ) := by
      rw [norm_mul, norm_div, ← mul_div_assoc]
      exact add_le_add hxy (div_le_div₀
        (mul_nonneg ((norm_nonneg _).trans hdv) ((norm_nonneg _).trans hx))
        (mul_le_mul hdv hx (norm_nonneg _) ((norm_nonneg _).trans hdv)) hm hd)

/-- The pilot leaves this much absolute error for the numerator.
This is a sufficient budget for the actual error, not a necessary one. -/
theorem ratio_target (hxy : ‖x - y‖ ≤ R) (hdv : ‖d - v‖ ≤ δ) (hov : δ < ‖v‖)
    (hx : ‖x‖ ≤ B) (budget : R ≤ ε * ‖v‖ - δ * B / (‖v‖ - δ)) :
    ‖x/d - y/v‖ ≤ ε := by
  have hv : 0 < ‖v‖ := ((norm_nonneg _).trans hdv).trans_lt hov
  exact (ratio_prior_tight hxy hdv hov hx).trans
    ((div_le_iff₀ hv).mpr (le_sub_iff_add_le.mp budget))

#print axioms divisor_margin
#print axioms ratio_error
#print axioms ratio_prior
#print axioms ratio_prior_tight
#print axioms ratio_target
end ArmPlan
