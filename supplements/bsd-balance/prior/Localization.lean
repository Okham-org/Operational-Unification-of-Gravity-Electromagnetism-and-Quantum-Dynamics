import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Localize a continuous scalar residual with endpoint-fixed polynomial tests. -/
namespace Localization

theorem nonpositive (f : ℝ → ℝ) (hf : Continuous f)
    (test : ∀ a b : ℝ, a < b → (∫ t in a..b, ((t-a)*(b-t)) * f t) = 0)
    (t : ℝ) : f t ≤ 0 := by
  by_contra! h
  obtain ⟨a,b,⟨ha,hb⟩,hpos⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hf.continuousAt (x := t)).preimage_mem_nhds (isOpen_Ioi.mem_nhds (show f t ∈ Set.Ioi 0 from h)))
  have hi : 0 < ∫ s in a..b, ((s-a)*(b-s)) * f s := by
    apply intervalIntegral.integral_pos (ha.trans hb)
    · exact (((continuous_id.sub continuous_const).mul
        (continuous_const.sub continuous_id)).mul hf).continuousOn
    · rintro x ⟨hx,hxb⟩
      rcases hxb.eq_or_lt with rfl | hxb
      · simp
      · exact (mul_pos (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hxb))
          (show 0 < f x from hpos ⟨hx,hxb⟩)).le
    · exact ⟨t, ⟨ha.le,hb.le⟩, mul_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)) h⟩
  exact hi.ne' (test a b (ha.trans hb))

theorem localize (f : ℝ → ℝ) (hf : Continuous f)
    (test : ∀ a b : ℝ, a < b → (∫ t in a..b, ((t-a)*(b-t)) * f t) = 0) :
    ∀ t, f t = 0 := by
  intro t
  refine le_antisymm (nonpositive f hf test t) (neg_nonpos.mp ?_)
  apply nonpositive (fun x => -f x) hf.neg _ t
  intro a b hab
  simp only [mul_neg, intervalIntegral.integral_neg, test a b hab, neg_zero]

end Localization
