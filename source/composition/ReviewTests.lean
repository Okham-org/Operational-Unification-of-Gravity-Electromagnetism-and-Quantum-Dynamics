import ThermalLimit

/-! Conservative comparison in the presence of intervals and a rational
example separating the two requirements. No measurement is supplied. -/
noncomputable section
namespace ReviewTests
open FixedPower

theorem conservative {M N t u : ℝ} (ht : 0 < t) (htu : t ≤ u)
    (hu : u < M) (hMN : M ≤ N) (hN : N ≤ 1) :
    lower N t ≤ lower M u := by
  let a := optimal M u
  obtain ⟨ha,hb,_⟩ := optimal_spec (ht.trans_le htu) hu (hMN.trans hN)
  have ht' : t < a := htu.trans_lt ha
  have hp := ht.trans ht'
  have h : lower N t ≤ response a t := by
    by_cases he : a = optimal N t
    · rw [he, lower]
    · exact (unique_min ht ht' (hb.trans hMN) hN he).le
  apply h.trans
  change response a t ≤ response a u
  have hd : 0 < a-u := sub_pos.mpr ha
  have hd' := sub_pos.mpr ht'
  have hp' := ht.trans_le htu
  unfold response
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right htu (pow_nonneg hp.le 4)]

theorem separation :
    lower (1/2) (3/13) = 1/15 ∧
    SharpFeed.coefficient (1/2) * (3/13)^3 < 1/20 ∧ (1/20:ℝ) < 1/15 := by
  have hr : Real.sqrt (1+3*(3/13:ℝ)^2) = 14/13 := by
    rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  rw [lower, optimal, root, hr, SharpFeed.half_feed]
  norm_num [response, min_def]

/-- If the simultaneous intervals lie below this threshold, no
preparation from the strictly positive cubic family is possible. -/
theorem exclusion {M N t tLo u uHi : ℝ} (ht : 0 < tLo) (hlo : tLo ≤ t)
    (hi : u ≤ uHi) (cap : M ≤ N) (hn : N ≤ 1) (fail : uHi ≤ lower N tLo) :
    u ∉ ThermalLimit.readings M t := by
  intro r
  have p := ht.trans_le hlo
  have h := ThermalLimit.strict_bound p (cap.trans hn) r
  obtain ⟨e,α,β,G,b,m,_,hf,_,hβ,_,hb,hbm,_,hmM,heq,_⟩ := r
  have hz : 0 ≤ DriveMap.det α β G := by unfold DriveMap.det; positivity
  have htM := (direct_lt hf hz hb p heq).trans_le (hbm.trans hmM)
  exact (not_lt_of_ge (hi.trans (fail.trans (conservative ht hlo htM cap hn)))) h

end ReviewTests
