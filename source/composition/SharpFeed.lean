import ForwardLimits

/-! Exact envelope for the two preparations under an arbitrary feed cap.
The extremizers below belong to the inclusive algebraic domain only.
There is no assertion that a particular splitter or ring realizes them. -/
noncomputable section
namespace SharpFeed
open RelationalOptics ForwardLimits

def profile (M p : ℝ) : ℝ := p^2 * (1-(1-M^2)*p)

def envelope (M : ℝ) : ℝ :=
  if 3*M^2 < 1 then 4 / (27*(1-M^2)^2) else M^2

def coefficient (M : ℝ) : ℝ := (envelope M)⁻¹

theorem coefficient_formula (M : ℝ) :
    coefficient M = if 3*M^2 < 1 then 27*(1-M^2)^2 / 4 else 1 / M^2 := by
  unfold coefficient envelope
  split <;> simp [one_div]

theorem envelope_pos {M : ℝ} (hM : 0 < M) : 0 < envelope M := by
  unfold envelope
  split
  · have : 0 < 1-M^2 := by linarith
    positivity
  · positivity

theorem boundary_gap {M p : ℝ} (hc : 1 ≤ 3*M^2) (hp : 0 ≤ p) (hp' : p < 1) :
    profile M p < M^2 := by
  have h := mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ 1+p+p^2 by positivity)
  have k := mul_pos (sub_pos.mpr hp') (show 0 < 1+2*p by positivity)
  unfold profile
  linarith only [mul_pos (sub_pos.mpr hp') (add_pos_of_nonneg_of_pos h k)]

theorem profile_le {M p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    profile M p ≤ envelope M := by
  unfold envelope
  split
  next hc =>
    have ha : 0 < 1-M^2 := by linarith
    rw [le_div_iff₀ (by positivity)]
    unfold profile
    linarith only [mul_nonneg (sq_nonneg (3*(1-M^2)*p-2))
      (show 0 ≤ 3*(1-M^2)*p+1 by positivity)]
  next hc =>
    rcases hp'.eq_or_lt with h|h
    · simp [profile, h]
    · exact (boundary_gap (le_of_not_gt hc) hp h).le

theorem interior_max {M : ℝ} (hc : 3*M^2 < 1) :
    let p := 2 / (3*(1-M^2))
    0 < p ∧ p < 1 ∧ profile M p = envelope M := by
  have ha : 0 < 1-M^2 := by linarith
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith), ?_⟩
  rw [envelope, ite_eq_left hc, profile]
  field_simp
  ring

theorem envelope_strict {m M : ℝ} (hm : 0 ≤ m) (hmM : m < M) :
    envelope m < envelope M := by
  have hx : ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ profile m p = envelope m := by
    by_cases hc : 3*m^2 < 1
    · obtain ⟨h,h',e⟩ := interior_max hc
      exact ⟨_,h,h'.le,e⟩
    · exact ⟨1,one_pos,le_rfl,by simp [profile,envelope,hc]⟩
  obtain ⟨p,hp,hp',he⟩ := hx
  rw [← he]
  apply lt_of_lt_of_le _ (profile_le hp.le hp')
  unfold profile
  linarith only [mul_pos (sub_pos.mpr (pow_lt_pow_left₀ hmM hm (by decide : 2 ≠ 0)))
    (pow_pos hp 3)]

theorem coefficient_strict {m M : ℝ} (hm : 0 < m) (hmM : m < M) :
    coefficient M < coefficient m :=
  by simpa only [coefficient, one_div] using
    one_div_lt_one_div_of_lt (envelope_pos hm) (envelope_strict hm.le hmM)

theorem scaled {e z w m M b : ℝ} (he : 0 ≤ e) (hf : e < 1)
    (hz : 0 ≤ z) (hm : 0 ≤ m) (hmM : m ≤ M) (hM : M ≤ 1)
    (hw : m^2*z ≤ w) (hb : 0 ≤ b) :
    m^2 * (b*pass e z)^3 ≤ envelope M * b^2 * (b*pass e w) := by
  obtain ⟨hp,hp'⟩ := floor_bound he hf.le hz
  have ht := (floor_bound he hf.le (show 0 ≤ w from le_trans (by positivity) hw)).1
  have h₁ := stronger_floor he hf hz hm (hmM.trans hM) hw
  have h₂ : profile m (pass e z) ≤ envelope M := by
    apply (profile_le hp hp').trans
    rcases hmM.eq_or_lt with h|h
    · rw [h]
    · exact (envelope_strict hm h).le
  unfold profile at h₂
  have h₃ : m^2 * (pass e z)^3 ≤ envelope M * pass e w := by
    linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (pass e z)),
      mul_le_mul_of_nonneg_right h₂ ht]
  linarith only [mul_le_mul_of_nonneg_left h₃ (pow_nonneg hb 3)]

theorem reverse_bound {e z w m M b : ℝ} (he : 0 ≤ e) (hf : e < 1)
    (hz : 0 ≤ z) (hm : 0 < m) (hmM : m ≤ M) (hM : M ≤ 1)
    (hw : m^2*z ≤ w) (hb : 0 ≤ b) (hbm : b ≤ m) :
    coefficient M * (b*pass e z)^3 ≤ b*pass e w := by
  have hE := envelope_pos (hm.trans_le hmM)
  have ht := (floor_bound he hf.le (show 0 ≤ w from le_trans (by positivity) hw)).1
  have h := scaled he hf hz hm.le hmM hM hw hb
  have h' := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hbm 2) (mul_nonneg hb ht)) hE.le
  rw [coefficient, inv_mul_le_iff₀ hE]
  apply le_of_mul_le_mul_left _ (pow_pos hm 2)
  linarith only [h,h']

theorem half_feed : coefficient (1/2) = 243/64 := by
  norm_num [coefficient_formula]

/-- Exact ratio identity on e = 0, m = b = M, w = M²z. -/
theorem witness (M : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    (M*pass 0 z)^3 = profile M (pass 0 z) * (M*pass 0 (M^2*z)) := by
  unfold profile pass
  field_simp
  ring

/-- Finite nonzero equality in the lower branch. -/
theorem attained {M : ℝ} (hM : 0 < M) (hc : 3*M^2 < 1) :
    let z := 2 / (1-3*M^2)
    0 < z ∧ 0 < M*pass 0 (M^2*z) ∧
    coefficient M * (M*pass 0 z)^3 = M*pass 0 (M^2*z) := by
  have ha := sub_pos.mpr hc
  have hz : 0 < 2 / (1-3*M^2) := by positivity
  refine ⟨hz, by unfold pass; positivity, ?_⟩
  have hp : pass 0 (2 / (1-3*M^2)) = 2 / (3*(1-M^2)) := by
    have hh : 0 < 1-M^2 := by linarith
    unfold pass
    field_simp
    ring
  rw [witness M hz.le, hp, (interior_max hc).2.2, coefficient,
    inv_mul_cancel_left₀ (envelope_pos hM).ne']

/-- For A > 1 choose a finite p below 1 with A p² > 1. -/
theorem near_one {A : ℝ} (hA : 1 < A) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ 1 < A*p^2 := by
  have ha : 0 < A := by linarith
  let p := (A+1)/(2*A)
  have he : p*(2*A) = A+1 := div_mul_cancel₀ _ (by positivity)
  have hp : p < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨p, by unfold p; positivity, hp, ?_⟩
  linarith only [he, mul_pos ha (pow_pos (sub_pos.mpr hp) 2)]

/-- No larger coefficient holds, even on the subset e = 0, m = b = M,
w = M²z. This also covers the switch 3M² = 1 and M = 1. -/
theorem sharp {M C : ℝ} (hM : 0 < M) (hM' : M ≤ 1) (hC : coefficient M < C) :
    ∃ z : ℝ, 0 < z ∧ M*pass 0 (M^2*z) < C * (M*pass 0 z)^3 := by
  by_cases hc : 3*M^2 < 1
  · obtain ⟨hz,_,he⟩ := attained hM hc
    exact ⟨_,hz,he ▸ mul_lt_mul_of_pos_right hC (by unfold pass; positivity)⟩
  have h : 1 < C*M^2 := by
    rw [coefficient_formula, ite_eq_right hc, div_lt_iff₀ (by positivity)] at hC
    exact hC
  have hCp : 0 < C := lt_trans (by unfold coefficient; exact inv_pos.mpr (envelope_pos hM)) hC
  obtain ⟨p,hp,hp',ha⟩ := near_one h
  have hh : 1 < C * profile M p := by
    have hx : 0 ≤ 1-M^2 := by nlinarith
    unfold profile
    linarith only [ha, mul_nonneg (mul_nonneg hCp.le (sq_nonneg p))
      (mul_nonneg hx (sub_nonneg.mpr hp'.le))]
  let z := p / (1-p)
  have hd := sub_pos.mpr hp'
  have hz : 0 < z := div_pos hp hd
  have he : pass 0 z = p := by
    unfold pass z
    field_simp
    ring
  refine ⟨z,hz,?_⟩
  rw [witness M hz.le, he, ← mul_assoc]
  exact lt_mul_of_one_lt_left (by unfold pass; positivity) hh

/-- For large caps the bound is strict whenever the reverse signal is
positive. In particular there is no nonzero finite equality at the switch. -/
theorem strict_boundary {e z w m M b : ℝ} (he : 0 ≤ e) (hf : e < 1)
    (hz : 0 ≤ z) (hm : 0 < m) (hmM : m ≤ M) (hM : M ≤ 1) (hc : 1 ≤ 3*M^2)
    (hw : m^2*z ≤ w) (hb : 0 < b) (hbm : b ≤ m) (ht : 0 < pass e w) :
    coefficient M * (b*pass e z)^3 < b*pass e w := by
  have hp := (floor_bound he hf.le hz).1
  have hp' : pass e z < 1 := by
    unfold pass
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have h₁ := stronger_floor he hf hz hm.le (hmM.trans hM) hw
  have h₂ : profile m (pass e z) < envelope M := by
    rcases hmM.eq_or_lt with h|h
    · rw [h, envelope, ite_eq_right (not_lt.mpr hc)]
      exact boundary_gap hc hp hp'
    · exact lt_of_le_of_lt (profile_le hp hp'.le) (envelope_strict hm.le h)
  unfold profile at h₂
  have h₃ : b^2 * (pass e z)^3 < envelope M * pass e w := by
    linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (pass e z)),
      mul_lt_mul_of_pos_right h₂ ht,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le hbm 2) (pow_nonneg hp 3)]
  rw [coefficient, inv_mul_lt_iff₀ (envelope_pos (hm.trans_le hmM))]
  linarith only [mul_lt_mul_of_pos_left h₃ hb]

end SharpFeed
