import DriveMap
import FixedPower

/-!
Sharpness at a fixed direct transmission in the stationary cubic model.
The strictly positive pump coefficient and the drive may vary. The
effective family allows a zero floor. Realizability on a particular chip
requires additional physical information.
-/
noncomputable section
namespace ThermalLimit
open RelationalOptics DriveMap

/-- Choose the ratio s of the two steady loads. The first margin gives
s² < a, hence s³ < a. The second controls the change of transmission. -/
theorem nearby {a z ε : ℝ} (ha : 0 < a) (ha' : a < 1) (hz : 0 < z) (he : 0 < ε) :
    ∃ s : ℝ, a < s ∧ s < 1 ∧ s^3 < a ∧ a*z*(s^2-a^2) < ε := by
  have hm : 0 < a-a^2 := by nlinarith
  obtain ⟨s,hs,hs'⟩ := exists_between
    (show a < a + min ((a-a^2)/2) (ε/(2*a*z)) from
      lt_add_of_pos_right _ (lt_min (by positivity) (by positivity)))
  have h₁ := hs'.trans_le (add_le_add_right (min_le_left _ _) a)
  have h₂ := hs'.trans_le (add_le_add_right (min_le_right _ _) a)
  have hs₀ := ha.trans hs
  have hs₁ : s < 1 := by nlinarith [sq_nonneg (1-a)]
  have hs₂ : s^2-a^2 ≤ 2*(s-a) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs.le) (show 0 ≤ 2-s-a by linarith)]
  have hs₃ : s^2 < a := by linarith only [hs₂,h₁]
  refine ⟨s,hs,hs₁,?_,?_⟩
  · linarith only [hs₃,mul_lt_of_lt_one_right (pow_pos hs₀ 2) hs₁]
  · have hδ := (lt_div_iff₀ (by positivity : 0 < 2*a*z)).mp
      (show s-a < ε/(2*a*z) by linarith only [h₂])
    linarith only [hδ, mul_le_mul_of_nonneg_left hs₂ (by positivity : 0 ≤ a*z)]

/-- The selected ratio is realized by a strictly positive coefficient.
The unit of temperature is chosen so that the direct load is one. -/
theorem realize {a s : ℝ} (ha : 0 < a) (hs : a < s) (hc : s^3 < a) :
    let α := (s-a)/(a-s^3)
    let G := 1+α
    0 < α ∧ 0 < G ∧ heat α G = 1 ∧ heat α (a*G) = s := by
  let α := (s-a)/(a-s^3)
  let G := 1+α
  have hd := sub_pos.mpr hc
  have hp : 0 < α := div_pos (sub_pos.mpr hs) hd
  have hg : 0 < G := by unfold G; positivity
  have he : α*(a-s^3) = s-a := div_mul_cancel₀ _ hd.ne'
  refine ⟨hp,hg,?_,?_⟩
  · refine (steadyState hp.le hg.le).unique (heat_spec hp.le hg.le) ⟨zero_le_one, ?_⟩
    simp [drive, G]
  · have hf := (mul_pos ha hg).le
    refine (steadyState hp.le hf).unique (heat_spec hp.le hf) ⟨(ha.trans hs).le, ?_⟩
    change drive α s = a*G
    unfold drive G
    linarith only [he]

/-- At the zero floor the rise of the absolute transmission is positive
and no greater than the branch factor times the rise in detuning. -/
theorem reverse_gap {a s z : ℝ} (ha : 0 < a) (hs : a < s) (hz : 0 < z) :
    let Δ := a*pass 0 (z*s^2) - a*pass 0 (a^2*z)
    0 < Δ ∧ Δ ≤ a*z*(s^2-a^2) := by
  have hδ := sub_pos.mpr (pow_lt_pow_left₀ hs ha.le (by decide : 2 ≠ 0))
  have h₁ : 0 < 1+z*s^2 := by positivity
  have h₂ : 0 < 1+a^2*z := by positivity
  have hid : a*pass 0 (z*s^2) - a*pass 0 (a^2*z) =
      a*z*(s^2-a^2) / ((1+z*s^2)*(1+a^2*z)) := by
    unfold pass
    field_simp
    ring
  dsimp only
  rw [hid]
  refine ⟨by positivity, div_le_self (by positivity) ?_⟩
  exact one_le_mul_of_one_le_of_one_le (by simpa using (by positivity : 0 ≤ z*s^2))
    (by simpa using (by positivity : 0 ≤ a^2*z))

/-- Keep the direct reading exactly fixed while approaching the
algebraic reverse reading from above, with β = z and b = m = a. -/
theorem approximate {a z ε : ℝ} (ha : 0 < a) (ha' : a < 1) (hz : 0 < z) (he : 0 < ε) :
    ∃ α G : ℝ, 0 < α ∧ 0 < G ∧
      a*pass 0 (det α z G) = a*pass 0 z ∧
      a*pass 0 (a^2*z) < a*pass 0 (det α z (a*G)) ∧
      a*pass 0 (det α z (a*G)) < a*pass 0 (a^2*z) + ε := by
  obtain ⟨s,hs,_,hc,hδ⟩ := nearby ha ha' hz he
  obtain ⟨hp,hg,h₁,h₂⟩ := realize ha hs hc
  obtain ⟨hl,hu⟩ := reverse_gap ha hs hz
  refine ⟨_,_,hp,hg,?_⟩
  unfold det
  rw [h₁,h₂,one_pow,mul_one]
  exact ⟨rfl,sub_pos.mp hl,by linarith only [hu,hδ]⟩

/-- For any strictly positive cubic coefficient the split load exceeds
the corresponding scaled direct load. -/
theorem strict_split {α β G m : ℝ} (ha : 0 < α) (hb : 0 < β) (hg : 0 < G)
    (hm : 0 < m) (hm' : m < 1) :
    m^2 * det α β G < det α β (m*G) := by
  obtain ⟨hq,he⟩ := heat_spec ha.le hg.le
  have hp : 0 < heat α G := by
    rcases hq.eq_or_lt with h|h
    · rw [← h,drive,zero_mul] at he
      exact False.elim (hg.ne he)
    · exact h
  have hs : drive α (m*heat α G) < m*G := by
    conv_rhs => rw [← he]
    unfold drive
    have hu : 0 < 1-m^2 := by nlinarith
    linarith only [mul_pos (mul_pos (mul_pos hm ha) hu) (pow_pos hp 3)]
  have hlt : m*heat α G < heat α (m*G) := by
    obtain ⟨hx,hy⟩ := heat_spec ha.le (mul_pos hm hg).le
    by_contra! h
    rcases h.eq_or_lt with h|h
    · rw [← h, hy] at hs
      exact lt_irrefl _ hs
    · exact (driveOrder ha.le hx h).not_ge (hs.le.trans hy.ge)
  unfold det
  convert mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ hlt (mul_pos hm hp).le (by decide : 2 ≠ 0)) hb using 1
  ring

/-- Reverse readings of the effective two-feed family at direct reading t.
Strictly positive pump and probe coefficients, nonzero drive, m < 1.
The pump coefficient has no prescribed positive lower bound. -/
def readings (M t : ℝ) : Set ℝ :=
  {u | ∃ e α β G b m : ℝ, 0 ≤ e ∧ e < 1 ∧ 0 < α ∧ 0 < β ∧ 0 < G ∧
       0 ≤ b ∧ b ≤ m ∧ m < 1 ∧ m ≤ M ∧
       t = b*pass e (det α β G) ∧ u = b*pass e (det α β (m*G))}

theorem strict_bound {M t u : ℝ} (ht : 0 < t) (hM : M ≤ 1) (hu : u ∈ readings M t) :
    FixedPower.lower M t < u := by
  obtain ⟨e,α,β,G,b,m,he,hf,ha,hβ,hg,hb,hbm,hm,hmM,heq,rfl⟩ := hu
  have hz : 0 ≤ det α β G := by unfold det; positivity
  have hp := ht.trans (FixedPower.direct_lt hf hz hb ht heq)
  have hw := strict_split ha hβ hg (hp.trans_le hbm) hm
  exact lt_of_le_of_lt (FixedPower.reverse_bound he hf hz hb hbm hmM hM le_rfl ht heq)
    (mul_lt_mul_of_pos_left (oppositeResponses hf (by positivity) hw).1 hp)

/-- All direct readings in the interior permit arbitrarily close
strict approximations. The branch minimizer is itself strictly below one,
including when the specified cap is one. -/
theorem fixed_approximation {M t ε : ℝ} (ht : 0 < t) (htM : t < M)
    (hM : M ≤ 1) (he : 0 < ε) :
    ∃ u ∈ readings M t, FixedPower.lower M t < u ∧ u < FixedPower.lower M t + ε := by
  obtain ⟨ha,ham,hz,hd,hr⟩ := FixedPower.attained ht htM hM
  have h₁ : FixedPower.optimal M t < 1 := by
    rcases (ham.trans hM).eq_or_lt with h|h
    · have hlt := htM.trans_le hM
      have hh := (FixedPower.optimal_spec ht htM hM).2.2
      rw [h] at hh
      rcases hh with hh|⟨_,hh⟩ <;> linarith
    · exact h
  obtain ⟨α,G,hα,hG,hp,hl,hu⟩ := approximate (ht.trans ha) h₁ hz he
  rw [hr] at hl hu
  exact ⟨_,⟨0, α, _, G, _, _, le_rfl, zero_lt_one,hα,hz,hG,(ht.trans ha).le,
    le_rfl,h₁,ham,(hp.trans hd).symm,rfl⟩,hl,hu⟩

/-- The algebraic minimum becomes an unattained infimum in the
strict cubic family. This conclusion allows the parameters to vary. -/
theorem infimum {M t : ℝ} (ht : 0 < t) (htM : t < M) (hM : M ≤ 1) :
    IsGLB (readings M t) (FixedPower.lower M t) ∧
    FixedPower.lower M t ∉ readings M t := by
  refine ⟨⟨fun _ h => (strict_bound ht hM h).le, ?_⟩,
    fun h => (strict_bound ht hM h).false⟩
  intro y hy
  by_contra! h
  obtain ⟨u,hu,_,hε⟩ := fixed_approximation ht htM hM (sub_pos.mpr h)
  linarith only [hy hu,hε]

end ThermalLimit
