import Analog

/-! Angles are real representatives. This extends the same ideal feedback
law to gains allowing sign reversals. The threshold is sharp for attraction
to zero from every phase strictly between the two endpoints. -/

namespace Analog
open ArmProjection Real Filter
open scoped Topology

variable {σ κ θ : ℝ}

theorem odd_step (σ κ θ : ℝ) : step σ κ (-θ) = -step σ κ θ := by
  rw [law, law, sin_neg]
  ring

theorem abs_step (σ κ θ : ℝ) : |step σ κ θ| = |step σ κ (|θ|)| := by
  rcases le_total 0 θ with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, odd_step, abs_neg]

theorem strict_drop_wide (h0 : 0 < κ * radius σ) (h2 : κ * radius σ ≤ 2)
    (ht : 0 < |θ|) (hθ : |θ| < π) : |step σ κ θ| < |θ| := by
  rw [abs_step, law, abs_lt]
  have hs := sin_pos_of_pos_of_lt_pi ht hθ
  exact ⟨by linarith [mul_le_mul_of_nonneg_right h2 hs.le, sin_lt ht],
    sub_lt_self _ (mul_pos h0 hs)⟩

theorem converges_wide (h0 : 0 < κ * radius σ) (h1 : κ * radius σ ≤ 2)
    (hθ : |θ| < π) :
    Tendsto (fun n : ℕ => (step σ κ)^[n] θ) atTop (𝓝 0) := by
  let u := fun n : ℕ => |(step σ κ)^[n] θ|
  have pos : ∀ n, 0 ≤ u n := fun _ => abs_nonneg _
  have move : ∀ n, u n < π → u (n+1) = |step σ κ (u n)| ∧ u (n+1) ≤ u n := by
    intro n hn
    have he : u (n+1) = |step σ κ (u n)| := by
      unfold u
      rw [Function.iterate_succ_apply']
      exact abs_step σ κ _
    refine ⟨he, ?_⟩
    rw [he]
    rcases (pos n).eq_or_lt with hz|hp
    · rw [← hz, (stationary σ κ).1, abs_zero]
    · simpa only [abs_of_pos hp] using
        (strict_drop_wide h0 h1 (show 0 < |u n| by rwa [abs_of_pos hp])
          (show |u n| < π by rwa [abs_of_pos hp])).le
  have stays : ∀ n, u n < π := by
    intro n
    induction n with
    | zero => exact hθ
    | succ n ih => exact lt_of_le_of_lt (move n ih).2 ih
  have dec : Antitone u := antitone_nat_of_succ_le fun n => (move n (stays n)).2
  have bd : BddBelow (Set.range u) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact pos n
  let L := ⨅ n, u n
  have lim : Tendsto u atTop (𝓝 L) := tendsto_atTop_ciInf dec bd
  have hL : 0 ≤ L := le_ciInf pos
  have hLp : L < π := lt_of_le_of_lt (ciInf_le bd 0) (stays 0)
  have hc : Continuous (step σ κ) := by
    rw [show step σ κ = (fun t => t - κ * radius σ * sin t) from funext (law σ κ)]
    fun_prop
  have nxt : Tendsto (fun n => u (n+1)) atTop (𝓝 L) :=
    lim.comp (tendsto_add_atTop_nat 1)
  have hn : Tendsto (fun n => u (n+1)) atTop (𝓝 |step σ κ L|) := by
    rw [show (fun n => u (n+1)) = (fun t => |step σ κ t|) ∘ u from funext fun n => (move n (stays n)).1]
    exact (hc.abs.tendsto L).comp lim
  have fixed := tendsto_nhds_unique nxt hn
  have eq0 : L = 0 := by
    by_contra h
    have hl := lt_of_le_of_ne hL (Ne.symm h)
    have hlt : |step σ κ L| < L := by
      simpa only [abs_of_pos hl] using
        strict_drop_wide h0 h1 (show 0 < |L| by rwa [abs_of_pos hl])
          (show |L| < π by rwa [abs_of_pos hl])
    exact hlt.ne fixed.symm
  rw [eq0] at lim
  have lneg : Tendsto (fun n => -u n) atTop (𝓝 0) := by
    simpa using lim.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lneg lim
    (fun n => neg_abs_le _) (fun n => le_abs_self _)

theorem two_cycle (h : 2 < κ * radius σ) :
    ∃ t : ℝ, 0 < t ∧ t < π ∧ step σ κ t = -t ∧ step σ κ (-t) = t ∧
      ¬ Tendsto (fun n : ℕ => (step σ κ)^[n] t) atTop (𝓝 0) := by
  let f := fun t => κ * radius σ * sinc t
  have hc : Continuous f := continuous_const.mul continuous_sinc
  have hπ : f π < 2 := by norm_num [f, sinc_of_ne_zero pi_ne_zero]
  have hz : 2 < f 0 := by simpa [f] using h
  obtain ⟨t, ⟨ht, hp⟩, he⟩ := intermediate_value_Icc' pi_pos.le hc.continuousOn
    (show (2 : ℝ) ∈ Set.Icc (f π) (f 0) from ⟨hπ.le, hz.le⟩)
  have ht' : 0 < t := ht.lt_of_ne (by rintro rfl; exact hz.ne he.symm)
  have hp' : t < π := hp.lt_of_ne (by rintro rfl; exact hπ.ne he)
  have hstep : step σ κ t = -t := by
    change κ * radius σ * sinc t = 2 at he
    rw [sinc_of_ne_zero ht'.ne', ← mul_div_assoc, div_eq_iff ht'.ne'] at he
    rw [law]
    linarith
  refine ⟨t, ht', hp', hstep, by rw [odd_step, hstep, neg_neg], ?_⟩
  have hmag : ∀ n : ℕ, |(step σ κ)^[n] t| = t := by
    intro n
    induction n with
    | zero => exact abs_of_pos ht'
    | succ n ih =>
      rw [Function.iterate_succ_apply', abs_step, ih, hstep, abs_neg, abs_of_pos ht']
  intro lim
  have lim' : Tendsto (fun _ : ℕ => t) atTop (𝓝 0) := by
    simpa only [hmag, abs_zero] using lim.abs
  exact ht'.ne (tendsto_nhds_unique lim' tendsto_const_nhds)

theorem sharp_threshold (h0 : 0 < κ * radius σ) :
    (∀ θ : ℝ, |θ| < π → Tendsto (fun n : ℕ => (step σ κ)^[n] θ) atTop (𝓝 0)) ↔
      κ * radius σ ≤ 2 := by
  constructor
  · intro hall
    by_contra! h
    obtain ⟨t, ht, hp, _, _, hbad⟩ := two_cycle h
    exact hbad (hall t (by rwa [abs_of_pos ht]))
  · exact fun h _ hθ => converges_wide h0 h hθ

#print axioms sharp_threshold
#print axioms odd_step
#print axioms abs_step
#print axioms strict_drop_wide
#print axioms converges_wide
#print axioms two_cycle

end Analog
