import Projection

/-! A constant gain, accurate readout and a way to feed that readout back
into the next angle are additional assumptions. Angles are real representatives.
The conclusions concern the resulting discrete recurrence. -/

namespace Analog
noncomputable section
open ArmProjection Real Filter
open scoped Topology

def step (σ κ θ : ℝ) : ℝ := θ + κ * (1 - (record σ θ).2)

theorem law (σ κ θ : ℝ) : step σ κ θ = θ - κ * radius σ * sin θ := by
  simp only [step, quadrature]
  ring

theorem stationary (σ κ : ℝ) :
    step σ κ 0 = 0 ∧ step σ κ π = π ∧ step σ κ (-π) = -π := by
  simp [law]

variable {σ κ θ : ℝ}

theorem magnitude (h1 : κ * radius σ ≤ 1) (hθ : |θ| < π) :
    |step σ κ θ| = step σ κ |θ| := by
  have pos : ∀ t : ℝ, 0 ≤ t → t < π → 0 ≤ step σ κ t := by
    intro t ht hp
    rw [law]
    apply sub_nonneg.mpr
    exact (mul_le_of_le_one_left (sin_nonneg_of_nonneg_of_le_pi ht hp.le) h1).trans
      (sin_le ht)
  rcases le_total 0 θ with h|h
  · rw [abs_of_nonneg (pos θ h ((le_abs_self θ).trans_lt hθ)), abs_of_nonneg h]
  · rw [abs_of_nonpos h] at hθ ⊢
    have ho : step σ κ θ = -step σ κ (-θ) := by
      rw [law, law, sin_neg]
      ring
    rw [ho, abs_neg, abs_of_nonneg (pos _ (neg_nonneg.mpr h) hθ)]

theorem strict_drop (h0 : 0 < κ * radius σ) (h1 : κ * radius σ ≤ 1)
    (ht : 0 < |θ|) (hθ : |θ| < π) : |step σ κ θ| < |θ| := by
  rw [magnitude h1 hθ, law]
  exact sub_lt_self _ (mul_pos h0 (sin_pos_of_pos_of_lt_pi ht hθ))

/-- No common contraction factor below one works throughout the open basin. -/
theorem nonuniform (h1 : κ * radius σ ≤ 1) (q : ℝ) (hq : q < 1) :
    ∃ t : ℝ, 0 < t ∧ t < π ∧ q * |t| < |step σ κ t| := by
  have hd : 0 < 2 - q := by linarith
  have hl : π / (2 - q) < π := by
    rw [div_lt_iff₀ hd]
    nlinarith [mul_pos pi_pos (sub_pos.mpr hq)]
  obtain ⟨t, hlt, htp⟩ := exists_between hl
  have ht := lt_trans (div_pos pi_pos hd) hlt
  have hb := (div_lt_iff₀ hd).mp hlt
  have hs := sin_lt (sub_pos.mpr htp)
  rw [sin_pi_sub] at hs
  have hm := mul_le_of_le_one_left (sin_pos_of_pos_of_lt_pi ht htp).le h1
  refine ⟨t, ht, htp, lt_of_lt_of_le ?_ (le_abs_self _)⟩
  rw [law, abs_of_pos ht]
  linarith

theorem converges (h0 : 0 < κ * radius σ) (h1 : κ * radius σ ≤ 1)
    (hθ : |θ| < π) :
    Tendsto (fun n : ℕ => (step σ κ)^[n] θ) atTop (𝓝 0) := by
  let u := fun n : ℕ => |(step σ κ)^[n] θ|
  have pos : ∀ n, 0 ≤ u n := fun _ => abs_nonneg _
  have move : ∀ n, u n < π → u (n+1) = step σ κ (u n) ∧ u (n+1) ≤ u n := by
    intro n hn
    have he : u (n+1) = step σ κ (u n) := by
      unfold u
      rw [Function.iterate_succ_apply']
      exact magnitude h1 hn
    refine ⟨he, ?_⟩
    rw [he, law]
    exact sub_le_self _ (mul_nonneg h0.le (sin_nonneg_of_nonneg_of_le_pi (pos n) hn.le))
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
  have hn : Tendsto (fun n => u (n+1)) atTop (𝓝 (step σ κ L)) := by
    rw [show (fun n => u (n+1)) = (step σ κ) ∘ u from funext fun n => (move n (stays n)).1]
    exact (hc.tendsto L).comp lim
  have fixed := tendsto_nhds_unique nxt hn
  rw [law] at fixed
  have eq0 : L = 0 := by
    by_contra h
    have p := mul_pos h0 (sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hL (Ne.symm h)) hLp)
    linarith
  rw [eq0] at lim
  have lneg : Tendsto (fun n => -u n) atTop (𝓝 0) := by
    simpa using lim.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lneg lim
    (fun n => neg_abs_le _) (fun n => le_abs_self _)

#print axioms law
#print axioms stationary
#print axioms magnitude
#print axioms strict_drop
#print axioms nonuniform
#print axioms converges

end
end Analog
