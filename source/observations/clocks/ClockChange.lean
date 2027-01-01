import Mathlib

/- Compare positive, dimensionless durations D(Y), D'(Y) of the same
   events at the same dimensionless threshold Y. No metric, dynamics,
   or identification with a particular physical clock is assumed here. -/
noncomputable section
namespace ClockChange
open Asymptotics Real Filter Topology

def Exponent (D : ℝ → ℝ) (γ : ℝ) : Prop :=
  Tendsto (fun Y => log Y / log (1 / D Y)) atTop (𝓝 γ)

def Comparable (D D' : ℝ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ᶠ Y in atTop, c ≤ D' Y / D Y ∧ D' Y / D Y ≤ C

theorem reciprocal {D : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ) :
    Exponent D γ ↔ Tendsto (fun Y => log (1 / D Y) / log Y) atTop (𝓝 γ⁻¹) := by
  unfold Exponent
  constructor
  · intro h
    simpa only [inv_div] using h.inv₀ hγ.ne'
  · intro h
    simpa only [inv_div, inv_inv] using h.inv₀ (inv_ne_zero hγ.ne')

theorem change_iff {D D' : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hd : ∀ᶠ Y in atTop, 0 < D Y) (hd' : ∀ᶠ Y in atTop, 0 < D' Y)
    (h : Exponent D γ) :
    Exponent D' γ ↔ (fun Y => log (D' Y / D Y)) =o[atTop] log := by
  have hh := (reciprocal hγ).mp h
  have eq : ∀ᶠ Y in atTop, log (D' Y / D Y) / log Y =
      log (1 / D Y) / log Y - log (1 / D' Y) / log Y := by
    filter_upwards [hd, hd'] with Y hy hy'
    rw [Real.log_div hy'.ne' hy.ne', one_div, one_div, log_inv, log_inv]
    ring
  rw [reciprocal hγ, isLittleO_iff_tendsto']
  · constructor
    · intro h'
      have z := hh.sub h'
      rw [sub_self] at z
      exact z.congr' (eq.mono (by intro Y hY; exact hY.symm))
    · intro hz
      have q := hh.sub hz
      rw [sub_zero] at q
      apply q.congr'
      filter_upwards [eq] with Y e
      rw [e, sub_sub_cancel]
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with Y hY
    exact fun h0 => False.elim ((log_pos hY).ne' h0)

theorem comparable_small {D D' : ℝ → ℝ} (cmp : Comparable D D') :
    (fun Y => log (D' Y / D Y)) =o[atTop] log := by
  obtain ⟨c, C, hc, b⟩ := cmp
  apply (isLittleO_iff_tendsto' ?_).mpr
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((tendsto_const_nhds (x := log c)).div_atTop Real.tendsto_log_atTop)
      ((tendsto_const_nhds (x := log C)).div_atTop Real.tendsto_log_atTop)
    · filter_upwards [b, eventually_gt_atTop (1:ℝ)] with Y hy ht
      exact div_le_div_of_nonneg_right (log_le_log hc hy.1) (log_pos ht).le
    · filter_upwards [b, eventually_gt_atTop (1:ℝ)] with Y hy ht
      exact div_le_div_of_nonneg_right (log_le_log (hc.trans_le hy.1) hy.2) (log_pos ht).le
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with Y hY
    exact fun h0 => False.elim ((log_pos hY).ne' h0)

/- A bi-Lipschitz change of clock on the events implies this pairwise
   bound. A global bound on every other pair is not needed. -/
theorem comparable_preserves {D D' : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hd : ∀ᶠ Y in atTop, 0 < D Y) (hd' : ∀ᶠ Y in atTop, 0 < D' Y)
    (h : Exponent D γ) (cmp : Comparable D D') : Exponent D' γ :=
  (change_iff hγ hd hd' h).mpr (comparable_small cmp)


/- Starting from an actual time change f and upper/lower bounds on
   intervals, obtain the ratio bound on the selected events. -/
theorem of_time_change {D D' t₀ t₁ f : ℝ → ℝ} {c C : ℝ} (hc : 0 < c)
    (bounds : ∀ s t, s < t →
      c * (t - s) ≤ f t - f s ∧ f t - f s ≤ C * (t - s))
    (events : ∀ᶠ Y in atTop, t₀ Y < t₁ Y ∧ D Y = t₁ Y - t₀ Y ∧
      D' Y = f (t₁ Y) - f (t₀ Y)) : Comparable D D' := by
  refine ⟨c, C, ?_⟩
  refine ⟨hc, ?_⟩
  filter_upwards [events] with Y ev
  rw [ev.2.1, ev.2.2, le_div_iff₀ (sub_pos.mpr ev.1), div_le_iff₀ (sub_pos.mpr ev.1)]
  exact bounds _ _ ev.1

/- This example genuinely enlarges the permitted class. Multiplying
   intervals 1/Y by an unbounded factor log Y keeps the exponent 1. -/
theorem beyond_comparable :
    Exponent (fun Y => 1 / Y) 1 ∧ Exponent (fun Y => log Y / Y) 1 ∧
      ¬ Comparable (fun Y => 1 / Y) (fun Y => log Y / Y) := by
  have event := eventually_gt_atTop (1:ℝ)
  have he : Exponent (fun Y => 1 / Y) 1 := by
    apply (tendsto_const_nhds (x := (1:ℝ))).congr'
    filter_upwards [event] with Y ht
    simp [div_self (log_pos ht).ne']
  have hr : ∀ᶠ Y : ℝ in atTop, log Y / Y / (1 / Y) = log Y := by
    filter_upwards [event] with Y ht
    have hy : 0 < Y := lt_trans zero_lt_one ht
    field_simp
  refine ⟨he, ?_, ?_⟩
  · have hd : ∀ᶠ Y : ℝ in atTop, 0 < 1 / Y := by
      filter_upwards [event] with Y ht
      exact one_div_pos.mpr (lt_trans zero_lt_one ht)
    have hd' : ∀ᶠ Y : ℝ in atTop, 0 < log Y / Y := by
      filter_upwards [event] with Y ht
      exact div_pos (log_pos ht) (lt_trans zero_lt_one ht)
    apply (change_iff (D := fun Y => 1/Y) (D' := fun Y => log Y/Y)
      zero_lt_one hd hd' he).mpr
    have small := Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop
    refine small.congr' ?_ EventuallyEq.rfl
    filter_upwards [hr] with Y hy
    exact congrArg log hy.symm
  · rintro ⟨c, C, _, hb⟩
    obtain ⟨Y, bound, hy, hx⟩ :=
      (hb.and (hr.and (Real.tendsto_log_atTop.eventually (eventually_gt_atTop C)))).exists
    exact hx.not_ge (hy ▸ bound.2)

#print axioms of_time_change
#print axioms beyond_comparable
#print axioms reciprocal
#print axioms change_iff
#print axioms comparable_small
#print axioms comparable_preserves
end ClockChange
