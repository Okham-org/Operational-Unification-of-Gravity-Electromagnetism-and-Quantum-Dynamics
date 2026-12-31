import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A fixed two-terminal contact acting on signed real deviations. Exact
superposition is an extra assumption. Passivity constrains only the sign
of the product of the deviation difference and the signed transfer.
-/
namespace AdditiveContact

def Superposes (J : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y u v, J (x+u) (y+v) = J x y + J u v

def Passive (J : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y, 0 ≤ (x-y) * J x y

variable {J : ℝ → ℝ → ℝ}

theorem ordered (a : Superposes J) (p : Passive J) {x y u v : ℝ}
    (h : x-y < u-v) : J x y ≤ J u v := by
  have hn := nonneg_of_mul_nonneg_right (p (u-x) (v-y)) (by linarith)
  have he := a (u-x) (v-y) x y
  rw [sub_add_cancel, sub_add_cancel] at he
  linarith

theorem rational_axis (a : Superposes J) (q : ℚ) : J q 0 = (q : ℝ) * J 1 0 := by
  let f : ℝ →+ ℝ := {
    toFun := fun x => J x 0
    map_zero' := by
      have h := a 0 0 0 0
      rw [zero_add] at h
      linarith
    map_add' := fun x y => by simpa using a x 0 y 0 }
  have h := map_ratCast_smul f ℝ ℝ q 1
  rw [smul_eq_mul, mul_one, smul_eq_mul] at h
  exact h

theorem slope (p : Passive J) : 0 ≤ J 1 0 := by
  simpa using p 1 0

/-- Rational comparisons determine even the response on the diagonal,
where the passivity inequality by itself says nothing. -/
theorem formula (a : Superposes J) (p : Passive J) (x y : ℝ) :
    J x y = J 1 0 * (x-y) := by
  have lo : ∀ q : ℚ, (q : ℝ) < x-y → (q : ℝ) * J 1 0 ≤ J x y := by
    intro q h
    rw [← rational_axis a]
    exact ordered a p (by linarith)
  have hi : ∀ r : ℚ, x-y < (r : ℝ) → J x y ≤ (r : ℝ) * J 1 0 := by
    intro r h
    rw [← rational_axis a]
    exact ordered a p (by linarith)
  rw [mul_comm]
  rcases (slope p).eq_or_lt with h | h
  · obtain ⟨q,hq⟩ := exists_rat_lt (x-y)
    obtain ⟨r,hr⟩ := exists_rat_gt (x-y)
    have hq' := lo q hq
    have hr' := hi r hr
    rw [← h, mul_zero] at hq' hr' ⊢
    exact le_antisymm hr' hq'
  · apply le_antisymm
    · by_contra! hbad
      obtain ⟨r, hr, hr'⟩ := exists_rat_btwn ((lt_div_iff₀ h).mpr hbad)
      exact (not_lt.mpr (hi r hr)) ((lt_div_iff₀ h).mp hr')
    · by_contra! hbad
      obtain ⟨q, hq', hq⟩ := exists_rat_btwn ((div_lt_iff₀ h).mpr hbad)
      exact (not_lt.mpr (lo q hq)) ((div_lt_iff₀ h).mp hq')

theorem equilibrium (a : Superposes J) (p : Passive J) (x : ℝ) : J x x = 0 := by
  rw [formula a p, sub_self, mul_zero]

theorem reversal (a : Superposes J) (p : Passive J) (x y : ℝ) : J y x = -J x y := by
  rw [formula a p, formula a p x y]
  ring

theorem unique_slope (a : Superposes J) (p : Passive J) :
    ∃! H : ℝ, 0 ≤ H ∧ ∀ x y, J x y = H * (x-y) := by
  refine ⟨J 1 0, ⟨slope p, formula a p⟩, ?_⟩
  intro H h
  simpa using (h.2 1 0).symm

/-- Each nonnegative slope is admissible, so there is no common numerical
value across contacts. -/
theorem admissible {H : ℝ} (h : 0 ≤ H) :
    Superposes (fun x y => H * (x-y)) ∧ Passive (fun x y => H * (x-y)) := by
  constructor
  · intro x y u v
    ring
  · intro x y
    change 0 ≤ (x-y) * (H * (x-y))
    rw [mul_left_comm]
    exact mul_nonneg h (mul_self_nonneg _)

end AdditiveContact
