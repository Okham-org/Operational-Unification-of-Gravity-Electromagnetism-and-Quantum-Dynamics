import Mathlib.Tactic

/-!
The four rounded endpoint bounds are hypotheses. The analytic tail estimates
and the arithmetic height bounds are documented outside Lean. No value of
the order of the Tate–Shafarevich group is supplied by the comparison.
-/
noncomputable section
namespace Separation
set_option maxRecDepth 9000
set_option maxHeartbeats 1500000

def Alo : ℝ := 759316500288426770230192607894722019078097516494924351585805092547991072747780552440215935002328859166877149206819857682526013110483527 / 10^135
def Ahi : ℝ := 759316500288426770230192607894722019078097516494924351585805092547991072747780552440215935002328859166877149206819857682526013110483602 / 10^135

def B0lo : ℝ := 759316500288426770230192607894722019078097516494924351585805092547991072747780552440215935002328859166877149206819857682526013110482807 / 10^135
def B0hi : ℝ := 759316500288426770230192607894722019078097516494924351585805092547991072747780552440215935002328859166877149206819857682526013110485093 / 10^135

theorem positive {a : ℝ} (ha : Alo ≤ a) : 0 < a :=
  lt_of_lt_of_le (by norm_num [Alo]) ha

theorem separation {a b : ℝ}
    (ha : a ∈ Set.Icc Alo Ahi) (hb : b ∈ Set.Icc B0lo B0hi) :
    0 < b ∧ |a / b - 1| < 3 / 10^132 := by
  have pos : 0 < b := lt_of_lt_of_le (by norm_num [B0lo]) hb.1
  refine ⟨pos, abs_lt.mpr ⟨?_, ?_⟩⟩
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ pos]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb.2 (by norm_num))
    exact lt_of_lt_of_le (by norm_num [Alo,B0hi]) ha.1
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ pos]
    apply lt_of_le_of_lt ha.2
    exact lt_of_lt_of_le (by norm_num [Ahi,B0lo])
      (mul_le_mul_of_nonneg_left hb.1 (by norm_num))

/-- The extra discrete input would force exact equality. -/
theorem discrete {a b : ℝ}
    (ha : a ∈ Set.Icc Alo Ahi) (hb : b ∈ Set.Icc B0lo B0hi)
    {u v : ℤ} (pos : 0 < v) (small : v ≤ 10^131)
    (rational : a / b = (u : ℝ) / v) : a = b := by
  obtain ⟨p,h⟩ := separation ha hb
  have pv : 0 < (v : ℝ) := by exact_mod_cast pos
  have sv : (v : ℝ) ≤ 10^131 := by exact_mod_cast small
  rw [rational, div_sub_one pv.ne', abs_div, abs_of_pos pv, div_lt_iff₀ pv] at h
  have h' : |(u : ℝ) - v| < 1 := h.trans (by linarith)
  have ih : |u-v| < 1 := by exact_mod_cast h'
  have eq : u = v := by rw [abs_lt] at ih; omega
  rw [eq, div_self pv.ne'] at rational
  exact (div_eq_one_iff_eq p.ne').mp rational

/-- Characterise what would still have to be proved for a positive integral
factor n. Even equality of a and b does not determine an external group. -/
theorem remaining {a b : ℝ} (ha : a ∈ Set.Icc Alo Ahi) (hb : b ∈ Set.Icc B0lo B0hi)
    (n : ℕ) : a = b * n ↔ a = b ∧ n = 1 := by
  constructor
  · intro hn
    have d := discrete ha hb (u := n) (v := 1) (by decide) (by norm_num)
      (by rw [hn, mul_div_cancel_left₀ _ (separation ha hb).1.ne']; simp)
    refine ⟨d, ?_⟩
    have t : (n : ℝ) = 1 := mul_left_cancel₀ (separation ha hb).1.ne'
      (by rw [← hn, d, mul_one])
    exact_mod_cast t
  · rintro ⟨rfl,rfl⟩
    simp

end Separation
