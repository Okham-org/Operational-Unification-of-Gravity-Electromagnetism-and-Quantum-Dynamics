import FixedPower

/-! Minimize the two-feed response on [A,B] with the additional open
constraint t < b. A lower endpoint at or below t is harmless. -/
noncomputable section
namespace ClippedPower
open FixedPower

def clipped (A B t : ℝ) : ℝ := max A (optimal B t)

theorem bounds {A B t : ℝ} (ht : 0 < t) (htB : t < B) (hAB : A ≤ B) (hB : B ≤ 1) :
    t < clipped A B t ∧ A ≤ clipped A B t ∧ clipped A B t ≤ B := by
  obtain ⟨hp,hp',_⟩ := optimal_spec ht htB hB
  exact ⟨hp.trans_le (le_max_right _ _), le_max_left _ _, max_le hAB hp'⟩

/-- Beyond the positive root the response is strictly increasing. -/
theorem beyond_root {t a b : ℝ} (ht : 0 < t) (ht' : t < 1) (hra : root t ≤ a)
    (hab : a < b) : response a t < response b t := by
  obtain ⟨hr,he⟩ := root_spec ht ht'
  have ha := hr.trans_le hra
  have ha' := ht.trans ha
  have hb' := ha'.trans hab
  have hd := sub_pos.mpr ha
  have hd' := sub_pos.mpr (ha.trans hab)
  have hc : 0 ≤ 2*a+t*a^2-3*t := by
    linarith only [he,hra,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (ht.trans hr).le hra 2) ht.le]
  have hg : 0 < b^3*(a-t+a^2*t) - a^3*(b-t+b^2*t) := by
    rw [gap]
    have h := sub_pos.mpr hab
    exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  unfold response
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos ht hg]

/-- Every other admissible transfer has strictly larger response. -/
theorem unique_min {A B b t : ℝ} (ht : 0 < t) (htb : t < b) (hAb : A ≤ b)
    (hbB : b ≤ B) (hB : B ≤ 1) (hne : b ≠ clipped A B t) :
    response (clipped A B t) t < response b t := by
  rcases le_or_gt A (optimal B t) with h|h
  · rw [clipped,max_eq_right h] at hne ⊢
    exact FixedPower.unique_min ht htb hbB hB hne
  · rw [clipped,max_eq_left h.le] at hne ⊢
    have hr : root t ≤ A := by
      by_contra! h'
      exact h.not_ge (le_min (hAb.trans hbB) h'.le)
    exact beyond_root ht (htb.trans_le (hbB.trans hB)) hr (hAb.lt_of_ne hne.symm)

theorem minimum {A B b t : ℝ} (ht : 0 < t) (htb : t < b) (hAb : A ≤ b)
    (hbB : b ≤ B) (hB : B ≤ 1) :
    response (clipped A B t) t ≤ response b t := by
  by_cases h : b = clipped A B t
  · exact le_of_eq (congrArg (fun x => response x t) h.symm)
  · exact (unique_min ht htb hAb hbB hB h).le

theorem improvement_iff {A B t : ℝ} (ht : 0 < t) (htB : t < B) (hAB : A ≤ B)
    (hB : B ≤ 1) :
    lower B t < response (clipped A B t) t ↔ optimal B t < A := by
  constructor
  · intro h
    by_contra! h'
    rw [clipped,max_eq_right h',lower] at h
    exact lt_irrefl _ h
  · intro h
    have ha := (optimal_spec ht htB hB).1.trans h
    rw [clipped,max_eq_left h.le]
    exact FixedPower.unique_min ht ha hAB hB h.ne'

theorem comparison {A B t : ℝ} (ht : 0 < t) (htB : t < B) (hAB : A ≤ B)
    (hB : B ≤ 1) : lower B t ≤ response (clipped A B t) t := by
  rcases le_or_gt A (optimal B t) with h|h
  · rw [clipped,max_eq_right h,lower]
  · exact ((improvement_iff ht htB hAB hB).mpr h).le

theorem interval_bound {A B b t : ℝ} (ht : 0 < t) (htb : t < b) (hAb : A ≤ b)
    (hbB : b ≤ B) (hB : B ≤ 1) :
    let c := clipped A B t
    t < c ∧ A ≤ c ∧ c ≤ B ∧ lower B t ≤ response c t ∧ response c t ≤ response b t := by
  obtain ⟨hc,hc',hc''⟩ := bounds ht (htb.trans_le hbB) (hAb.trans hbB) hB
  exact ⟨hc,hc',hc'',comparison ht (htb.trans_le hbB) (hAb.trans hbB) hB,
    minimum ht htb hAb hbB hB⟩

end ClippedPower
