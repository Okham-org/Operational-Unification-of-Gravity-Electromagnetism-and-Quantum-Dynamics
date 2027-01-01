import Mathlib

/-! A common transfer efficiency is a testable restriction.
The receiver law, shared units and interval error model are hypotheses. -/
noncomputable section
namespace Receiver

/-- Scalar anchors allow an exact common choice when every lower endpoint
lies below every upper endpoint. The diagonal tests cover empty intervals. -/
theorem one_anchor {ι : Type} [Fintype ι] [Nonempty ι] (lo hi : ι → ℝ) :
    (∃ k : ℝ, ∀ i, lo i ≤ k ∧ k ≤ hi i) ↔ ∀ i j, lo i ≤ hi j := by
  constructor
  · rintro ⟨k,h⟩ i j
    exact (h i).1.trans (h j).2
  · intro h
    obtain ⟨i,_,top⟩ := Finset.exists_max_image Finset.univ lo Finset.univ_nonempty
    exact ⟨lo i,fun j => ⟨top j (Finset.mem_univ _),h i j⟩⟩

/-- Exact received energy varies within [a,b]. The geometric mass change
is observed within [u,v]. The response k is nonnegative. -/
theorem slope {k a b u v : ℝ} (hk : 0 ≤ k) (ha : 0 < a) (hab : a ≤ b) (huv : u ≤ v) :
    (∃ E, (a ≤ E ∧ E ≤ b) ∧ u ≤ k*E ∧ k*E ≤ v) ↔ u/b ≤ k ∧ k ≤ v/a := by
  rw [div_le_iff₀ (ha.trans_le hab),le_div_iff₀ ha]
  constructor
  · rintro ⟨E,⟨he,hf⟩,hu,hv⟩
    exact ⟨hu.trans (mul_le_mul_of_nonneg_left hf hk),
      (mul_le_mul_of_nonneg_left he hk).trans hv⟩
  rintro ⟨hl,hh⟩
  rcases hk.eq_or_lt with hz|hp
  · subst k
    exact ⟨a,⟨le_rfl,hab⟩,by simpa using hl,hh⟩
  refine ⟨max a (u/k),⟨le_max_left _ _,max_le hab ((div_le_iff₀ hp).mpr ?_)⟩,?_,?_⟩
  · rwa [mul_comm]
  · rw [mul_comm,← div_le_iff₀ hp]
    exact le_max_right _ _
  · rw [mul_comm,← le_div_iff₀ hp]
    exact max_le ((le_div_iff₀ hp).mpr (by rwa [mul_comm])) (div_le_div_of_nonneg_right huv hk)

/-- Two sent energies 1 and 2, nominal responses 4/5 and 9/5.
One stable product p = k * efficiency must fit both. -/
def shared (ε : ℝ) : Prop :=
  ∃ p : ℝ, 0 ≤ p ∧ |4/5-p| ≤ ε ∧ |9/5-2*p| ≤ ε

theorem pulse_threshold (ε : ℝ) : shared ε ↔ 1/15 ≤ ε := by
  constructor
  · rintro ⟨p,_,h₁,h₂⟩
    rw [abs_le] at h₁ h₂
    linarith
  · intro h
    refine ⟨13/15,by norm_num,?_,?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

theorem separate_efficiencies :
    (∃ a b : ℝ, a ∈ Set.Icc (0:ℝ) 1 ∧ b ∈ Set.Icc (0:ℝ) 1 ∧
        4/5 = 1*a ∧ 9/5 = 1*b*2) ∧ ¬shared (3/100) := by
  rw [pulse_threshold]
  exact ⟨⟨4/5,9/10,by norm_num [Set.mem_Icc]⟩,by norm_num⟩

#print axioms one_anchor
#print axioms slope
#print axioms pulse_threshold
#print axioms separate_efficiencies
end Receiver
