import TightMesh

/-! No single tail test can be removed using just these enclosures
and this truncation estimate. Constant sequences are abstract witnesses. -/
noncomputable section
namespace MissingIndex
open ExactArea TightMesh Separation
set_option maxRecDepth 9000
set_option maxHeartbeats 1500000

def passes (d : ℝ) (n : ℕ) := ∃ z : ℤ, |q n * d - z| ≤ 1 / 32

theorem monotone_q : Monotone q := by
  intro i j h
  unfold q
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (by norm_num)

/-- A different witness is chosen for every omitted index. -/
theorem indispensable (m : ℕ) (hm : 103 ≤ m) :
    ∃ a b : ℝ, a ∈ Set.Icc Alo Ahi ∧ b ∈ Set.Icc B0lo B0hi ∧
      GreenTail (a/b) (fun _ => a/b) ∧ a ≠ b ∧
      (∀ n, n ≠ m → passes (a/b) n) ∧ ¬ passes (a/b) m := by
  let d := 1 + 1 / q (m+1)
  have pq : 0 < q (m+1) := by unfold q; positivity
  have one : 1 < d := lt_add_of_pos_right _ (one_div_pos.mpr pq)
  have pd : 0 < d := by linarith
  have ha : Alo ∈ Set.Icc Alo Ahi := ⟨le_rfl, by norm_num [Alo,Ahi]⟩
  have hb : Alo / d ∈ Set.Icc B0lo B0hi := by
    constructor
    · have hq := monotone_q (show 104 ≤ m+1 by omega)
      have bound : d ≤ 1 + 1 / q 104 := add_le_add_right
        (one_div_le_one_div_of_le (by norm_num [q]) hq) _
      rw [le_div_iff₀ pd]
      exact (mul_le_mul_of_nonneg_left bound (by norm_num [B0lo] : 0 ≤ B0lo)).trans
        (by norm_num [B0lo,q,Alo])
    · rw [div_le_iff₀ pd]
      have h := mul_le_mul_of_nonneg_left one.le (by norm_num [B0hi] : 0 ≤ B0hi)
      exact le_trans (by norm_num [Alo,B0hi]) h
  have ratio : Alo / (Alo/d) = d := by
    have := (Separation.positive ha.1).ne'
    field_simp
  have bad : Alo ≠ Alo / d := fun eq => one.ne' (ratio.symm.trans
    ((div_eq_one_iff_eq (separation ha hb).1.ne').mpr eq))
  have tail : GreenTail (Alo / (Alo/d)) (fun _ => Alo / (Alo/d)) :=
    constant_tail (by rwa [ratio])
  have other : ∀ n : ℕ, n ≠ m → passes (Alo / (Alo/d)) n := by
    intro n ne
    rw [ratio]
    rcases lt_or_gt_of_ne ne with lt|gt
    · refine ⟨80^4 * 16^n, ?_⟩
      have pn : 0 < q n := by unfold q; positivity
      unfold d
      rw [integer_mesh, mul_add, mul_one, add_sub_cancel_left, mul_one_div,
        abs_of_pos (div_pos pn pq), div_le_iff₀ pq]
      have h := monotone_q (show n+2 ≤ m+1 by omega)
      rw [show q (n+2) = 256 * q n by unfold q; rw [pow_add]; ring] at h
      linarith
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show m+1 ≤ n by omega)
      refine ⟨80^4 * 16^(m+1+k) + 16^k, ?_⟩
      rw [Int.cast_add, integer_mesh]
      push_cast
      unfold d
      rw [mul_add, mul_one, mul_one_div, show q (m+1+k) = 16^k * q (m+1) by
        unfold q; rw [pow_add]; ring, mul_div_cancel_right₀ _ pq.ne', sub_self, abs_zero]
      norm_num
  refine ⟨Alo,Alo/d,ha,hb,tail,bad,other,?_⟩
  intro ok
  apply bad
  apply (tail_103 ha hb tail).mpr
  intro n hn
  by_cases e : n = m
  · subst n
    exact ok
  · exact other n e

end MissingIndex
