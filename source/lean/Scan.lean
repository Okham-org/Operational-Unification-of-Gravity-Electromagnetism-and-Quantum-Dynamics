import Classification

/-!
# The dimension query after the operator has been certified

Each membership query is charged the size of the stored set. This
models an unsorted linear scan with exact equality. No instruction
timings, allocation costs or cost of certification are asserted.
-/
namespace ScanStudy
noncomputable section
open Finset ObstructionStudy

/-- Return the capped number of distinct entries and a comparison budget.
At a fourth distinct value stop before adding it to the retained set. -/
def scan (s : Finset ℝ) : List ℝ → ℕ × ℕ
  | [] => (s.card,0)
  | x :: xs =>
    let next := if x ∈ s then scan s xs else
      if 3 ≤ s.card then (4,0) else scan (insert x s) xs
    (next.1,s.card + next.2)

theorem specification (xs : List ℝ) (s : Finset ℝ) (small : s.card ≤ 3) :
    (scan s xs).1 = min 4 (s ∪ xs.toFinset).card ∧ (scan s xs).2 ≤ 3 * xs.length := by
  induction xs generalizing s with
  | nil => simp [scan,small.trans (by decide : 3 ≤ 4)]
  | cons x xs ih =>
    have eq : s ∪ (x :: xs).toFinset = insert x s ∪ xs.toFinset := by
      ext t
      simp only [mem_union,List.mem_toFinset,List.mem_cons,mem_insert]
      tauto
    rw [eq,scan,List.length_cons]
    by_cases h : x ∈ s
    · simp only [h,ite_true,insert_eq_of_mem h]
      have r := ih s small
      exact ⟨r.1,by omega⟩
    · simp only [h,ite_false]
      have c := card_insert_of_notMem h
      by_cases high : 3 ≤ s.card
      · simp only [high,ite_true]
        have lo := card_le_card (subset_union_left (s₁ := insert x s) (s₂ := xs.toFinset))
        omega
      · simp only [high,ite_false]
        have r := ih (insert x s) (by omega)
        exact ⟨r.1,by omega⟩

theorem dimension {ι : Type} [Fintype ι] (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (law : LevelLaw L) (E : ι → ℝ) (loads : ∀ i, 0 ≤ E i)
    (xs : List ℝ) (data : xs.toFinset = univ.image E) :
    IsLeast {k : ℕ | ∃ v : ι → EuclideanSpace ℝ (Fin k),
      ObservableStudy.records (ReadingStudy.signal L E) v} ((scan ∅ xs).1 - 1) ∧
    (scan ∅ xs).2 ≤ 3 * xs.length := by
  obtain ⟨value,cost⟩ := specification xs ∅ (by simp)
  rw [empty_union,data] at value
  have count : (scan ∅ xs).1 - 1 = min 3 ((univ.image E).card - 1) := by omega
  rw [count]
  exact ⟨law E loads,cost⟩

end
end ScanStudy
