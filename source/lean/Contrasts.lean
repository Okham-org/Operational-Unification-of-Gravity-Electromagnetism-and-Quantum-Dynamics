import Realization

noncomputable section
namespace ContrastsStudy
open Matrix Real RealizationStudy

def select (p : Fin 3 → Bool) : Matrix (Fin 3) (Fin 3) ℝ :=
  diagonal fun i => if p i then 1 else 0

/-- For arbitrary rectangular row data the tested Gram operator is positive
semidefinite, even when some observations coincide with the reference. -/
theorem gram_pairing {ι κ : Type} [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℝ) (a b : ι → ℝ) :
    ∑ i, a i * (C * Cᵀ).mulVecLin b i = (Cᵀ *ᵥ a) ⬝ᵥ (Cᵀ *ᵥ b) := by
  change a ⬝ᵥ (C * Cᵀ).mulVecLin b = _
  rw [mulVecLin_apply, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose C a]

theorem gram_minimum {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (C : Matrix ι κ ℝ) :
    (∃ v : ι → EuclideanSpace ℝ (Fin C.rank), Fits (C * Cᵀ).mulVecLin v) ∧
    (∀ (n : ℕ) (v : ι → EuclideanSpace ℝ (Fin n)),
      Fits (C * Cᵀ).mulVecLin v → C.rank ≤ n) := by
  have symm (a b : ι → ℝ) :
      ∑ i, a i * (C * Cᵀ).mulVecLin b i = ∑ i, b i * (C * Cᵀ).mulVecLin a i := by
    rw [gram_pairing, gram_pairing, dotProduct_comm]
  have pos (a : ι → ℝ) : 0 ≤ ∑ i, a i * (C * Cᵀ).mulVecLin a i := by
    rw [gram_pairing]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h := semidefinite (C * Cᵀ).mulVecLin symm pos
  rw [finrank_range_mulVecLin, rank_self_mul_transpose] at h
  obtain ⟨⟨v, hv, _⟩, lower⟩ := h
  exact ⟨⟨v, hv⟩, lower⟩

/-- Each nonzero diagonal entry contributes one dimension, regardless of
its magnitude, if the unscaled response is invertible. -/
theorem active_rank {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ) (w : ι → ℝ) (ht : T.det ≠ 0) :
    (diagonal w * T).rank = Fintype.card {i // w i ≠ 0} := by
  rw [rank_mul_eq_left_of_det_ne_zero T _ ht, rank_diagonal]

theorem select_rank (C T : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → Bool)
    (hc : C = select p * T) (ht : T.det ≠ 0) :
    C.rank = Fintype.card {i // p i = true} := by
  rw [hc, select, active_rank T _ ht]
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro i
  cases p i <;> simp

/-- Three retained labels and a fourth reading at the origin. Setting a
row to zero makes that reading coincide with the origin. -/
theorem minimum (C T : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → Bool)
    (hc : C = select p * T) (ht : T.det ≠ 0) :
    (∃ v : Fin 3 → EuclideanSpace ℝ (Fin (Fintype.card {i // p i = true})),
      Fits (C * Cᵀ).mulVecLin v) ∧
    (∀ (n : ℕ) (v : Fin 3 → EuclideanSpace ℝ (Fin n)),
      Fits (C * Cᵀ).mulVecLin v → Fintype.card {i // p i = true} ≤ n) := by
  rw [← select_rank C T p hc ht]
  exact gram_minimum C

end ContrastsStudy
end
