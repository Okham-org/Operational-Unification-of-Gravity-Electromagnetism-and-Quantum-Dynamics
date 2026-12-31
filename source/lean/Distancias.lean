import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith

/-! Reference-point distances, without a prescribed number of coordinates.
The ambient space has a real inner product. The distances must be Euclidean
chords. The input vectors are displacements from one common origin. -/
namespace Distancias
open Matrix Module
noncomputable section

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reconstruct the inner products using squared distances alone. -/
def reconstruir (a : I → ℝ) (b : I → I → ℝ) : Matrix I I ℝ :=
  Matrix.of (fun i j => (a i + a j - b i j) / 2)

theorem producto (v : I → E) :
    reconstruir (fun i => ‖v i‖ ^ 2) (fun i j => ‖v i - v j‖ ^ 2) =
      Matrix.gram ℝ v := by
  ext i j
  simp only [reconstruir, Matrix.of_apply, gram_apply, norm_sub_sq_real]
  ring

variable [Fintype I]

/-- A combination is zero iff all scalar products with the family vanish. -/
theorem mismo_nucleo (v : I → E) :
    (Matrix.gram ℝ v).mulVecLin.ker = (Fintype.linearCombination ℝ v).ker := by
  ext c
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Fintype.linearCombination_apply]
  constructor
  · intro h
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [← Matrix.star_dotProduct_gram_mulVec v c c, h, dotProduct_zero]
  · intro h
    funext i
    have e := congrArg (fun z => inner ℝ (v i) z) h
    simp only [inner_sum, inner_smul_right, inner_zero_right] at e
    simpa only [mulVec, dotProduct, gram_apply, Pi.zero_apply, mul_comm] using e

/-- Rank of the distance-derived matrix is exactly the dimension occupied. -/
theorem rango (v : I → E) :
    (reconstruir (fun i => ‖v i‖ ^ 2) (fun i j => ‖v i - v j‖ ^ 2)).rank =
      finrank ℝ (Submodule.span ℝ (Set.range v)) := by
  rw [producto, ← Matrix.finrank_range_mulVecLin, ← Fintype.range_linearCombination]
  have h := (gram ℝ v).mulVecLin.finrank_range_add_finrank_ker
  rw [mismo_nucleo] at h
  exact Nat.add_right_cancel (h.trans
    (Fintype.linearCombination ℝ v).finrank_range_add_finrank_ker.symm)

theorem cota [FiniteDimensional ℝ E] (v : I → E) :
    (reconstruir (fun i => ‖v i‖ ^ 2) (fun i j => ‖v i - v j‖ ^ 2)).rank ≤
      finrank ℝ E := by
  rw [rango]
  exact Submodule.finrank_le _

omit [Fintype I] in
/-- A finite family can be realized in the space it spans. -/
theorem alcanza (v : I → E) :
    ∃ w : I → Submodule.span ℝ (Set.range v),
      (∀ i, ‖w i‖ = ‖v i‖) ∧ ∀ i j, ‖w i - w j‖ = ‖v i - v j‖ := by
  exact ⟨fun i => ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩,
    fun _ => rfl, fun _ _ => rfl⟩

/-- A sufficient error margin for a noisy, nearly orthogonal configuration.
ε is an absolute error in SQUARED distances, in normalized units. -/
theorem separacion [FiniteDimensional ℝ E] (v : I → E) (ε : ℝ)
    (radios : ∀ i, |‖v i‖ ^ 2 - 1| ≤ ε)
    (lados : ∀ i j, i ≠ j → |‖v i - v j‖ ^ 2 - 2| ≤ ε)
    (gap : ((Fintype.card I - 1 : ℕ) : ℝ) * (3*ε/2) < 1 - ε) :
    Fintype.card I ≤ finrank ℝ E := by
  classical
  apply LinearIndependent.fintype_card_le_finrank (b := v) (R := ℝ)
  apply Matrix.linearIndependent_of_det_gram_ne_zero
  apply det_ne_zero_of_sum_row_lt_diag
  intro i
  calc
    _ ≤ ∑ _j ∈ Finset.univ.erase i, (3*ε/2) := by
      apply Finset.sum_le_sum
      intro j hj
      have ne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [gram_apply, Real.norm_eq_abs]
      have h := norm_sub_sq_real (v i) (v j)
      have hi := abs_le.mp (radios i)
      have hj' := abs_le.mp (radios j)
      have hij := abs_le.mp (lados i j ne)
      apply abs_le.mpr
      constructor <;> linarith
    _ = ((Fintype.card I - 1 : ℕ) : ℝ) * (3*ε/2) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ]
    _ < 1 - ε := gap
    _ ≤ _ := by
      rw [gram_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      linarith [(abs_le.mp (radios i)).1]

theorem tres [FiniteDimensional ℝ E] (v : Fin 3 → E) (ε : ℝ)
    (radios : ∀ i, |‖v i‖ ^ 2 - 1| ≤ ε)
    (lados : ∀ i j, i ≠ j → |‖v i - v j‖ ^ 2 - 2| ≤ ε)
    (gap : ε < 1/4) : 3 ≤ finrank ℝ E := by
  have h := separacion v ε radios lados (by norm_num; linarith)
  simpa only [Fintype.card_fin] using h

end
end Distancias
