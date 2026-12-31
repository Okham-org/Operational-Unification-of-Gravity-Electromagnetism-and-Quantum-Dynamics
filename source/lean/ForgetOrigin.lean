import Realization

noncomputable section
namespace ForgetOriginStudy
open Module RealizationStudy
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Translate one of the retained sites to zero. This uses no measurement
of its distance from the discarded origin. -/
def shift {n : ℕ} (v : ι → EuclideanSpace ℝ (Fin n)) (a i : ι) := v i - v a

/-- Each translation removes exactly one independent direction if the
original vectors were linearly independent. -/
theorem shifted_dimension (G : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (positive : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, x i * G x i)
    {n : ℕ} (v : ι → EuclideanSpace ℝ (Fin n))
    (hg : ∀ i j, ⟪v i, v j⟫_ℝ = entry G i j) (a : ι) :
    finrank ℝ (Submodule.span ℝ (Set.range (shift v a))) = Fintype.card ι - 1 := by
  let e : ι → ℝ := Pi.single a 1
  let S := Fintype.linearCombination ℝ v
  let T := Fintype.linearCombination ℝ (shift v a)
  have he : e ≠ 0 := by
    intro h
    have := congrFun h a
    simp [e] at this
  have inj : Function.Injective S := by
    apply LinearMap.ker_eq_bot.mp
    rw [← same_kernel G v hg, LinearMap.ker_eq_bot']
    intro x h
    by_contra ne
    have p := positive x ne
    simp [h] at p
  have se : S e = v a := by
    simp [S, e, Fintype.linearCombination_apply, Pi.single_apply]
  have te : T e = 0 := by
    simp [T, e, Fintype.linearCombination_apply, Pi.single_apply, shift]
  have step (x : ι → ℝ) : T x = S x - (∑ i, x i) • v a := by
    simp only [T, S, Fintype.linearCombination_apply, shift, smul_sub,
      Finset.sum_sub_distrib, Finset.sum_smul]
  have ker : LinearMap.ker T = Submodule.span ℝ {e} := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hx
      rw [step, sub_eq_zero] at hx
      exact ⟨∑ i, x i, inj (by rw [map_smul, se, hx])⟩
    · rintro ⟨c, rfl⟩
      rw [map_smul, te, smul_zero]
  have dim := T.finrank_range_add_finrank_ker
  rw [ker, finrank_span_singleton he, finrank_pi] at dim
  rw [← Fintype.range_linearCombination]
  exact Nat.eq_sub_of_add_eq dim

omit [Fintype ι] in
/-- Squared distances determine the Gram matrix after moving any one
retained point to zero. Competitors may have different ambient dimensions. -/
theorem shifted_gram (G : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    {m n : ℕ} (v : ι → EuclideanSpace ℝ (Fin m)) (w : ι → EuclideanSpace ℝ (Fin n))
    (hv : PairwiseFits G v) (hw : PairwiseFits G w) (a i j : ι) :
    ⟪shift v a i, shift v a j⟫_ℝ = ⟪shift w a i, shift w a j⟫_ℝ := by
  have d (r s : ι) : ‖v r - v s‖^2 = ‖w r - w s‖^2 := (hv r s).trans (hw r s).symm
  have sq : ‖(v i - v a) - (v j - v a)‖^2 = ‖(w i - w a) - (w j - w a)‖^2 := by
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, d]
  rw [norm_sub_sq_real (v i - v a) (v j - v a),
    norm_sub_sq_real (w i - w a) (w j - w a), d i a, d j a] at sq
  unfold shift
  linarith

theorem same_dimension (G : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    {m n : ℕ} (v : ι → EuclideanSpace ℝ (Fin m)) (w : ι → EuclideanSpace ℝ (Fin n))
    (hv : PairwiseFits G v) (hw : PairwiseFits G w) (a : ι) :
    finrank ℝ (Submodule.span ℝ (Set.range (shift v a))) =
    finrank ℝ (Submodule.span ℝ (Set.range (shift w a))) := by
  let H := (Matrix.gram ℝ (shift v a)).mulVecLin
  have hg (i j : ι) : ⟪shift v a i, shift v a j⟫_ℝ = entry H i j := by
    unfold entry H
    rw [← LinearMap.toMatrix'_apply, Matrix.toMatrix'_mulVecLin, Matrix.gram_apply]
  have hk (i j : ι) : ⟪shift w a i, shift w a j⟫_ℝ = entry H i j :=
    (shifted_gram G v w hv hw a i j).symm.trans (hg i j)
  exact (span_dimension H _ hg).symm.trans (span_dimension H _ hk)

/-- Keeping only the intersite distances lowers the minimum from n to n−1
in the positive definite case. The subtraction is truncated for no labels. -/
theorem forget_origin (G : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (symm : ∀ a b : ι → ℝ, (∑ i, a i * G b i) = ∑ i, b i * G a i)
    (positive : ∀ a : ι → ℝ, a ≠ 0 → 0 < ∑ i, a i * G a i) :
    (∃ v : ι → EuclideanSpace ℝ (Fin (Fintype.card ι - 1)), PairwiseFits G v) ∧
    (∀ (n : ℕ) (v : ι → EuclideanSpace ℝ (Fin n)),
      PairwiseFits G v → Fintype.card ι - 1 ≤ n) := by
  cases isEmpty_or_nonempty ι with
  | inl he =>
    exact ⟨⟨0, fun i => isEmptyElim i⟩, fun n _ _ => by simp⟩
  | inr hn =>
    obtain ⟨a⟩ := hn
    obtain ⟨v, h, hg⟩ := (realization G symm positive).1
    have dim := shifted_dimension G positive v hg a
    constructor
    · rw [← dim]
      let S := Submodule.span ℝ (Set.range (shift v a))
      let e := (stdOrthonormalBasis ℝ S).repr
      let z (i : ι) : S := ⟨shift v a i, Submodule.subset_span (Set.mem_range_self i)⟩
      refine ⟨fun i => e (z i), fun i j => ?_⟩
      rw [← map_sub, e.norm_map, ← Submodule.norm_coe, Submodule.coe_sub]
      change ‖(v i - v a) - (v j - v a)‖^2 = _
      rw [sub_sub_sub_cancel_right]
      exact h.2 i j
    · intro n w hw
      rw [← dim, same_dimension G v w h.2 hw a]
      exact (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin

end ForgetOriginStudy
end
