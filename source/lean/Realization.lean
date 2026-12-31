import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith

noncomputable section
namespace RealizationStudy
open Module
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The measured response at i to a unit perturbation at j. -/
def entry (G : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (i j : ι) : ℝ := G (Pi.single j 1) i

/-- Pairwise squared separations alone, with no external reference point. -/
def PairwiseFits (G : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) {n : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i j, ‖v i - v j‖^2 = entry G i i + entry G j j - 2 * entry G i j

/-- The reference point is fixed at zero. Its squared distances to the
indexed sites supply the diagonal. -/
def Fits (G : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) {n : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i, ‖v i‖^2 = entry G i i) ∧ PairwiseFits G v

omit [Fintype ι] in
theorem fits_iff (G : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) {n : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin n)) :
    Fits G v ↔ ∀ i j, ⟪v i, v j⟫_ℝ = entry G i j := by
  constructor
  · intro h i j
    have e := h.2 i j
    rw [norm_sub_sq_real, h.1 i, h.1 j] at e
    linarith
  intro h
  have diag (i : ι) : ‖v i‖^2 = entry G i i :=
    (real_inner_self_eq_norm_sq _).symm.trans (h i i)
  refine ⟨diag, fun i j => ?_⟩
  rw [norm_sub_sq_real, diag, diag, h]
  linarith

theorem entry_symm (G : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (symm : ∀ a b : ι → ℝ, (∑ i, a i * G b i) = ∑ i, b i * G a i)
    (i j : ι) : entry G i j = entry G j i := by
  simpa [entry, Pi.single_apply] using symm (Pi.single i 1) (Pi.single j 1)

theorem matrix_psd (G : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (symm : ∀ a b : ι → ℝ, (∑ i, a i * G b i) = ∑ i, b i * G a i)
    (nonnegative : ∀ a : ι → ℝ, 0 ≤ ∑ i, a i * G a i) :
    (LinearMap.toMatrix' G).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · apply Matrix.ext
    intro i j
    rw [Matrix.conjTranspose_apply, star_trivial]
    exact entry_symm G symm j i
  · intro x
    rw [LinearMap.toMatrix'_mulVec, star_trivial]
    exact nonnegative x

/-- First obtain a Euclidean factor of unspecified dimension. -/
theorem factor (G : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (symm : ∀ a b : ι → ℝ, (∑ i, a i * G b i) = ∑ i, b i * G a i)
    (nonnegative : ∀ a : ι → ℝ, 0 ≤ ∑ i, a i * G a i) :
    ∃ (m : ℕ) (v : ι → EuclideanSpace ℝ (Fin m)),
      ∀ i j, ⟪v i, v j⟫_ℝ = entry G i j := by
  obtain ⟨m, w, hw⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp
    (matrix_psd G symm nonnegative)
  refine ⟨m, fun i => WithLp.toLp 2 (fun k => w k i), fun i j => ?_⟩
  rw [PiLp.inner_apply]
  have h : (LinearMap.toMatrix' G) i j = _ :=
    congrArg (fun M : Matrix ι ι ℝ => M i j) hw
  change _ = (LinearMap.toMatrix' G) i j
  rw [h, Matrix.sum_apply]
  simp [Matrix.vecMulVec_apply, mul_comm]

/-- Every realization has the same null directions as its Gram operator.
This accounts for coincident sites and linearly dependent probes. -/
theorem same_kernel (G : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) {n : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin n))
    (hg : ∀ i j, ⟪v i, v j⟫_ℝ = entry G i j) :
    LinearMap.ker G = LinearMap.ker (Fintype.linearCombination ℝ v) := by
  let S := Fintype.linearCombination ℝ v
  have hm : Matrix.gram ℝ v = LinearMap.toMatrix' G := Matrix.ext hg
  have bil (x y : ι → ℝ) : ∑ i, x i * G y i = ⟪S x, S y⟫_ℝ := by
    have h := Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) v x y
    rw [hm, LinearMap.toMatrix'_mulVec, star_trivial] at h
    simpa only [S, Fintype.linearCombination_apply, dotProduct] using h
  ext x
  change G x = 0 ↔ S x = 0
  constructor
  · intro z
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [← bil, z]
    simp
  intro z
  funext i
  have h := bil (Pi.single i 1) x
  rw [z, inner_zero_right] at h
  simpa [Pi.single_apply] using h

theorem span_dimension (G : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) {n : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin n))
    (hg : ∀ i j, ⟪v i, v j⟫_ℝ = entry G i j) :
    finrank ℝ (LinearMap.range G) = finrank ℝ (Submodule.span ℝ (Set.range v)) := by
  have h := G.finrank_range_add_finrank_ker
  rw [same_kernel G v hg] at h
  rw [← Fintype.range_linearCombination]
  exact Nat.add_right_cancel (h.trans
    (Fintype.linearCombination ℝ v).finrank_range_add_finrank_ker.symm)

theorem lower_bound (G : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (n : ℕ)
    (v : ι → EuclideanSpace ℝ (Fin n)) (hf : Fits G v) :
    finrank ℝ (LinearMap.range G) ≤ n := by
  rw [span_dimension G v ((fits_iff G v).mp hf)]
  exact (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin

/-- Discard unused directions by an isometry of the span onto a standard
Euclidean coordinate space. The lower bound refers only to the distances. -/
theorem semidefinite (G : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (symm : ∀ a b : ι → ℝ, (∑ i, a i * G b i) = ∑ i, b i * G a i)
    (nonnegative : ∀ a : ι → ℝ, 0 ≤ ∑ i, a i * G a i) :
    (∃ v : ι → EuclideanSpace ℝ (Fin (finrank ℝ (LinearMap.range G))),
      Fits G v ∧ ∀ i j, ⟪v i, v j⟫_ℝ = entry G i j) ∧
    (∀ (n : ℕ) (v : ι → EuclideanSpace ℝ (Fin n)), Fits G v →
      finrank ℝ (LinearMap.range G) ≤ n) := by
  refine ⟨?_, lower_bound G⟩
  obtain ⟨m, w, hw⟩ := factor G symm nonnegative
  rw [span_dimension G w hw]
  let S := Submodule.span ℝ (Set.range w)
  let e := (stdOrthonormalBasis ℝ S).repr
  let z (i : ι) : S := ⟨w i, Submodule.subset_span (Set.mem_range_self i)⟩
  have eq (i j : ι) : ⟪e (z i), e (z j)⟫_ℝ = entry G i j := by
    rw [e.inner_map_map, Submodule.coe_inner]
    exact hw i j
  exact ⟨fun i => e (z i), (fits_iff G _).mpr eq, eq⟩

omit [DecidableEq ι] in
theorem full_rank (G : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (positive : ∀ a : ι → ℝ, a ≠ 0 → 0 < ∑ i, a i * G a i) :
    finrank ℝ (LinearMap.range G) = Fintype.card ι := by
  have inj : Function.Injective G := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro a ha
    by_contra ne
    have h := positive a ne
    simp [ha] at h
  rw [LinearMap.finrank_range_of_inj inj, finrank_pi]

/-- With positive definite response there is one independent direction
for each free site. The origin is a further, distinguished point. -/
theorem realization (G : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (symm : ∀ a b : ι → ℝ, (∑ i, a i * G b i) = ∑ i, b i * G a i)
    (positive : ∀ a : ι → ℝ, a ≠ 0 → 0 < ∑ i, a i * G a i) :
    (∃ v : ι → EuclideanSpace ℝ (Fin (Fintype.card ι)),
      Fits G v ∧ ∀ i j, ⟪v i, v j⟫_ℝ = entry G i j) ∧
    (∀ (n : ℕ) (v : ι → EuclideanSpace ℝ (Fin n)), Fits G v → Fintype.card ι ≤ n) := by
  have hx : ∀ a : ι → ℝ, 0 ≤ ∑ i, a i * G a i := by
    intro a
    by_cases h : a = 0
    · simp [h]
    · exact (positive a h).le
  rw [← full_rank G positive]
  exact semidefinite G symm hx

theorem row_zero (G : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (center : G (fun _ => 1) = 0) (i : ι) : ∑ j, entry G i j = 0 := by
  have h := congrFun ((LinearMap.toMatrix'_mulVec G (fun _ => 1)).trans center) i
  simpa [Matrix.mulVec, dotProduct, LinearMap.toMatrix'_apply, entry] using h

/-- Pairwise distances recover the complete Gram matrix if both the target
and the proposed coordinates are centered. No extra point is measured. -/
theorem centered_fits (G : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (center : G (fun _ => 1) = 0) {n : ℕ} (v : ι → EuclideanSpace ℝ (Fin n))
    (hv : ∑ i, v i = 0) (hf : PairwiseFits G v) : Fits G v := by
  refine ⟨?_, hf⟩
  intro i
  let : Nonempty ι := ⟨i⟩
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  let z (j : ι) := ‖v j‖^2 - entry G j j
  have rows (a : ι) : (Fintype.card ι : ℝ) * z a + ∑ j, z j = 0 := by
    have eq (b : ι) : z a + z b = 2 * (⟪v a, v b⟫_ℝ - entry G a b) := by
      have h := hf a b
      rw [norm_sub_sq_real] at h
      unfold z
      linarith
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun b _ => eq b)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_sub_distrib (f := fun j => ⟪v a, v j⟫_ℝ),
      ← inner_sum, hv, inner_zero_right,
      row_zero G center] at h
    simpa only [sub_zero, mul_zero] using h
  have common (j : ι) : z j = z i :=
    mul_left_cancel₀ hN (add_right_cancel ((rows j).trans (rows i).symm))
  have s : ∑ j, z j = (Fintype.card ι : ℝ) * z i := by
    rw [Finset.sum_congr rfl fun j _ => common j, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  have h := rows i
  rw [s] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (Fintype.card ι : ℝ) * z i = 0 by
    linarith only [h])).resolve_left hN)

theorem centered_bound (G : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (center : G (fun _ => 1) = 0) (n : ℕ) (v : ι → EuclideanSpace ℝ (Fin n))
    (hf : PairwiseFits G v) : finrank ℝ (LinearMap.range G) ≤ n := by
  let m := (Fintype.card ι : ℝ)⁻¹ • ∑ i, v i
  let w (i : ι) := v i - m
  have zero : ∑ i, w i = 0 := by
    cases isEmpty_or_nonempty ι with
    | inl he => simp
    | inr hn =>
      have hN : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
      unfold w
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hN, sub_self]
  apply lower_bound G n w
  apply centered_fits G center w zero
  intro i j
  simpa only [w, sub_sub_sub_cancel_right] using hf i j

theorem centered (G : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (symm : ∀ a b : ι → ℝ, (∑ i, a i * G b i) = ∑ i, b i * G a i)
    (nonnegative : ∀ a : ι → ℝ, 0 ≤ ∑ i, a i * G a i)
    (center : G (fun _ => 1) = 0) :
    (∃ v : ι → EuclideanSpace ℝ (Fin (finrank ℝ (LinearMap.range G))),
      PairwiseFits G v ∧ ∀ i j, ⟪v i, v j⟫_ℝ = entry G i j) ∧
    (∀ (n : ℕ) (v : ι → EuclideanSpace ℝ (Fin n)), PairwiseFits G v →
      finrank ℝ (LinearMap.range G) ≤ n) := by
  obtain ⟨v, h, k⟩ := (semidefinite G symm nonnegative).1
  exact ⟨⟨v, h.2, k⟩, centered_bound G center⟩

end RealizationStudy
end
