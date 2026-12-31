import Realization

/-!
# Dimension seen by a fixed linear family of probes

Columns of B prescribe the load patterns. The same patterns are used
to read out the response. The result concerns exact linear dependence,
not numerical rank or an independently chosen observation operator.
-/

namespace FixedProbeStudy
noncomputable section
open RealizationStudy Module
open scoped Matrix InnerProductSpace

variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
variable (B : (α → ℝ) →ₗ[ℝ] (ι → ℝ)) (G : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))

/-- The measured operator is the pullback of G by the prescribed probes. -/
def observed : (α → ℝ) →ₗ[ℝ] (α → ℝ) :=
  (LinearMap.toMatrix' B).transpose.mulVecLin.comp (G.comp B)

theorem pairing (x y : α → ℝ) :
    (∑ a, x a * observed B G y a) = ∑ i, B x i * G (B y) i := by
  change x ⬝ᵥ ((LinearMap.toMatrix' B)ᵀ *ᵥ G (B y)) = (B x) ⬝ᵥ G (B y)
  rw [Matrix.dotProduct_transpose_mulVec, LinearMap.toMatrix'_mulVec, dotProduct_comm]

theorem symmetric (symm : ∀ a b : ι → ℝ, (∑ i, a i * G b i) = ∑ i, b i * G a i)
    (x y : α → ℝ) :
    (∑ a, x a * observed B G y a) = ∑ a, y a * observed B G x a := by
  rw [pairing, pairing, symm]

theorem semipositive (pos : ∀ a : ι → ℝ, a ≠ 0 → 0 < ∑ i, a i * G a i)
    (x : α → ℝ) : 0 ≤ ∑ a, x a * observed B G x a := by
  rw [pairing]
  by_cases z : B x = 0
  · simp [z]
  · exact (pos _ z).le

/-- A nonzero load pattern has positive quadratic response. A redundant
combination produces exactly the zero pattern for every such G. -/
theorem kernel_eq (pos : ∀ a : ι → ℝ, a ≠ 0 → 0 < ∑ i, a i * G a i) :
    LinearMap.ker (observed B G) = LinearMap.ker B := by
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro h
    by_contra ne
    have strict := pos (B x) ne
    rw [← pairing B G x x,h] at strict
    simp at strict
  · intro h
    simp [observed,h]

theorem rank_eq (pos : ∀ a : ι → ℝ, a ≠ 0 → 0 < ∑ i, a i * G a i) :
    finrank ℝ (LinearMap.range (observed B G)) = finrank ℝ (LinearMap.range B) := by
  have eq := (observed B G).finrank_range_add_finrank_ker
  rw [kernel_eq B G pos] at eq
  exact Nat.add_right_cancel (eq.trans B.finrank_range_add_finrank_ker.symm)

/-- Fits includes squared distances from the distinguished origin.
The attainable lower bound depends on B alone. -/
theorem realization (symm : ∀ a b : ι → ℝ, (∑ i, a i * G b i) = ∑ i, b i * G a i)
    (pos : ∀ a : ι → ℝ, a ≠ 0 → 0 < ∑ i, a i * G a i) :
    (∃ v : α → EuclideanSpace ℝ (Fin (finrank ℝ (LinearMap.range B))),
      Fits (observed B G) v ∧ ∀ i j, ⟪v i, v j⟫_ℝ = entry (observed B G) i j) ∧
    (∀ (n : ℕ) (v : α → EuclideanSpace ℝ (Fin n)), Fits (observed B G) v →
      finrank ℝ (LinearMap.range B) ≤ n) := by
  rw [← rank_eq B G pos]
  exact semidefinite _ (symmetric B G symm) (semipositive B G pos)

/-- The set of dimensions admitting an origin-preserving realization
has a least element even for an empty family or a zero protocol. -/
theorem minimum (symm : ∀ a b : ι → ℝ, (∑ i, a i * G b i) = ∑ i, b i * G a i)
    (pos : ∀ a : ι → ℝ, a ≠ 0 → 0 < ∑ i, a i * G a i) :
    IsLeast {n : ℕ | ∃ v : α → EuclideanSpace ℝ (Fin n), Fits (observed B G) v}
      (finrank ℝ (LinearMap.range B)) := by
  obtain ⟨⟨v,h,_⟩,bound⟩ := realization B G symm pos
  refine ⟨⟨v,h⟩,?_⟩
  rintro n ⟨w,hw⟩
  exact bound n w hw

/-- Centered probes need no extra point. Without centering the same
minimum need not hold for pairwise distances alone. -/
theorem centered_minimum (symm : ∀ a b : ι → ℝ, (∑ i, a i * G b i) = ∑ i, b i * G a i)
    (pos : ∀ a : ι → ℝ, a ≠ 0 → 0 < ∑ i, a i * G a i)
    (center : B (fun _ => 1) = 0) :
    IsLeast {n : ℕ | ∃ v : α → EuclideanSpace ℝ (Fin n), PairwiseFits (observed B G) v}
      (finrank ℝ (LinearMap.range B)) := by
  have zero : observed B G (fun _ => 1) = 0 := by simp [observed,center]
  obtain ⟨⟨v,h,_⟩,bound⟩ :=
    centered _ (symmetric B G symm) (semipositive B G pos) zero
  rw [← rank_eq B G pos]
  refine ⟨⟨v,h⟩,?_⟩
  rintro n ⟨w,hw⟩
  exact bound n w hw

end
end FixedProbeStudy
