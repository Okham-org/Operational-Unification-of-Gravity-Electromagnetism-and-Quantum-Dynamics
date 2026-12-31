import Realization
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Observable ranks on one fixed four-cycle

Each vertex of the cycle has a unit conductance to the same grounded
reference. The operator L and its inverse K stay fixed. The observation
uses three nonconstant response modes with independently chosen weights.
The rank of their centered Gram matrix is an observable dimension.
The four-dimensional response of the full operator is unchanged.
-/

namespace ModesStudy
noncomputable section

open Matrix Real

abbrev Site := Fin 4
abbrev Mat := Matrix Site Site ℝ

/-- Unit links around the cycle and one unit link to ground at each site. -/
def L : Mat := !![3, -1, 0, -1; -1, 3, -1, 0; 0, -1, 3, -1; -1, 0, -1, 3]

def K : Mat := !![7/15, 1/5, 2/15, 1/5;
                  1/5, 7/15, 1/5, 2/15;
                  2/15, 1/5, 7/15, 1/5;
                  1/5, 2/15, 1/5, 7/15]

/-- The columns sample cosine, sine, the alternating mode and the constant
at the four quarter turns in cyclic order. -/
def H : Mat := !![1, 0, 1, 1; 0, 1, -1, 1; -1, 0, 1, 1; 0, -1, -1, 1]

/-- The two weights multiply the first harmonic pair and the alternating
mode. The constant mode is omitted. -/
def mix (a b : ℝ) : Mat :=
  !![a+b, -b, b-a, -b; -b, a+b, -b, b-a;
     b-a, -b, a+b, -b; -b, b-a, -b, a+b]

def R (q : ℝ) : Mat := mix (1-q) q

theorem inverse : L * K = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [L, K, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

theorem full_rank : K.rank = 4 := by
  rw [Matrix.rank_of_det_ne_zero (Matrix.det_ne_zero_of_left_inverse inverse)]
  exact Fintype.card_fin 4

theorem modes_independent : H.det ≠ 0 := by
  let B : Mat := !![1/2, 0, -1/2, 0; 0, 1/2, 0, -1/2;
                    1/4, -1/4, 1/4, -1/4; 1/4, 1/4, 1/4, 1/4]
  apply Matrix.det_ne_zero_of_left_inverse (B := B)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [H, B, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

theorem operator_spectrum :
    L * H = H * Matrix.diagonal ![3, 3, 5, 1] := by
  ext i j
  rw [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    norm_num [L, H, Matrix.mul_apply, Fin.sum_univ_four]

theorem response_spectrum :
    K * H = H * Matrix.diagonal ![1/3, 1/3, 1/5, 1] := by
  ext i j
  rw [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    norm_num [K, H, Matrix.mul_apply, Fin.sum_univ_four]

theorem observed_spectrum (q : ℝ) :
    R q * H = H * Matrix.diagonal ![2*(1-q), 2*(1-q), 4*q, 0] := by
  ext i j
  rw [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    norm_num [R, mix, H, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Count the retained harmonics, including their multiplicities. -/
theorem rank_formula (q : ℝ) :
    (R q).rank = if q = 0 then 2 else if q = 1 then 1 else 3 := by
  rw [← Matrix.rank_mul_eq_left_of_det_ne_zero H (R q) modes_independent,
      observed_spectrum, Matrix.rank_mul_eq_right_of_det_ne_zero H _ modes_independent,
      Matrix.rank_diagonal, Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_four]
  by_cases z : q = 0
  · subst q
    norm_num
  by_cases o : q = 1
  · subst q
    norm_num
  have hn : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm o)
  simp [hn, z, o]

theorem observed_ranks (q : ℝ) (hq : 0 < q) (h1 : q < 1) :
    (R 0).rank = 2 ∧ (R q).rank = 3 ∧ (R 1).rank = 1 := by
  simp [rank_formula, hq.ne', h1.ne]

theorem centered (q : ℝ) : (R q).mulVecLin (fun _ => 1) = 0 := by
  funext i
  fin_cases i <;>
    norm_num [R, mix, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      <;> ring

/-- This is exactly the range dimension of the observed operator. -/
theorem observed_dimension (q : ℝ) :
    Module.finrank ℝ (LinearMap.range (R q).mulVecLin) =
      if q = 0 then 2 else if q = 1 then 1 else 3 := by
  rw [Matrix.finrank_range_mulVecLin, rank_formula]

/-- The full quadratic energy is the sum of four grounded-site and four
cyclic edge contributions. The factor one half is omitted. -/
theorem energy (v : Site → ℝ) :
    (∑ i, v i * L.mulVec v i) = (∑ i, (v i)^2) + (v 0-v 1)^2 +
      (v 1-v 2)^2 + (v 2-v 3)^2 + (v 3-v 0)^2 := by
  norm_num [L, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

theorem positive (v : Site → ℝ) (hv : v ≠ 0) : 0 < ∑ i, v i * L.mulVec v i := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  have hp : 0 < ∑ j, (v j)^2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  rw [energy]
  linarith only [hp, sq_nonneg (v 0-v 1), sq_nonneg (v 1-v 2),
    sq_nonneg (v 2-v 3), sq_nonneg (v 3-v 0)]

/-- A variable observation map acting on the fixed response. -/
def observation (q : ℝ) : Mat :=
  mix (sqrt (3*(1-q)/2)) (sqrt (5*q/4))

theorem mix_symmetric (a b : ℝ) : (mix a b)ᵀ = mix a b := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem mix_response (a b : ℝ) :
    mix a b * K = mix (a/3) (b/5) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [mix, K, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem compose_mix (a b c d : ℝ) :
    mix a b * mix c d = mix (2*a*c) (4*b*d) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [mix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- The loading law is unchanged. The new Gram matrix comes from observing
the same K through a chosen family of filters. -/
theorem filtered_response (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    observation q * K * (observation q)ᵀ = R q := by
  unfold observation R
  rw [mix_symmetric, mix_response, compose_mix]
  have h : 0 ≤ 3*(1-q)/2 := by linarith
  have g : 0 ≤ 5*q/4 := by linarith
  congr 1
  · nlinarith only [sq_sqrt h]
  · nlinarith only [sq_sqrt g]

/-- Rows of a concrete point realization, with two independently adjustable
amplitudes. The three columns are exactly the nonconstant modes of H. -/
def features (a b : ℝ) : Matrix Site (Fin 3) ℝ :=
  !![a, 0, b; 0, a, -b; -a, 0, b; 0, -a, -b]

def points (q : ℝ) := features (sqrt (1-q)) (sqrt q)

theorem feature_gram (a b : ℝ) :
    features a b * (features a b)ᵀ = mix (a^2) (b^2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [features, mix, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem gram (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    points q * (points q)ᵀ = R q := by
  unfold points R
  rw [feature_gram, sq_sqrt (sub_nonneg.mpr h1), sq_sqrt h0]

theorem span_dimension (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (points q).row)) = (R q).rank := by
  rw [finrank_span_range_row, ← gram q h0 h1, Matrix.rank_self_mul_transpose]

theorem centered_points (q : ℝ) : ∑ i, (points q).row i = 0 := by
  rw [Fin.sum_univ_four]
  funext j
  fin_cases j <;> norm_num [points, features, Matrix.row]

theorem unit_diagonal (q : ℝ) (i : Site) : R q i i = 1 := by
  fin_cases i <;> norm_num [R, mix]

theorem tetrahedron (i j : Site) (h : i ≠ j) : R (1/3) i j = -1/3 := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num [R, mix]

theorem two_pairs :
    (points 1).row 0 = (points 1).row 2 ∧
    (points 1).row 1 = (points 1).row 3 ∧
    (points 1).row 0 ≠ (points 1).row 1 := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> norm_num [points, features, Matrix.row]
  · funext i
    fin_cases i <;> norm_num [points, features, Matrix.row]
  · intro h
    have eq := congrFun h 2
    norm_num [points, features, Matrix.row] at eq

/-- The arithmetic mean is removed from the unfiltered data. This differs
from dropping additional modes by assigning zero observation weights. -/
def centering : Mat := mix (1/2) (1/4)

theorem subtract_mean (v : Site → ℝ) (i : Site) :
    centering.mulVec v i = v i - (∑ j, v j)/4 := by
  rw [Fin.sum_univ_four]
  fin_cases i <;>
    norm_num [centering, mix, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

theorem centered_response :
    centering * K * centering = (13/60 : ℝ) • R (3/13) := by
  rw [centering, mix_response, compose_mix]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [mix, R]

theorem unfiltered_centered_rank : (centering * K * centering).rank = 3 := by
  rw [centered_response, Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (show (13/60 : ℝ) ≠ 0 by norm_num)), rank_formula]
  norm_num

/-- Linear maps for comparison with the general response theorems. -/
def operator := L.mulVecLin
def response := K.mulVecLin

theorem operator_symmetric (a b : Site → ℝ) :
    (∑ i, a i * operator b i) = ∑ i, b i * operator a i := by
  have h : Lᵀ = L := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  change a ⬝ᵥ L.mulVec b = b ⬝ᵥ L.mulVec a
  rw [dotProduct_mulVec, ← mulVec_transpose, h, dotProduct_comm]

theorem operator_positive (a : Site → ℝ) (ha : a ≠ 0) :
    0 < ∑ i, a i * operator a i := positive a ha

theorem solves (a : Site → ℝ) : operator (response a) = a := by
  change L.mulVec (K.mulVec a) = _
  rw [mulVec_mulVec, inverse, one_mulVec]

theorem recover (a : Site → ℝ) : response (operator a) = a := by
  have h : K * L = 1 := mul_eq_one_comm.mp inverse
  change K.mulVec (L.mulVec a) = _
  rw [mulVec_mulVec, h, one_mulVec]

theorem observed_symmetric (q : ℝ) (a b : Site → ℝ) :
    (∑ i, a i * (R q).mulVecLin b i) = ∑ i, b i * (R q).mulVecLin a i := by
  have h : (R q)ᵀ = R q := mix_symmetric _ _
  change a ⬝ᵥ (R q).mulVec b = b ⬝ᵥ (R q).mulVec a
  rw [dotProduct_mulVec, ← mulVec_transpose, h, dotProduct_comm]

theorem observed_nonnegative (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (a : Site → ℝ) :
    0 ≤ ∑ i, a i * (R q).mulVecLin a i := by
  change 0 ≤ a ⬝ᵥ (R q).mulVec a
  rw [← gram q h0 h1, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem realized_entry (q : ℝ) (i j : Site) :
    RealizationStudy.entry (R q).mulVecLin i j = R q i j := by
  rw [RealizationStudy.entry, Matrix.mulVecLin_apply, mulVec_single_one]
  rfl

theorem distance_iff (q : ℝ) {n : ℕ} (v : Site → EuclideanSpace ℝ (Fin n)) :
    RealizationStudy.PairwiseFits (R q).mulVecLin v ↔
      ∀ i j, ‖v i - v j‖^2 = 2 - 2*R q i j := by
  unfold RealizationStudy.PairwiseFits
  simp only [realized_entry, unit_diagonal, one_add_one_eq_two]

def dimension (q : ℝ) : ℕ := if q = 0 then 2 else if q = 1 then 1 else 3

/-- Minimal Euclidean coordinate count for the observed pairwise distances,
with no prescribed origin or centering condition on competing coordinates. -/
theorem minimum_dimension (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (∃ v : Site → EuclideanSpace ℝ (Fin (dimension q)),
      ∀ i j, ‖v i - v j‖^2 = 2 - 2*R q i j) ∧
    (∀ (n : ℕ) (v : Site → EuclideanSpace ℝ (Fin n)),
      (∀ i j, ‖v i - v j‖^2 = 2 - 2*R q i j) → dimension q ≤ n) := by
  have h := RealizationStudy.centered (R q).mulVecLin
    (observed_symmetric q) (observed_nonnegative q h0 h1) (centered q)
  have he : Module.finrank ℝ (LinearMap.range (R q).mulVecLin) = dimension q :=
    observed_dimension q
  rw [he] at h
  obtain ⟨⟨v, hv, _⟩, bound⟩ := h
  exact ⟨⟨v, (distance_iff q v).mp hv⟩, fun n w hw => bound n w ((distance_iff q w).mpr hw)⟩

theorem tetrahedron_distance (i j : Site) (h : i ≠ j) :
    2 - 2*R (1/3) i j = 8/3 := by
  rw [tetrahedron i j h]
  norm_num

end
end ModesStudy
