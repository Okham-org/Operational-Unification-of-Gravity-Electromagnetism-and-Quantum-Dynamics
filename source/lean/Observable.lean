import Profile
import Interaction
import DimensionLaw
import Contrasts

/-!
# Minimum Euclidean dimension of the observed clock profiles

All sites use the same three readings. At a fixed calibration the
target data are the pairwise Euclidean distances of the readings.
The choice of readings and the metric are additional measurement rules.
The site set has no supplied coordinates, directions or dimension.
-/

namespace ObservableStudy
noncomputable section
open Real Matrix GeometryStudy ReadingStudy CouplingStudy InteractionStudy
open TransformStudy RealizationStudy DimensionLawStudy

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem test_direction (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (sy : ∀ a b : ι → ℝ, (∑ i, a i * L b i) = ∑ i, b i * L a i)
    (pos : ∀ w : ι → ℝ, w ≠ 0 → 0 < ∑ i, w i * L w i)
    (E : ι → ℝ) (loads : ∀ i, 0 ≤ E i) (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) :
    HasDerivWithinAt (fun t : ℝ => clocks L (E + t • v)) (-(responseGram L E v))
      (Set.Ici 0) 0 := by
  have hd : HasDerivWithinAt (fun t : ℝ => E + t • v) v (Set.Ici 0) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add E).hasDerivWithinAt
      (s := Set.Ici 0)
  have incl : Set.MapsTo (fun t : ℝ => E + t • v) (Set.Ici 0) {B | ∀ i, 0 ≤ B i} :=
    fun _ ht i => add_nonneg (loads i) (mul_nonneg ht (hv i))
  exact (measured L sy pos E loads).comp_hasDerivWithinAt_of_eq 0 hd incl (by simp)

def displacements (y : ι → Fin 3 → ℝ) (a : ι) : Matrix ι (Fin 3) ℝ :=
  Matrix.of fun i => y i - y a

def records (y : ι → Fin 3 → ℝ) {k : ℕ} (v : ι → EuclideanSpace ℝ (Fin k)) : Prop :=
  ∀ i j, ‖v i - v j‖^2 = ∑ h, (y i h - y j h)^2

theorem squared (y : ι → Fin 3 → ℝ) (a i j : ι) :
    let C := displacements y a
    let G := (C * Cᵀ).mulVecLin
    entry G i i + entry G j j - 2*entry G i j = ∑ h, (y i h - y j h)^2 := by
  dsimp only
  simp only [entry,mulVecLin_apply,mulVec_single_one, col_apply,Matrix.mul_apply,
    transpose_apply, displacements, of_apply,Pi.sub_apply,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro h _
  ring

theorem exact_dimension (y : ι → Fin 3 → ℝ) (a : ι) :
    IsLeast {k : ℕ | ∃ v : ι → EuclideanSpace ℝ (Fin k), records y v}
      (displacements y a).rank := by
  let C := displacements y a
  obtain ⟨⟨v,hv⟩,lo⟩ := ContrastsStudy.gram_minimum C
  refine ⟨⟨v,fun i j => (hv.2 i j).trans (squared y a i j)⟩, ?_⟩
  rintro k ⟨w,hw⟩
  apply lo k (fun i => w i - w a)
  constructor
  · intro i
    rw [hw i a, ← squared y a i a]
    have z (j : ι) : entry (C*Cᵀ).mulVecLin j a = 0 := by
      simp only [entry,mulVecLin_apply,mulVec_single_one,col_apply,Matrix.mul_apply,
        transpose_apply,C,displacements,of_apply,Pi.sub_apply,sub_self,mul_zero,Finset.sum_const_zero]
    change entry (C*Cᵀ).mulVecLin i i + entry (C*Cᵀ).mulVecLin a a -
      2 * entry (C*Cᵀ).mulVecLin i a = _
    rw [z a,z i]
    ring
  · intro i j
    rw [sub_sub_sub_cancel_right]
    exact (hw i j).trans (squared y a i j).symm

variable {r : ℝ} (cap : r * Fintype.card ι < 1)
variable (E : ι → ℝ) (loads : ∀ i, 0 ≤ E i)
include cap loads

theorem factorization (a : ι) :
    displacements (signal (coupled ι r) E) a =
      contrasts profile (level r E) a *
        transform (scale r E) (shared r E (fun _ => 1)) (shared r E E) := by
  apply Matrix.ext
  intro i j
  rw [mul_apply_eq_vecMul]
  change (signal (coupled ι r) E i - signal (coupled ι r) E a) j =
    ((profile (level r E i) - profile (level r E a)) ᵥ*
      transform (scale r E) (shared r E (fun _ => 1)) (shared r E E)) j
  rw [sub_vecMul,profile_transform cap E loads,profile_transform cap E loads]

theorem rank_formula (a : ι) :
    (displacements (signal (coupled ι r) E) a).rank = min 3 ((Finset.univ.image E).card - 1) := by
  rw [factorization cap E loads, TransformStudy.rank_eq _ _ _ _
    (show 0 < scale r E from exp_pos _) (nonsingular_shift cap E loads)]
  rw [DimensionLawStudy.dimension profile ProfileStudy.independent _ (nonnegative cap E loads),
      distinct cap E loads]

/-- At fixed coupling, the number of distinct loads determines the
minimum dimension for the three specified measurements. -/
theorem dimension [Nonempty ι] :
    IsLeast {k : ℕ | ∃ v : ι → EuclideanSpace ℝ (Fin k),
      records (signal (coupled ι r) E) v} (min 3 ((Finset.univ.image E).card - 1)) := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  rw [← rank_formula cap E loads a]
  exact exact_dimension _ a

end
end ObservableStudy
