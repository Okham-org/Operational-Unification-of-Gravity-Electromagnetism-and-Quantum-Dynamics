import SingleLoad

/-!
# An obstruction from the row sums of a grounded operator

For d = L 1 nonnegative and nonconstant, the load exp(1) d gives a
one-dimensional family of readings, however many levels d has. A separate
test with a positive constant load gives a stronger necessary condition
for a law that is required to hold for every nonnegative load.
-/

namespace ObstructionStudy
noncomputable section

open Real Matrix ReadingStudy GeometryStudy PathWorkStudy KernelStudy ResponseStudy
open ObservableStudy

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))

def ground : ι → ℝ := L (fun _ => 1)
def matched (i : ι) := ground L i * exp 1

/-- The assertion under test, with the three readings and their Euclidean
distance fixed throughout. -/
def LevelLaw : Prop :=
  ∀ E : ι → ℝ, (∀ i, 0 ≤ E i) →
    IsLeast {k : ℕ | ∃ v : ι → EuclideanSpace ℝ (Fin k),
      records (signal L E) v} (min 3 ((Finset.univ.image E).card - 1))

/-- Test the equal-load configuration and one calibrated load at each
site. The unloaded reference supplies the calibration of the latter. -/
def Checks : Prop :=
  (∀ i, (displacements (signal L (fun _ => 1)) i).rank = 0) ∧
  (∀ j, (displacements (signal L (SingleLoadStudy.load L j)) j).rank ≤ 1)

theorem required_tests (law : LevelLaw L) : Checks L := by
  constructor
  · intro i
    let : Nonempty ι := ⟨i⟩
    have hz := (exact_dimension (signal L (fun _ => 1)) i).unique
      (law (fun _ => 1) (fun _ => zero_le_one))
    simpa [Finset.image_const Finset.univ_nonempty] using hz
  · intro j
    have hr := (exact_dimension (signal L (SingleLoadStudy.load L j)) j).unique
      (law _ (SingleLoadStudy.loads L j))
    have hc := SingleLoadStudy.card_le L j
    omega

omit [DecidableEq ι] in
theorem levels : (Finset.univ.image (matched L)).card =
    (Finset.univ.image (ground L)).card := by
  let f (z : ℝ) := z * exp 1
  have inj : Function.Injective f := fun _ _ h => mul_right_cancel₀ (exp_pos 1).ne' h
  have eq : Finset.univ.image (matched L) = (Finset.univ.image (ground L)).image f := by
    rw [Finset.image_image]
    rfl
  rw [eq, Finset.card_image_of_injective _ inj]

omit [Fintype ι] [DecidableEq ι] in
theorem adjusted (i : ι) : matched L i * exp (-1) = ground L i := by
  rw [matched, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]

omit [DecidableEq ι] in
/-- A rank-zero contrast matrix makes every recorded row identical. -/
theorem equal_signals (y : ι → Fin 3 → ℝ) (a : ι) (hz : (displacements y a).rank = 0)
    (i : ι) : y i = y a := by
  rw [← Matrix.finrank_span_range_row, Submodule.finrank_eq_zero] at hz
  have h : (displacements y a).row i ∈ Submodule.span ℝ (Set.range (displacements y a).row) :=
    Submodule.subset_span ⟨i, rfl⟩
  rw [hz, Submodule.mem_bot] at h
  exact sub_eq_zero.mp h

variable (sy : ∀ a b : ι → ℝ, (∑ i, a i * L b i) = ∑ i, b i * L a i)
variable (pos : ∀ w : ι → ℝ, w ≠ 0 → 0 < ∑ i, w i * L w i)

section Matched

variable (hn : ∀ i, 0 ≤ ground L i)
include hn

omit [Fintype ι] [DecidableEq ι] in
theorem admissible (i : ι) : 0 ≤ matched L i := mul_nonneg (hn i) (exp_pos _).le

include sy pos

theorem equilibrium : state L (matched L) = fun _ => -1 := by
  apply EnvelopeStudy.unique _ _ _ _ sy pos (admissible L hn)
    (state_equilibrium _ sy pos _ (admissible L hn))
  intro i
  have neg : L (fun _ => -1) = -ground L := by
    change L (-(fun _ : ι => (1 : ℝ))) = _
    rw [map_neg, ground]
  rw [neg, Pi.neg_apply, adjusted, neg_add_cancel]

theorem common_rate (i : ι) : clocks L (matched L) i = exp (-1) := by
  rw [clocks, equilibrium L sy pos hn, rates]

/-- Half the constant vector solves the linearized system for the matched
load. This fixes the fractional response at every site. -/
theorem fractional (i : ι) : responseGram L (matched L) (matched L) i = exp (-1)/2 := by
  let u : ι → ℝ := fun _ => -1
  let r : ι → ℝ := fun _ => 1/2
  have eq : L r = (1/2 : ℝ) • ground L := by
    rw [ground, ← map_smul]
    congr 1
    funext j
    simp [r]
  have he : hessian L (matched L) u r = sourceDerivative L (matched L) u (matched L) := by
    funext j
    rw [hessian_apply, source_apply, ← mul_assoc, show u j = -1 from rfl, adjusted,
        eq, Pi.smul_apply, smul_eq_mul, mul_comm (exp (-1)), adjusted]
    unfold r
    ring
  have hr : response L (matched L) u (matched L) = -r := by
    apply (nonsingular L (matched L) u pos (admissible L hn)).bijective.injective
    rw [linearized L _ u pos (admissible L hn), map_neg, he]
  rw [responseGram, equilibrium L sy pos hn, KernelStudy.gram_apply, Pi.neg_apply,
    susceptibility_apply]
  change -(exp (-1) * response L (matched L) u (matched L) i) = _
  rw [hr, Pi.neg_apply, mul_neg, neg_neg]
  unfold r
  ring

theorem reading (i : ι) : signal L (matched L) i =
    ![exp (-1), responseGram L (matched L) (fun _ => 1) i, exp (-1)/2] := by
  rw [signal, common_rate L sy pos hn, fractional L sy pos hn]

theorem rank_bound (a : ι) : (displacements (signal L (matched L)) a).rank ≤ 1 := by
  let f := responseGram L (matched L) (fun _ => 1)
  have h : displacements (signal L (matched L)) a =
      Matrix.vecMulVec (fun i => f i - f a) ![0, 1, 0] := by
    ext i j
    rw [displacements, Matrix.of_apply, reading L sy pos hn, reading L sy pos hn]
    fin_cases j <;> simp [Matrix.vecMulVec, f]
  rw [h]
  exact Matrix.rank_vecMulVec_le _ _

/-- If the remaining response were also constant, injectivity of the
full response would make the load proportional to the constant vector. -/
theorem exact_rank (a : ι) {i j : ι} (h : ground L i ≠ ground L j) :
    (displacements (signal L (matched L)) a).rank = 1 := by
  refine le_antisymm (rank_bound L sy pos hn a) (Nat.one_le_iff_ne_zero.mpr ?_)
  intro hz
  let G := responseGram L (matched L)
  let e : ι → ℝ := fun _ => 1
  let c := G e a
  have same (k : ι) : G e k = c :=
    congrFun (equal_signals (signal L (matched L)) a hz k) 1
  have inj : Function.Injective G :=
    (gram_bijective L _ _ pos (admissible L hn)).injective
  have proportional : (exp (-1)/2) • e = c • matched L := by
    apply inj
    rw [map_smul, map_smul]
    funext k
    have q : G (matched L) k = exp (-1)/2 := fractional L sy pos hn k
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, same, q, mul_comm]
  have eq (k : ι) : c * (ground L k * exp 1) = exp (-1)/2 := by
    simpa [e, matched] using (congrFun proportional k).symm
  have ne : c ≠ 0 := by
    intro z
    have bad := eq i
    rw [z, zero_mul] at bad
    exact (half_pos (exp_pos _)).ne bad
  exact h (mul_right_cancel₀ (exp_pos _).ne' (mul_left_cancel₀ ne ((eq i).trans (eq j).symm)))

theorem dimension_one {i j : ι} (h : ground L i ≠ ground L j) :
    IsLeast {k : ℕ | ∃ v : ι → EuclideanSpace ℝ (Fin k),
      records (signal L (matched L)) v} 1 := by
  rw [← exact_rank L sy pos hn i h]
  exact ObservableStudy.exact_dimension _ _

/-- The matched-load test alone gives a two-level upper bound. -/
theorem at_most_two [Nonempty ι] (law : LevelLaw L) :
    (Finset.univ.image (ground L)).card ≤ 2 := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  have h := (law (matched L) (admissible L hn)).unique
    (ObservableStudy.exact_dimension (signal L (matched L)) a)
  rw [levels] at h
  have u := rank_bound L sy pos hn a
  omega

end Matched

include sy pos

/-- The uniform positive load already forces constant row sums if the law
is asserted for every admissible load. No sign hypothesis on L 1 is needed. -/
theorem test_rows (law : Checks L) (i j : ι) : ground L i = ground L j := by
  let e : ι → ℝ := fun _ => 1
  have he (k : ι) : 0 ≤ e k := zero_le_one
  have z : (displacements (signal L e) i).rank = 0 := law.1 i
  let t := state L e i
  have eq : state L e = fun _ => t := by
    funext k
    apply exp_injective
    exact congrFun (equal_signals _ i z k) 0
  have field : L (state L e) = t • ground L := by
    rw [eq, ground, ← map_smul]
    congr 1
    funext k
    simp
  have balance (k : ι) : t * ground L k + exp t = 0 := by
    have hk := state_equilibrium L sy pos e he k
    rw [field, Pi.smul_apply, smul_eq_mul, eq] at hk
    simpa [e] using hk
  have nt : t ≠ 0 := by
    intro ht
    have hi := balance i
    simp [ht] at hi
  exact mul_left_cancel₀ nt (by linarith only [balance i, balance j])

theorem necessary (law : LevelLaw L) (i j : ι) : ground L i = ground L j :=
  test_rows L sy pos (required_tests L law) i j

/-- The equivalent rank-based hypothesis used by the coupled-network tests. -/
theorem constant_rows
    (law : ∀ (E : ι → ℝ), (∀ i, 0 ≤ E i) → ∀ a,
      (ObservableStudy.displacements (ReadingStudy.signal L E) a).rank =
        min 3 ((Finset.univ.image E).card - 1))
    (i j : ι) : L (fun _ => 1) i = L (fun _ => 1) j := by
  apply necessary L sy pos _ i j
  intro E hE
  rw [← law E hE i]
  exact ObservableStudy.exact_dimension _ _

end
end ObstructionStudy
