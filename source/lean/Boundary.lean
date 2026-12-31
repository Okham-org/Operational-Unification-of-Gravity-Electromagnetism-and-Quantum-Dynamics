import Reading
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Four distinct loads with collinear three-channel readings

Unit edge conductances form a four-cycle. The conductances to a common
ground are 1, 2, 3 and 4. At the specified loads the rate and the response
to a fractional increment are both constant. The remaining channel still
separates all four sites, so the exact rank of the contrasts is one.
-/

namespace BoundaryStudy
noncomputable section

open Real Matrix ReadingStudy GeometryStudy PathWorkStudy KernelStudy ResponseStudy

abbrev Site := Fin 4

def M : Matrix Site Site ℝ :=
  !![3, -1, 0, -1; -1, 4, -1, 0; 0, -1, 5, -1; -1, 0, -1, 6]

def L := M.mulVecLin

def ground : Site → ℝ := ![1, 2, 3, 4]
def E (i : Site) := ground i * exp 1

theorem symmetric (a b : Site → ℝ) :
    (∑ i, a i * L b i) = ∑ i, b i * L a i := by
  have h : Mᵀ = M := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  change a ⬝ᵥ M.mulVec b = b ⬝ᵥ M.mulVec a
  rw [dotProduct_mulVec, ← mulVec_transpose, h, dotProduct_comm]

theorem positive (v : Site → ℝ) (hv : v ≠ 0) : 0 < ∑ i, v i * L v i := by
  have eq : (∑ i, v i * L v i) = (∑ i, (v i)^2) + (v 1)^2 + 2*(v 2)^2 +
      3*(v 3)^2 + (v 0-v 1)^2 + (v 1-v 2)^2 + (v 2-v 3)^2 + (v 3-v 0)^2 := by
    norm_num [L, M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  have hp : 0 < ∑ j, (v j)^2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  rw [eq]
  linarith only [hp, sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3),
    sq_nonneg (v 0-v 1), sq_nonneg (v 1-v 2), sq_nonneg (v 2-v 3), sq_nonneg (v 3-v 0)]

theorem row_sums : L (fun _ => 1) = ground := by
  funext i
  fin_cases i <;> norm_num [L, M, ground, Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_four]

theorem loads (i : Site) : 0 ≤ E i := by
  apply mul_nonneg _ (exp_pos 1).le
  fin_cases i <;> norm_num [ground]

theorem distinct_loads : Function.Injective E := by
  intro i j h
  have e := mul_right_cancel₀ (exp_pos 1).ne' h
  fin_cases i <;> fin_cases j <;> norm_num [ground] at *

theorem adjusted (i : Site) : E i * exp (-1) = ground i := by
  rw [E, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]

theorem equilibrium : state L E = fun _ => -1 := by
  apply EnvelopeStudy.unique _ _ _ _ symmetric positive loads
    (state_equilibrium _ symmetric positive _ loads)
  intro i
  have hu : L (fun _ => -1) = -ground := by
    change L (-(fun _ : Site => (1 : ℝ))) = _
    rw [map_neg, row_sums]
  rw [hu, Pi.neg_apply, adjusted, neg_add_cancel]

theorem common_rate (i : Site) : clocks L E i = exp (-1) := by
  rw [clocks, equilibrium, rates]

/-- At this equilibrium the Hessian is L plus the diagonal ground terms.
The response Gram applies the rate once on either side of its inverse. -/
theorem solve (v r : Site → ℝ)
    (h : ∀ i, L r i + ground i * r i = exp (-1) * v i) (i : Site) :
    responseGram L E v i = exp (-1) * r i := by
  let u : Site → ℝ := fun _ => -1
  have he : hessian L E u r = sourceDerivative L E u v := by
    funext j
    rw [hessian_apply, source_apply, ← mul_assoc, show u j = -1 from rfl, adjusted, h]
  have hr : response L E u v = -r := by
    apply (nonsingular L E u positive loads).bijective.injective
    rw [linearized L E u positive loads, map_neg, he]
  rw [responseGram, equilibrium, KernelStudy.gram_apply, Pi.neg_apply, susceptibility_apply]
  change -(exp (-1) * response L E u v i) = _
  rw [hr, Pi.neg_apply, mul_neg, neg_neg]

theorem fractional (i : Site) : responseGram L E E i = exp (-1)/2 := by
  have eq : L (fun _ => 1/2) = (1/2 : ℝ) • ground := by
    rw [← row_sums, ← map_smul]
    congr 1
    funext j
    simp
  have h (j : Site) : L (fun _ => 1/2) j + ground j * (1/2) = exp (-1) * E j := by
    rw [eq, Pi.smul_apply, smul_eq_mul, mul_comm (exp (-1)), adjusted]
    ring
  rw [solve E (fun _ => 1/2) h]
  ring

/-- Rational response to a constant right hand side before rate factors. -/
def weights : Site → ℝ := ![76/216, 55/216, 38/216, 33/216]

theorem weights_solution (i : Site) : L weights i + ground i * weights i = 1 := by
  fin_cases i <;> norm_num [weights, L, M, ground, Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_four]

theorem absolute (i : Site) :
    responseGram L E (fun _ => 1) i = exp (-2) * weights i := by
  have h (j : Site) : L (exp (-1) • weights) j +
      ground j * (exp (-1) • weights) j = exp (-1) * 1 := by
    rw [map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    linarith only [congrArg (fun t => exp (-1) * t) (weights_solution j)]
  rw [solve (fun _ => 1) (exp (-1) • weights) h, Pi.smul_apply, smul_eq_mul,
    ← mul_assoc, ← exp_add, show (-1:ℝ) + -1 = -2 by norm_num]

theorem recorded (i : Site) :
    signal L E i = ![exp (-1), exp (-2) * weights i, exp (-1)/2] := by
  rw [signal, common_rate, absolute, fractional]

theorem distinct_readings : Function.Injective (signal L E) := by
  intro i j h
  rw [recorded, recorded] at h
  have e : exp (-2) * weights i = exp (-2) * weights j := congrFun h 1
  have eq := mul_left_cancel₀ (exp_pos _).ne' e
  fin_cases i <;> fin_cases j <;> norm_num [weights] at *

def contrasts (a : Site) : Matrix Site (Fin 3) ℝ :=
  Matrix.of fun i => signal L E i - signal L E a

theorem factor (a : Site) :
    contrasts a = Matrix.vecMulVec
      (fun i => exp (-2) * weights i - exp (-2) * weights a) ![0, 1, 0] := by
  ext i j
  rw [contrasts, Matrix.of_apply, recorded, recorded]
  fin_cases j <;> simp [Matrix.vecMulVec]

theorem exact_rank (a : Site) : (contrasts a).rank = 1 := by
  apply le_antisymm
  · rw [factor]
    exact Matrix.rank_vecMulVec_le _ _
  · apply Nat.one_le_iff_ne_zero.mpr
    intro hz
    rw [← Matrix.finrank_span_range_row, Submodule.finrank_eq_zero] at hz
    have same (i : Site) : signal L E i = signal L E a := by
      have h : (contrasts a).row i ∈ Submodule.span ℝ (Set.range (contrasts a).row) :=
        Submodule.subset_span ⟨i, rfl⟩
      rw [hz, Submodule.mem_bot] at h
      exact sub_eq_zero.mp h
    exact (by decide : (0 : Site) ≠ 1) (distinct_readings ((same 0).trans (same 1).symm))

theorem four_levels : (Finset.univ.image E).card = 4 := by
  rw [Finset.card_image_of_injective _ distinct_loads, Finset.card_univ]
  exact Fintype.card_fin 4

theorem below_level_formula (a : Site) :
    (contrasts a).rank < min 3 ((Finset.univ.image E).card - 1) := by
  rw [exact_rank, four_levels]
  decide

end
end BoundaryStudy
