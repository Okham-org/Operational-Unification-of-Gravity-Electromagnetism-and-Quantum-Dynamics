import Reading
import Chebyshev
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Four distinct levels give independent contrasts

A scalar parameter describes each point on the response curve.
Affine independence is measured by contrasts from the first point.
-/

namespace ProfileStudy
noncomputable section
open Real Matrix ReadingStudy

def evaluation (v : Fin 3 → ℝ) (x : ℝ) := profile x ⬝ᵥ v

theorem expand (v : Fin 3 → ℝ) (x : ℝ) :
    evaluation v x = v 0 * exp (-x) + v 1 * exp (-2*x) / (1+x) +
        v 2 * x * exp (-x) / (1+x) := by
  simp [evaluation, profile, dotProduct, Fin.sum_univ_three, gain]
  ring

theorem independent (a b c d : ℝ) (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    LinearIndependent ℝ ![profile b - profile a, profile c - profile a, profile d - profile a] := by
  let T : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![profile b - profile a, profile c - profile a, profile d - profile a]
  change LinearIndependent ℝ T.row
  rw [linearIndependent_row_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hz
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have vanish (x : ℝ) (h : (profile x - profile a) ⬝ᵥ v = 0) :
      -evaluation v a + v 0 * exp (-x) + v 1 * exp (-2*x) / (1+x) +
        v 2 * x * exp (-x) / (1+x) = 0 := by
    rw [sub_dotProduct] at h
    change evaluation v x - evaluation v a = 0 at h
    linarith only [h,expand v x]
  obtain ⟨_,h0,h1,h2⟩ := ChebyshevStudy.four_sites ha hab hbc hcd
    (vanish a (by simp)) (vanish b (congrFun he 0)) (vanish c (congrFun he 1))
    (vanish d (congrFun he 2))
  apply hv
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

end
end ProfileStudy
