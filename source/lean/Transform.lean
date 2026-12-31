import Reading
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Common change of coordinates for three response channels

The parameters may depend on the network and its load. At a given load,
every site must use the same transformation for the rank conclusion to apply.
-/

namespace TransformStudy
noncomputable section

open Real Matrix

def transform (s a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![s, s*a, s*b; 0, s^2, 0; 0, -s*a, s*(1-b)]

theorem row (x s a b : ℝ) (hx : 0 ≤ x) :
    (ReadingStudy.profile x ᵥ* transform s a b) =
      ![s * exp (-x), s * exp (-x) * ((s * exp (-x) + a)/(1+x)),
        s * exp (-x) * ((x+b)/(1+x))] := by
  have hn : 1 + x ≠ 0 := by linarith
  have e : exp (-(2*x)) = exp (-x) * exp (-x) := by
    rw [← exp_add, show -(2*x) = -x + -x by ring]
  funext i
  fin_cases i <;>
    norm_num [ReadingStudy.profile, ReadingStudy.gain, transform, Matrix.vecMul,
      dotProduct, Fin.sum_univ_three, e] <;> field_simp <;> ring

theorem determinant (s a b : ℝ) :
    (transform s a b).det = s^4 * (1-b) := by
  norm_num [Matrix.det_fin_three, transform]
  ring

theorem rank_eq {ι : Type} [Fintype ι] (C : Matrix ι (Fin 3) ℝ) (s a b : ℝ)
    (hs : 0 < s) (hb : b ≠ 1) : (C * transform s a b).rank = C.rank := by
  apply Matrix.rank_mul_eq_left_of_det_ne_zero
  rw [determinant]
  exact mul_ne_zero (pow_ne_zero _ hs.ne') (sub_ne_zero.mpr (Ne.symm hb))

end
end TransformStudy
