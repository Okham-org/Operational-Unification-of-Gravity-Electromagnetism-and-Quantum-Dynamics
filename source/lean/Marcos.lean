import Config
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.Linarith

/-! The action of SU(2) on Hermitian 2-by-2 matrices preserves the
Minkowski quadratic form and the temporal coordinate separately. -/
namespace Marcos
open Matrix Ejemplos
noncomputable section

abbrev Matriz := Matrix (Fin 2) (Fin 2) ℂ

def accion (U : SU2) (X : Matriz) : Matriz := U.val * X * U.valᴴ

def espacio (t x y z : ℝ) : Matriz :=
  !![(t:ℂ)+z, (x:ℂ)+Complex.I*y; (x:ℂ)-Complex.I*y, (t:ℂ)-z]

theorem componer (U V : SU2) (X : Matriz) :
    accion (U * V) X = accion U (accion V X) := by
  change U.val * V.val * X * (U.val * V.val)ᴴ = _
  simp [accion, Matrix.mul_assoc]

theorem identidad (X : Matriz) : accion 1 X = X := by
  change (1 : Matriz) * X * (1 : Matriz)ᴴ = X
  simp

theorem fija (U : SU2) : accion U 1 = 1 := by
  have h : U.val * U.valᴴ = 1 := U.property.1.2
  rw [accion, mul_one, h]

theorem hermitiana (U : SU2) {X : Matriz} (h : X.IsHermitian) :
    (accion U X).IsHermitian := by
  rw [IsHermitian, accion, conjTranspose_mul, conjTranspose_mul, h.eq,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem determinante (U : SU2) (X : Matriz) : (accion U X).det = X.det := by
  have h : U.val.det = 1 := U.property.2
  rw [accion, det_mul, det_mul, det_conjTranspose, h, star_one, one_mul, mul_one]

theorem traza (U : SU2) (X : Matriz) : (accion U X).trace = X.trace := by
  have h : U.valᴴ * U.val = 1 := U.property.1.1
  rw [accion, trace_mul_cycle, h, one_mul]

theorem espacio_hermitiano (t x y z : ℝ) : (espacio t x y z).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [espacio, sub_eq_add_neg]

theorem intervalo (t x y z : ℝ) :
    (espacio t x y z).det = ((t^2-x^2-y^2-z^2 : ℝ) : ℂ) := by
  simp only [espacio, det_fin_two, of_apply, cons_val_zero, cons_val_one,
    Complex.ofReal_sub, Complex.ofReal_pow]
  linear_combination (y : ℂ)^2 * Complex.I_sq

theorem doble (t x y z : ℝ) : (espacio t x y z).trace = ((2*t : ℝ) : ℂ) := by
  simp [espacio, Matrix.trace, Fin.sum_univ_two]
  ring

theorem tiempo (U : SU2) {t x y z s a b c : ℝ}
    (h : accion U (espacio t x y z) = espacio s a b c) : s = t := by
  have ht := traza U (espacio t x y z)
  rw [h,doble,doble,Complex.ofReal_inj] at ht
  linarith

theorem radio (U : SU2) {t x y z s a b c : ℝ}
    (h : accion U (espacio t x y z) = espacio s a b c) :
    a^2+b^2+c^2 = x^2+y^2+z^2 := by
  have he := determinante U (espacio t x y z)
  rw [h,tiempo U h,intervalo,intervalo,Complex.ofReal_inj] at he
  linarith

theorem limite :
    (espacio 1 0 0 0).det = (espacio (5/4) 0 0 (3/4)).det ∧
    ¬ ∃ U : SU2, accion U (espacio 1 0 0 0) = espacio (5/4) 0 0 (3/4) := by
  constructor
  · norm_num [intervalo]
  · rintro ⟨U, h⟩
    have := tiempo U h
    norm_num at this

theorem coordenadas {X : Matriz} (h : X.IsHermitian) :
    ∃ t x y z : ℝ, X = espacio t x y z := by
  refine ⟨((X 0 0).re + (X 1 1).re)/2, (X 0 1).re, (X 0 1).im,
    ((X 0 0).re - (X 1 1).re)/2, ?_⟩
  have ha := congrArg Complex.im (h.apply 0 0)
  have hd := congrArg Complex.im (h.apply 1 1)
  have hc := congrArg Complex.re (h.apply 1 0)
  have hb := congrArg Complex.im (h.apply 1 0)
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im] at ha hd hc hb
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [espacio] <;> linarith

theorem transformacion (U : SU2) (t x y z : ℝ) :
    ∃ a b c : ℝ, accion U (espacio t x y z) = espacio t a b c ∧
      a^2 + b^2 + c^2 = x^2 + y^2 + z^2 := by
  obtain ⟨s,a,b,c,h⟩ := coordenadas (hermitiana U (espacio_hermitiano t x y z))
  rw [tiempo U h] at h
  exact ⟨a,b,c,h,radio U h⟩

end
end Marcos
