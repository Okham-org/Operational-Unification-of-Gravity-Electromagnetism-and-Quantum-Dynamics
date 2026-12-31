import Radial

/-! Energía de una pareja de brazos reflejados, sin pesos de ventana. -/

noncomputable section
namespace Okham.Octahedron

open scoped ComplexConjugate

def axialStep (s : ℂ) (d : ℕ) : ℝ := (s.re - 1 / 2) * Real.log (d : ℝ)

/-- La parte simétrica de los radios da el coseno hiperbólico del doble avance axial. -/
theorem arms_cosh (s : ℂ) {d : ℕ} (hd : 0 < d) :
    radius s d ^ 2 + radius (1 - conj s) d ^ 2 =
      2 / (d : ℝ) * Real.cosh (2 * axialStep s d) := by
  have hp : 0 < (d : ℝ) := by exact_mod_cast hd
  have ha : Real.log d * (-s.re) + Real.log d * (-s.re) =
      -Real.log d + -(2 * axialStep s d) := by unfold axialStep; ring
  have hb : Real.log d * (-(1 - s.re)) + Real.log d * (-(1 - s.re)) =
      -Real.log d + 2 * axialStep s d := by unfold axialStep; ring
  simp only [radius, Complex.norm_natCast_cpow_of_pos hd, Complex.neg_re,
    Complex.sub_re, Complex.one_re, Complex.conj_re, Real.rpow_def_of_pos hp]
  rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ha, hb, Real.exp_add, Real.exp_add,
    Real.exp_neg (Real.log d), Real.exp_log hp, Real.cosh_eq]
  ring

/-- El exceso de energía es un cuadrado. -/
theorem arms_sinh (s : ℂ) {d : ℕ} (hd : 0 < d) :
    radius s d ^ 2 + radius (1 - conj s) d ^ 2 =
      2 / (d : ℝ) + 4 / (d : ℝ) * Real.sinh (axialStep s d) ^ 2 := by
  rw [arms_cosh s hd, Real.cosh_two_mul, Real.cosh_sq]
  ring

/-- El mínimo para un brazo no constante detecta la recta crítica.
No se afirma que el cierre de una cadena imponga ese mínimo. -/
theorem arms_minimum_iff (s : ℂ) {d : ℕ} (hd : 1 < d) :
    radius s d ^ 2 + radius (1 - conj s) d ^ 2 = 2 / (d : ℝ) ↔
      s.re = 1 / 2 := by
  have hp : 1 < (d : ℝ) := by exact_mod_cast hd
  have hn : (4 : ℝ) / d ≠ 0 := by positivity
  rw [arms_sinh s (by omega), add_eq_left, mul_eq_zero,
    or_iff_right hn, sq_eq_zero_iff, Real.sinh_eq_zero, axialStep,
    mul_eq_zero, or_iff_left (Real.log_pos hp).ne', sub_eq_zero]

#print axioms arms_cosh
#print axioms arms_sinh
#print axioms arms_minimum_iff

end Okham.Octahedron
