import Geometry

/-! Lectura de la altura mediante radios originales sin pesos de ventana. -/

noncomputable section
namespace Okham.Octahedron

open scoped ComplexConjugate

/-- El signo alternante tiene módulo 1. -/
def radius (s : ℂ) (n : ℕ) : ℝ := ‖(n : ℂ) ^ (-s)‖

def drop (s : ℂ) (m n : ℕ) : ℝ :=
  Real.log (radius s m) - Real.log (radius s n)

def stepSize (m n : ℕ) : ℝ := Real.log n - Real.log m

def advance (s : ℂ) (m n : ℕ) := drop s m n / stepSize m n

def common (s : ℂ) (m n : ℕ) :=
  min (drop s m n) (drop (1 - conj s) m n) / stepSize m n

def residual (s : ℂ) (m n : ℕ) :=
  (drop (1 - conj s) m n - drop s m n) / stepSize m n

theorem radius_log (s : ℂ) {n : ℕ} (hn : 0 < n) :
    Real.log (radius s n) = -s.re * Real.log n := by
  rw [radius, Complex.norm_natCast_cpow_of_pos hn, Real.log_rpow (by positivity), Complex.neg_re]

theorem step_pos {m n : ℕ} (hm : 0 < m) (hmn : m < n) : 0 < stepSize m n := by
  exact sub_pos.mpr (Real.log_lt_log (by positivity) (by exact_mod_cast hmn))

theorem drop_eq (s : ℂ) {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    drop s m n = s.re * stepSize m n := by
  rw [drop, radius_log s hm, radius_log s (hm.trans hmn), stepSize]
  ring

theorem advance_eq (s : ℂ) {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    advance s m n = s.re := by
  rw [advance, drop_eq s hm hmn, mul_div_cancel_right₀ _ (step_pos hm hmn).ne']

theorem dual_budget (s : ℂ) {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    drop s m n + drop (1 - conj s) m n = stepSize m n := by
  rw [drop_eq s hm hmn, drop_eq _ hm hmn, Complex.sub_re, Complex.one_re, Complex.conj_re]
  ring

theorem common_eq (s : ℂ) {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    common s m n = q s.re := by
  have hp := step_pos hm hmn
  rw [common, drop_eq s hm hmn, drop_eq _ hm hmn, Complex.sub_re, Complex.one_re, Complex.conj_re]
  unfold q
  rcases le_total s.re (1 - s.re) with h|h
  · rw [min_eq_left (mul_le_mul_of_nonneg_right h hp.le), min_eq_left h,
      mul_div_cancel_right₀ _ hp.ne']
  · rw [min_eq_right (mul_le_mul_of_nonneg_right h hp.le), min_eq_right h,
      mul_div_cancel_right₀ _ hp.ne']

theorem residual_eq (s : ℂ) {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    residual s m n = z s.re := by
  rw [residual, drop_eq s hm hmn, drop_eq _ hm hmn, Complex.sub_re, Complex.one_re,
    Complex.conj_re, ← sub_mul, mul_div_cancel_right₀ _ (step_pos hm hmn).ne', z]
  ring

theorem measured_node (s : ℂ) {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    (common s m n, common s m n, residual s m n) = node s.re := by
  rw [common_eq s hm hmn, residual_eq s hm hmn]
  rfl

theorem recover_exponent (σ : ℝ) : q σ + max (-z σ) 0 = σ := by
  unfold q z
  rcases le_total σ (1 - σ) with h|h
  · rw [min_eq_left h, max_eq_right (by linarith : -(1 - 2*σ) ≤ 0), add_zero]
  · rw [min_eq_right h, max_eq_left (by linarith : 0 ≤ -(1 - 2*σ))]
    ring

theorem octave (s : ℂ) {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    2 * common s m n + |residual s m n| = 1 := by
  rw [common_eq s hm hmn, residual_eq s hm hmn, balance]

theorem zero_measured_iff (s : ℂ) {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    residual s m n = 0 ↔ s.re = 1 / 2 := by
  rw [residual_eq s hm hmn, z_eq_zero_iff]

#print axioms radius_log
#print axioms step_pos
#print axioms drop_eq
#print axioms advance_eq
#print axioms dual_budget
#print axioms common_eq
#print axioms residual_eq
#print axioms measured_node
#print axioms recover_exponent
#print axioms octave
#print axioms zero_measured_iff

end Okham.Octahedron
