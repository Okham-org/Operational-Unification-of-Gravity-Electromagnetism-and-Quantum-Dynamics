import RelEinstein
import Qubit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
Hilbert variation of a comoving two-level matter density. The canonical
spinor is normalized per unit coordinate volume. Its kinetic term and
comoving field coordinates are held fixed in the inverse metric variation.
The lapse and inverse spatial volume scale are prescribed couplings to
a preferred slicing. No covariance under arbitrary changes of slicing is
assumed. Neither the curve nor its tangent need be diagonal or symmetric.
-/

noncomputable section
namespace HilbertMatter
open RelEinstein
open scoped InnerProductSpace

def g (a : ℝ) : Tensor := fun i =>
  if i.1 = i.2 then (if i.1 = 0 then -1 else 1) * a^2 else 0

def q0 (a : ℝ) : Tensor := fun i =>
  if i.1 = i.2 then (if i.1 = 0 then -1 else 1) / a^2 else 0

def lapse (q : Tensor) : ℝ := (-q (0,0)) ^ (-(1:ℝ)/2)

def radius (q : Tensor) : ℝ := (absDet q * lapse q ^ 2) ^ (-(1:ℝ)/6)

def density (K U W : ℝ) (q : Tensor) : ℝ :=
  K - lapse q * (U + W / radius q)

def stress (a U W : ℝ) : Tensor := fun i =>
  if i.1 = i.2 then (if i.1 = 0 then (a*U + W)/a^2 else (W/3)/a^2) else 0

theorem inverse (a : ℝ) (ha : 0 < a) : mat (g a) * mat (q0 a) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, mat, Matrix.of_apply, g, q0, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.one_apply]
  split <;> split <;> field_simp <;> ring

theorem symmetric (a : ℝ) (i : Index) : g a i.swap = g a i := by
  by_cases h : i.1 = i.2
  · simp [g, h]
  · simp [g, h, Ne.symm h]

theorem determinant (a : ℝ) (ha : 0 < a) : absDet (q0 a) = 1 / a^8 := by
  have hd : mat (q0 a) = Matrix.diagonal
      (fun i : Fin 4 => (if i = 0 then -1 else 1) / a^2) := by
    ext i j
    simp [q0, mat, Matrix.diagonal_apply]
  change |(mat (q0 a)).det| = _
  rw [hd, Matrix.det_diagonal, Fin.prod_univ_four]
  norm_num
  rw [abs_of_neg (div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos ha))]
  ring

theorem lapse_value (a : ℝ) (ha : 0 < a) : lapse (q0 a) = a := by
  have he : -q0 a (0,0) = a^(-(2:ℝ)) := by
    rw [Real.rpow_neg ha.le]
    norm_num [q0]
    ring
  rw [lapse, he, ← Real.rpow_mul ha.le]
  norm_num

theorem radius_value (a : ℝ) (ha : 0 < a) : radius (q0 a) = a := by
  have he : absDet (q0 a) * lapse (q0 a)^2 = a^(-(6:ℝ)) := by
    rw [determinant a ha, lapse_value a ha, Real.rpow_neg ha.le]
    norm_num
    field_simp
  rw [radius, he, ← Real.rpow_mul ha.le]
  norm_num

theorem free_pow {f : ℝ → ℝ} {d : ℝ} (p : ℝ) (hd : HasDerivAt f d 0)
    (hp : f 0 ≠ 0) : HasDerivAt (fun t => f t ^ p) (d * p * (f 0 ^ p / f 0)) 0 := by
  rw [← Real.rpow_sub_one hp]
  exact hd.rpow_const (Or.inl hp)

theorem lapse_deriv (a : ℝ) (ha : 0 < a) {q : ℝ → Tensor} {h : Tensor}
    (hq : q 0 = q0 a) (hd : ∀ i, HasDerivAt (fun t => q t i) (h i) 0) :
    HasDerivAt (fun t => lapse (q t)) (a^3 / 2 * h (0,0)) 0 := by
  have hn : -q 0 (0,0) ≠ 0 := by rw [hq]; simp [q0, ha.ne']
  have D := free_pow (-(1:ℝ)/2) (hd (0,0)).fun_neg hn
  change HasDerivAt _ (-h (0,0) * (-(1:ℝ)/2) * (lapse (q 0) / -q 0 (0,0))) _ at D
  rw [hq, lapse_value a ha] at D
  convert D using 1
  · rfl
  simp only [q0, ite_true]
  field_simp

theorem pair_g (a : ℝ) (h : Tensor) : pair (g a) h =
    a^2 * (-h (0,0) + h (1,1) + h (2,2) + h (3,3)) := by
  norm_num [pair, Fintype.sum_prod_type, Fin.sum_univ_four, g]
  ring

theorem radius_deriv (a : ℝ) (ha : 0 < a) {q : ℝ → Tensor} {h : Tensor}
    (hq : q 0 = q0 a) (hd : ∀ i, HasDerivAt (fun t => q t i) (h i) 0) :
    HasDerivAt (fun t => radius (q t)) (-(a^3) / 6 * (h (1,1) + h (2,2) + h (3,3))) 0 := by
  have dj := jacobi (show mat (g a) * mat (q 0) = 1 by rw [hq]; exact inverse a ha)
    (symmetric a) hd
  have dl := lapse_deriv a ha hq hd
  have hn : absDet (q 0) * lapse (q 0)^2 ≠ 0 := by
    rw [hq, determinant a ha, lapse_value a ha]
    positivity
  have D := free_pow (-(1:ℝ)/6) (dj.fun_mul (dl.fun_pow 2)) hn
  change HasDerivAt _ (_ * (-(1:ℝ)/6) * (radius (q 0) / (absDet (q 0) * lapse (q 0)^2))) _ at D
  rw [hq, radius_value a ha, determinant a ha, lapse_value a ha, pair_g] at D
  convert D using 1
  · rfl
  norm_num
  field_simp
  ring

theorem pair_stress (a U W : ℝ) (h : Tensor) : pair (stress a U W) h =
    (a*U + W)/a^2 * h (0,0) + (W/3)/a^2 * (h (1,1) + h (2,2) + h (3,3)) := by
  norm_num [pair, Fintype.sum_prod_type, Fin.sum_univ_four, stress]
  ring

theorem hilbert (a K U W : ℝ) (ha : 0 < a) {q : ℝ → Tensor} {h : Tensor}
    (hq : q 0 = q0 a) (hd : ∀ i, HasDerivAt (fun t => q t i) (h i) 0) :
    HasDerivAt (fun t => density K U W (q t)) (-(a^4)/2 * pair (stress a U W) h) 0 := by
  have hn : radius (q 0) ≠ 0 := by rw [hq, radius_value a ha]; exact ha.ne'
  have dw := (hasDerivAt_const (0:ℝ) W).fun_div (radius_deriv a ha hq hd) hn
  have d := (hasDerivAt_const (0:ℝ) K).fun_sub ((lapse_deriv a ha hq hd).fun_mul
    ((hasDerivAt_const (0:ℝ) U).fun_add dw))
  rw [hq, lapse_value a ha, radius_value a ha] at d
  convert d using 1
  · rfl
  rw [pair_stress]
  field_simp
  ring

/-- Even off-diagonal entries are determined, by testing all affine curves. -/
theorem stress_unique (a K U W : ℝ) (ha : 0 < a) (T : Tensor)
    (ht : ∀ h : Tensor, HasDerivAt (fun t : ℝ => density K U W (q0 a + t • h))
      (-(a^4)/2 * pair T h) 0) : T = stress a U W := by
  funext i
  let h : Tensor := fun j => if i = j then 1 else 0
  have hd : ∀ j, HasDerivAt (fun t : ℝ => (q0 a + t • h) j) (h j) 0 := by
    intro j
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (h j)).const_add (q0 a j))
  have D := (ht h).unique (hilbert a K U W ha (q := fun t => q0 a + t • h)
    (by simp) hd)
  have hn : -(a^4)/2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ ha.ne')) two_ne_zero
  simpa [pair,h] using mul_left_cancel₀ hn D

def free (v : Qubit.E) := 2 * (⟪v, Qubit.Z v⟫_ℂ).re

def coupling (x y : ℝ) (v : Qubit.E) := x * Qubit.j1 v + y * Qubit.j2 v

def kinetic (v dv : Qubit.E) := -(⟪v, dv⟫_ℂ).im

def ham (a x y : ℝ) : Qubit.E →L[ℂ] Qubit.E :=
  (2*a) • Qubit.Z + (7:ℝ) • (x • Qubit.X + y • Qubit.Y)

theorem ham_apply (a x y : ℝ) (v : Qubit.E) :
    ham a x y v = (2*a) • Qubit.Z v + (7:ℝ) • (x • Qubit.X v + y • Qubit.Y v) := rfl

theorem ham_flat (x y : ℝ) : ham 1 x y = Qubit.H x y := by
  simp [ham, Qubit.H]

theorem ham_hermitian (a x y : ℝ) (v w : Qubit.E) :
    ⟪v, ham a x y w⟫_ℂ = ⟪ham a x y v, w⟫_ℂ := by
  simp only [ham_apply, PiLp.smul_apply, PiLp.add_apply, Qubit.X_apply, Qubit.Y_apply,
    Qubit.Z_apply, Qubit.inner_pair, Qubit.ket_zero, Qubit.ket_one, map_add, map_mul, map_neg,
    Complex.conj_I, ← Complex.coe_smul, smul_eq_mul, Complex.conj_ofReal]
  ring

theorem energy (a x y : ℝ) (v : Qubit.E) :
    (⟪v, ham a x y v⟫_ℂ).re = a * free v + coupling x y v := by
  simp only [ham_apply, inner_add_right, ← Complex.coe_smul, inner_smul_right,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, free, coupling,
    Qubit.j1, Qubit.j2]
  ring

theorem on_background (a x y : ℝ) (v dv : Qubit.E) (ha : 0 < a) :
    density (kinetic v dv) (free v) (coupling x y v) (q0 a) =
      kinetic v dv - (⟪v, ham a x y v⟫_ℂ).re := by
  rw [density, lapse_value a ha, radius_value a ha, energy]
  field_simp

theorem qubit_hilbert (a x y : ℝ) (v dv : Qubit.E) (ha : 0 < a)
    {q : ℝ → Tensor} {h : Tensor}
    (hq : q 0 = q0 a) (hd : ∀ i, HasDerivAt (fun t => q t i) (h i) 0) :
    HasDerivAt (fun t => density (kinetic v dv) (free v) (coupling x y v) (q t))
      (-(a^4)/2 * pair (stress a (free v) (coupling x y v)) h) 0 :=
  hilbert a _ _ _ ha hq hd

end HilbertMatter
