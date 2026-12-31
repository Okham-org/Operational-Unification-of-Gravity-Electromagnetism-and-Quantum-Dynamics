import RelSchrodinger
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
noncomputable section
namespace Qubit
open Complex
open scoped InnerProductSpace ComplexConjugate
abbrev E := EuclideanSpace ℂ (Fin 2)

/-! Two-level system at each spatial phase s. Its two field coordinates
    multiply noncommuting Pauli observables. -/

def e (i : Fin 2) : E := EuclideanSpace.single i 1

def ket (x y : ℂ) : E := x • e 0 + y • e 1

theorem ket_zero (x y : ℂ) : ket x y 0 = x := by
  simp [ket,e,EuclideanSpace.single]

theorem ket_one (x y : ℂ) : ket x y 1 = y := by
  simp [ket,e,EuclideanSpace.single]

def rank (i j : Fin 2) : E →L[ℂ] E := (EuclideanSpace.proj j).smulRight (e i)

def X := rank 0 1 + rank 1 0
def Y := (-I) • rank 0 1 + I • rank 1 0
def Z := rank 0 0 - rank 1 1

theorem X_apply (v : E) : X v = ket (v 1) (v 0) := rfl
theorem Y_apply (v : E) : Y v = ket (-I * v 1) (I * v 0) := by
  change (-I) • (v 1 • e 0) + I • (v 0 • e 1) = _
  rw [smul_smul, smul_smul]
  rfl
theorem Z_apply (v : E) : Z v = ket (v 0) (-v 1) := by
  change v 0 • e 0 - v 1 • e 1 = _
  rw [sub_eq_add_neg, ← neg_smul]
  rfl

theorem inner_pair (x y : E) :
    ⟪x,y⟫_ℂ = y 0 * conj (x 0) + y 1 * conj (x 1) := by
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  rfl

def H (a b : ℝ) : E →L[ℂ] E := (2:ℝ) • Z + (7:ℝ) • (a • X + b • Y)

def field (s t : ℝ) := H (Real.cos (4*t-s)) (Real.sin (4*t-s))

theorem H_apply (a b : ℝ) (v : E) : H a b v =
    (2:ℝ) • Z v + (7:ℝ) • (a • X v + b • Y v) := rfl

theorem H_hermitian (a b : ℝ) (x y : E) :
    ⟪x, H a b y⟫_ℂ = ⟪H a b x, y⟫_ℂ := by
  simp only [H_apply,PiLp.smul_apply,PiLp.add_apply,X_apply,Y_apply,Z_apply,inner_pair,ket_zero,ket_one,
    map_add,map_mul,map_neg,conj_I,← Complex.coe_smul,smul_eq_mul,Complex.conj_ofReal]
  ring

theorem field_cont (s : ℝ) : Continuous (field s) := by unfold field H; fun_prop

theorem field_hermitian (s : ℝ) : RelSchrodinger.Hermitian (field s) :=
  fun _ x y => H_hermitian _ _ x y

def j1 (v : E) := 7 * (⟪v, X v⟫_ℂ).re
def j2 (v : E) := 7 * (⟪v, Y v⟫_ℂ).re

theorem j1_pair (v : E) : j1 v = 14 * (v 1 * conj (v 0)).re := by
  simp [j1, inner_pair, X_apply, ket_zero, ket_one]
  ring

theorem j2_pair (v : E) : j2 v = 14 * (v 1 * conj (v 0)).im := by
  simp [j2, inner_pair, Y_apply, ket_zero, ket_one]
  ring

theorem H_zero (a b : ℝ) (v : E) :
    H a b v 0 = 2 * v 0 + 7 * ((a : ℂ) - b * I) * v 1 := by
  simp only [H_apply,Z_apply,X_apply,Y_apply,PiLp.smul_apply,PiLp.add_apply,ket_zero,
    ← Complex.coe_smul,smul_eq_mul]
  push_cast
  ring

theorem H_one (a b : ℝ) (v : E) :
    H a b v 1 = -2 * v 1 + 7 * ((a : ℂ) + b * I) * v 0 := by
  simp only [H_apply,Z_apply,X_apply,Y_apply,PiLp.smul_apply,PiLp.add_apply,ket_one,
    ← Complex.coe_smul,smul_eq_mul]
  push_cast
  ring

def r : ℝ := Real.sqrt (1 / 2)
def osc (x : ℝ) : ℂ := Complex.exp (x * I)
def u (s t : ℝ) := r * osc (-9*t+s/2)
def v (s t : ℝ) := r * osc (-5*t-s/2)

theorem osc_add (x y : ℝ) : osc x * osc y = osc (x+y) := by
  simp only [osc,← exp_add,ofReal_add,add_mul]

theorem osc_conj (x : ℝ) : conj (osc x) = osc (-x) := by
  simp [osc,← exp_conj]

theorem osc_mul_conj (x : ℝ) : osc x * conj (osc x) = 1 := by
  rw [osc_conj,osc_add,add_neg_cancel]
  simp [osc]

theorem osc_eq (x : ℝ) : osc x = (Real.cos x : ℂ) + Real.sin x * I := by
  rw [osc,exp_mul_I,ofReal_cos,ofReal_sin]

theorem r_sq : (r:ℂ) * r = 1 / 2 := by
  rw [← ofReal_mul,← sq]
  unfold r
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

theorem u_deriv (s t : ℝ) : HasDerivAt (u s) (-9 * I * u s t) t := by
  have d := ((((hasDerivAt_id' t).const_mul (-9)).add_const (s/2)).ofReal_comp.mul_const I).cexp
  convert d.const_mul (r : ℂ) using 1
  · rfl
  unfold u osc
  push_cast
  ring

theorem v_deriv (s t : ℝ) : HasDerivAt (v s) (-5 * I * v s t) t := by
  have d := ((((hasDerivAt_id' t).const_mul (-5)).sub_const (s/2)).ofReal_comp.mul_const I).cexp
  convert d.const_mul (r : ℂ) using 1
  · rfl
  unfold v osc
  push_cast
  ring

def p (s : ℝ) : RelSchrodinger.Curve E where
  pos t := ket (u s t) (v s t)
  vel t := ket (-9 * I * u s t) (-5 * I * v s t)
  diff t := ((u_deriv s t).smul_const (e 0)).fun_add ((v_deriv s t).smul_const (e 1))
  reg := by
    have hu : Continuous (u s) := continuous_iff_continuousAt.mpr fun t =>
      (u_deriv s t).continuousAt
    have hv : Continuous (v s) := continuous_iff_continuousAt.mpr fun t =>
      (v_deriv s t).continuousAt
    unfold ket
    fun_prop

theorem pos_zero (s t : ℝ) : (p s).pos t 0 = u s t := ket_zero _ _
theorem pos_one (s t : ℝ) : (p s).pos t 1 = v s t := ket_one _ _

theorem osc_sq (x : ℝ) : ((r : ℂ) * osc x) * conj ((r : ℂ) * osc x) = 1/2 := by
  rw [map_mul,conj_ofReal,mul_mul_mul_comm,r_sq,osc_mul_conj,mul_one]

theorem normalized (s t : ℝ) : ‖(p s).pos t‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),inner_pair,pos_zero,pos_one,u,v,osc_sq,osc_sq]
  norm_num

theorem coherence (s t : ℝ) :
    (p s).pos t 1 * conj ((p s).pos t 0) = (1/2) * osc (4*t-s) := by
  rw [pos_one,pos_zero,v,u,map_mul,conj_ofReal,mul_mul_mul_comm,r_sq,osc_conj,osc_add]
  congr 2
  ring

def source1 (s t : ℝ) := j1 ((p s).pos t)
def source2 (s t : ℝ) := j2 ((p s).pos t)

theorem source1_eq (s t : ℝ) : source1 s t = 7 * Real.cos (4*t-s) := by
  rw [source1,j1_pair,coherence,osc_eq]
  simp only [div_ofNat_re,div_ofNat_im,one_re,one_im,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im]
  ring

theorem source2_eq (s t : ℝ) : source2 s t = 7 * Real.sin (4*t-s) := by
  rw [source2,j2_pair,coherence,osc_eq]
  simp only [div_ofNat_re,div_ofNat_im,one_re,one_im,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im]
  ring

theorem v_from_u (s t : ℝ) : osc (4*t-s) * u s t = v s t := by
  rw [u,v,mul_left_comm,osc_add]
  congr 2
  ring

theorem u_from_v (s t : ℝ) : conj (osc (4*t-s)) * v s t = u s t := by
  rw [← v_from_u, ← mul_assoc,mul_comm (conj _), osc_mul_conj, one_mul]

theorem field_zero (s t : ℝ) : field s t ((p s).pos t) 0 = 9 * u s t := by
  have h := u_from_v s t
  rw [osc_eq,map_add,map_mul,conj_ofReal,conj_ofReal,conj_I, mul_neg,←sub_eq_add_neg] at h
  rw [field,H_zero,pos_zero,pos_one,mul_assoc (7:ℂ), h]
  ring

theorem field_one (s t : ℝ) : field s t ((p s).pos t) 1 = 5 * v s t := by
  rw [field,H_one,pos_zero,pos_one,mul_assoc (7:ℂ), ← osc_eq, v_from_u]
  ring

theorem evolves (s t : ℝ) : I • (p s).vel t = field s t ((p s).pos t) := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change (I • (p s).vel t) 0 = field s t ((p s).pos t) 0
    rw [field_zero,PiLp.smul_apply,smul_eq_mul]
    change I * ket _ _ 0 = _
    rw [ket_zero]
    linear_combination -(9 * u s t) * Complex.I_sq
  · change (I • (p s).vel t) 1 = field s t ((p s).pos t) 1
    rw [field_one,PiLp.smul_apply,smul_eq_mul]
    change I * ket _ _ 1 = _
    rw [ket_one]
    linear_combination -(5 * v s t) * Complex.I_sq

theorem stationary (s : ℝ) :
    ActionCore.Stationary (RelSchrodinger.trial 1 (field s) (p s)) := by
  rw [RelSchrodinger.stationary_iff_schrodinger _ _ _ (field_cont s) (field_hermitian s)]
  simpa only [ofReal_one,one_mul] using evolves s

theorem noncommute : ∃ w : E, X (Y w) ≠ Y (X w) := by
  refine ⟨ket 1 0,?_⟩
  intro h
  have e := congrArg (fun w : E => (w 0).im) h
  simp [X_apply,Y_apply,ket_zero,ket_one] at e
  linarith

end Qubit
