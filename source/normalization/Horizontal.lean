import Latitude
import SpinPhase

/-!
Prescribed ideal control on a single two-level system over 0 ≤ t ≤ 1.
The two components receive a common scalar shift relative to an idle
reference arm. This is separate from the self-consistent field evolution.
No collective response or independent calibration is inferred here.
-/
noncomputable section
namespace Horizontal
open Complex
open scoped InnerProductSpace ComplexConjugate
open Qubit (E)
open SpinPhase (phase)

def angle (s t : ℝ) := -2 * Real.pi * s * t
def w (s : ℝ) := SpinPhase.lift (angle s) (Latitude.v s)

/-- Diagonal Hermitian operator with eigenvalues 2πs and 2π(s−1). -/
def H (s : ℝ) : E →L[ℂ] E :=
  (((-2 * Real.pi : ℝ) : ℂ)) • Qubit.rank 1 1 +
  (((2 * Real.pi * s : ℝ) : ℂ)) • ContinuousLinearMap.id ℂ E

theorem apply_H (s : ℝ) (p : E) :
    H s p = Latitude.drive p + (((2*Real.pi*s:ℝ):ℂ)) • p := by
  change (((-2 * Real.pi:ℝ):ℂ)) • (p 1 • Qubit.e 1) + (((2*Real.pi*s:ℝ):ℂ)) • p = _
  rw [smul_smul,Latitude.drive,Qubit.ket,zero_smul,zero_add]

theorem hermitian (s : ℝ) (u v : E) :
    ⟪u,H s v⟫_ℂ = ⟪H s u,v⟫_ℂ := by
  simp only [apply_H,inner_add_right,inner_add_left,inner_smul_right,inner_smul_left,
    Latitude.drive,Qubit.inner_pair,Qubit.ket_zero,Qubit.ket_one,
    map_mul,conj_ofReal,map_zero]
  ring

theorem normalized {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (t : ℝ) :
    ‖w s t‖ = 1 := by
  rw [w,SpinPhase.lift,norm_smul,SpinPhase.phase_norm,Latitude.normalized hs hu,one_mul]

theorem velocity (s t : ℝ) : HasDerivAt (w s)
    (SpinPhase.tangent (phase (angle s t)) (-2*Real.pi*s)
      (Latitude.v s t) (deriv (Latitude.v s) t)) t := by
  have d : HasDerivAt (angle s) (-2*Real.pi*s) t := by
    have h := (hasDerivAt_id' t).const_mul (-2*Real.pi*s)
    rw [mul_one] at h
    exact h
  exact SpinPhase.lift_deriv d (Latitude.velocity s t).differentiableAt.hasDerivAt

theorem driven (s t : ℝ) : I • deriv (w s) t = H s (w s t) := by
  rw [(velocity s t).deriv,SpinPhase.tangent,smul_comm I,smul_add,Latitude.driven,
    smul_smul,w,SpinPhase.lift,map_smul,apply_H]
  have eq : I * (((-2*Real.pi*s:ℝ):ℂ) * I) = ((2*Real.pi*s:ℝ):ℂ) := by
    rw [mul_left_comm,I_mul_I]
    push_cast
    ring
  rw [eq]

/-- The energy expectation vanishes identically in this driving frame. -/
theorem energy {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (t : ℝ) :
    ⟪w s t,H s (w s t)⟫_ℂ = 0 := by
  rw [w,SpinPhase.lift,map_smul,SpinPhase.cancel (SpinPhase.phase_norm _),apply_H,
    inner_add_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
    Latitude.normalized hs hu,Qubit.inner_pair,Latitude.drive,Qubit.ket_zero,
    Qubit.ket_one,Latitude.v,Qubit.ket_one,mul_assoc,Latitude.population hs]
  push_cast
  ring

theorem horizontal {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (t : ℝ) :
    ⟪w s t,deriv (w s) t⟫_ℂ = 0 := by
  have eq := energy hs hu t
  rw [← driven,inner_smul_right] at eq
  exact (mul_eq_zero.mp eq).resolve_left I_ne_zero

theorem initial (s : ℝ) : w s 0 = Latitude.v s 0 := by
  simp [w,SpinPhase.lift,angle,phase]

theorem endpoint (s : ℝ) :
    w s 1 = phase (-2*Real.pi*s) • w s 0 := by
  rw [initial,w,SpinPhase.lift,Latitude.closed,angle,mul_one]

/-- The ideal complex overlap with the unshifted initial state of one copy. -/
theorem overlap {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) :
    ⟪w s 0,w s 1⟫_ℂ = phase (-2*Real.pi*s) := by
  rw [endpoint,inner_smul_right,inner_self_eq_norm_sq_to_K,normalized hs hu]
  simp

/-- Giving the reference the same scalar phase removes the contrast. -/
theorem shared_reference {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) :
    ⟪phase (-2*Real.pi*s) • w s 0,w s 1⟫_ℂ = 1 := by
  rw [← endpoint,inner_self_eq_norm_sq_to_K,normalized hs hu]
  simp

end Horizontal
