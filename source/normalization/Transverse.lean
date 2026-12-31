import Horizontal

/-!
An externally controlled traceless generator for the same horizontal lift.
Only the latitude projector is needed, independent of the spinor phase.
The result concerns one state and an unshifted reference.
-/
noncomputable section
namespace Transverse
open Complex
open scoped InnerProductSpace ComplexConjugate
open Qubit (E e)
open Latitude (v)
open Horizontal (w)

def proj (u : E) : E →L[ℂ] E := (innerSL ℂ u).smulRight u

theorem phase_free (u : E) {z : ℂ} (hz : ‖z‖ = 1) :
    proj (z • u) = proj u := by
  ext1 p
  change ⟪z • u,p⟫_ℂ • (z • u) = ⟪u,p⟫_ℂ • u
  rw [inner_smul_left,smul_smul,mul_comm _ z,← mul_assoc,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,hz]
  simp

/-- Trace in the two orthonormal coordinate vectors. -/
def tr (D : E →L[ℂ] E) := D (e 0) 0 + D (e 1) 1

theorem trace_H (s : ℝ) :
    tr (Horizontal.H s) = ((2*Real.pi*(2*s-1):ℝ):ℂ) := by
  rw [tr,Horizontal.apply_H,Horizontal.apply_H]
  simp [PiLp.add_apply,PiLp.smul_apply,Latitude.drive,Qubit.ket_zero,Qubit.ket_one,
    e,EuclideanSpace.single]
  ring

def H (s t : ℝ) : E →L[ℂ] E :=
  Horizontal.H s - tr (Horizontal.H s) • (ContinuousLinearMap.id ℂ E - proj (v s t))

theorem apply_H (s t : ℝ) (p : E) :
    H s t p = Horizontal.H s p - tr (Horizontal.H s) •
      (p - ⟪v s t,p⟫_ℂ • v s t) := rfl

theorem hermitian (s t : ℝ) (p q : E) :
    ⟪p,H s t q⟫_ℂ = ⟪H s t p,q⟫_ℂ := by
  simp only [apply_H,trace_H,inner_sub_left,inner_sub_right,inner_smul_left,
    inner_smul_right,Horizontal.hermitian,conj_ofReal,inner_conj_symm]
  ring

theorem traceless {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (t : ℝ) :
    tr (H s t) = 0 := by
  have h : v s t 0 * conj (v s t 0) + v s t 1 * conj (v s t 1) = 1 := by
    rw [← Qubit.inner_pair,inner_self_eq_norm_sq_to_K,Latitude.normalized hs hu]
    simp
  rw [tr,apply_H,apply_H]
  simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,e,
    EuclideanSpace.inner_single_right,one_mul]
  have a : EuclideanSpace.single (0:Fin 2) (1:ℂ) 0 = 1 := by simp [EuclideanSpace.single]
  have b : EuclideanSpace.single (1:Fin 2) (1:ℂ) 1 = 1 := by simp [EuclideanSpace.single]
  rw [a,b]
  unfold tr e
  linear_combination ((Horizontal.H s) (EuclideanSpace.single 0 1) 0 +
    (Horizontal.H s) (EuclideanSpace.single 1 1) 1) * h

theorem driven {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (t : ℝ) :
    I • deriv (w s) t = H s t (w s t) := by
  rw [Horizontal.driven,apply_H]
  have fixed : ⟪v s t,w s t⟫_ℂ • v s t = w s t := by
    rw [w,SpinPhase.lift,inner_smul_right,inner_self_eq_norm_sq_to_K,Latitude.normalized hs hu]
    simp
  rw [fixed,sub_self,smul_zero,sub_zero]

theorem protocol {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) :
    (∀ t, tr (H s t) = 0 ∧ I • deriv (w s) t = H s t (w s t) ∧
      ⟪w s t,H s t (w s t)⟫_ℂ = 0) ∧
    ⟪w s 0,w s 1⟫_ℂ = SpinPhase.phase (-2*Real.pi*s) := by
  refine ⟨fun t => ⟨traceless hs hu t,driven hs hu t,?_⟩,Horizontal.overlap hs hu⟩
  rw [← driven hs hu,Horizontal.driven,Horizontal.energy hs hu]

end Transverse
