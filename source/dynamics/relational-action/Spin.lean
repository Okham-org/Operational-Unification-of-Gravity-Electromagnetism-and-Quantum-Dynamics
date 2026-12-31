import QuantumWork
import Mechanics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Exact single complex mode at unit Planck parameter, with zero free
Hamiltonian and identity coupling. The source is nonzero and constant. -/
noncomputable section
namespace Spin

open Complex

variable (a A : Mechanics.Curve)

def phase (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, a.x s * A.x s

theorem drive_cont : Continuous (fun t => a.x t * A.x t) :=
  (continuous_iff_continuousAt.mpr fun t => (a.dx t).continuousAt).mul
    (continuous_iff_continuousAt.mpr fun t => (A.dx t).continuousAt)

theorem phase_deriv (t : ℝ) : HasDerivAt (phase a A) (a.x t * A.x t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((drive_cont a A).intervalIntegrable 0 t)
    ((drive_cont a A).stronglyMeasurableAtFilter _ _) (drive_cont a A).continuousAt

def amplitude (t : ℝ) : ℂ := Complex.exp (-I * (phase a A t : ℂ))

theorem amplitude_deriv (t : ℝ) :
    HasDerivAt (amplitude a A) (amplitude a A t * (-I * (↑(a.x t * A.x t) : ℂ))) t :=
  ((phase_deriv a A t).ofReal_comp.const_mul (-I)).cexp

def p : RelSchrodinger.Curve ℂ where
  pos := amplitude a A
  vel t := amplitude a A t * (-I * (↑(a.x t * A.x t) : ℂ))
  diff := amplitude_deriv a A
  reg := (continuous_iff_continuousAt.mpr fun t => (amplitude_deriv a A t).continuousAt).mul
    (continuous_const.mul (continuous_ofReal.comp (drive_cont a A)))

theorem evolves (t : ℝ) :
    (((1:ℝ):ℂ) * I) • (p a A).vel t =
      QuantumWork.ham 0 (ContinuousLinearMap.id ℂ ℂ) a.x A.x t ((p a A).pos t) := by
  rw [QuantumWork.ham_apply, smul_eq_mul, ofReal_one, one_mul]
  change I * (amplitude a A t * (-I * ↑(a.x t * A.x t))) =
    a.x t • ((0 : ℂ) + A.x t • amplitude a A t)
  rw [zero_add, real_smul, real_smul, ofReal_mul]
  calc
    _ = -(I * I) * ((a.x t : ℂ) * ((A.x t : ℂ) * amplitude a A t)) := by ring
    _ = _ := by rw [I_mul_I, neg_neg, one_mul]

theorem source (t : ℝ) :
    QuantumWork.energy (ContinuousLinearMap.id ℂ ℂ) (p a A) t = 1 := by
  change RCLike.re (inner ℂ (amplitude a A t) (amplitude a A t)) = 1
  rw [inner_self_eq_norm_sq, amplitude, norm_exp, neg_mul, Complex.neg_re, I_mul_re,
    Complex.ofReal_im, neg_zero, neg_zero, Real.exp_zero, one_pow]

theorem free (t : ℝ) : QuantumWork.energy 0 (p a A) t = 0 := by
  change (inner ℂ ((p a A).pos t) (0 : ℂ)).re = 0
  rw [inner_zero_right, Complex.zero_re]

theorem symm_zero : QuantumWork.Symmetric (0 : ℂ →L[ℂ] ℂ) := by
  intro x y
  change inner ℂ x (0 : ℂ) = inner ℂ (0 : ℂ) y
  rw [inner_zero_right, inner_zero_left]

theorem symm_id : QuantumWork.Symmetric (ContinuousLinearMap.id ℂ ℂ) :=
  fun _ _ => rfl

end Spin
