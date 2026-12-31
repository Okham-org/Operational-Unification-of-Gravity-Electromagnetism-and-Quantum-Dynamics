import HilbertMatter
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
Kinematics of prescribed closed curves of unit spinors. The time parameter
runs from zero to one. No implementation by the coupled field equations is
assumed. Only the last statement invokes an independent cancellation of
the other action terms in a hypothetical interferometric comparison.
-/
noncomputable section
namespace Latitude
open Complex
open scoped InnerProductSpace ComplexConjugate
open Qubit (E ket e osc)

def lower (s t : ℝ) : ℂ := (Real.sqrt s : ℂ) * osc (2*Real.pi*t)
def v (s t : ℝ) : E := ket (Real.sqrt (1-s)) (lower s t)

theorem closed (s : ℝ) : v s 1 = v s 0 := by
  simp [v,lower,Qubit.osc_eq,Real.cos_two_pi,Real.sin_two_pi]

theorem population {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    lower s t * conj (lower s t) = (s : ℂ) := by
  rw [lower,map_mul,conj_ofReal,mul_mul_mul_comm,Qubit.osc_mul_conj,
    mul_one,← ofReal_mul,← sq,Real.sq_sqrt hs]

theorem normalized {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (t : ℝ) :
    ‖v s t‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),Qubit.inner_pair,v,Qubit.ket_zero,
    Qubit.ket_one,population hs,conj_ofReal,← ofReal_mul,← sq,
    Real.sq_sqrt (sub_nonneg.mpr hu)]
  simp

theorem velocity (s t : ℝ) : HasDerivAt (v s)
    (ket 0 (((2*Real.pi:ℝ):ℂ)*I*lower s t)) t := by
  have d := (((hasDerivAt_id' t).const_mul (2*Real.pi)).ofReal_comp.mul_const I).cexp
  have h : HasDerivAt (lower s) (((2*Real.pi:ℝ):ℂ)*I*lower s t) t := by
    convert d.const_mul (Real.sqrt s:ℂ) using 1
    · rfl
    unfold lower Qubit.osc
    push_cast
    ring
  exact ((hasDerivAt_const t (Real.sqrt (1-s):ℂ)).smul_const (e 0)).fun_add
    (h.smul_const (e 1))

theorem kinetic {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    HilbertMatter.kinetic (v s t) (deriv (v s) t) = -2 * Real.pi * s := by
  rw [(velocity s t).deriv,HilbertMatter.kinetic,Qubit.inner_pair,v,
    Qubit.ket_zero,Qubit.ket_one,Qubit.ket_one,zero_mul,zero_add,mul_assoc,
    population hs]
  simp

theorem integrated {s : ℝ} (hs : 0 ≤ s) :
    (∫ t in (0:ℝ)..1, HilbertMatter.kinetic (v s t) (deriv (v s) t)) =
      -2 * Real.pi * s := by
  simp_rw [kinetic hs]
  simp [intervalIntegral.integral_const]

def action (A s : ℝ) :=
  ∫ t in (0:ℝ)..1, A * HilbertMatter.kinetic (v s t) (deriv (v s) t)

theorem weighted {s : ℝ} (hs : 0 ≤ s) (A : ℝ) :
    action A s = -2 * Real.pi * A * s := by
  rw [action,intervalIntegral.integral_const_mul,integrated hs]
  ring

theorem poles (t : ℝ) :
    v 0 t = e 0 ∧ v 1 t = osc (2*Real.pi*t) • e 1 := by
  simp [v,lower,Qubit.ket]

/-- Away from the poles the initial and halfway spinors do not even
    belong to the same complex line. This is a path of different rays. -/
theorem different_rays {s : ℝ} (hs : 0 < s) (hu : s < 1) :
    ¬ ∃ z : ℂ, v s (1/2) = z • v s 0 := by
  rintro ⟨z,h⟩
  have h₀ := congrArg (fun p : E => p 0) h
  have h₁ := congrArg (fun p : E => p 1) h
  simp only [v,Qubit.ket_zero,Qubit.ket_one,PiLp.smul_apply,smul_eq_mul] at h₀ h₁
  have nz : (Real.sqrt (1-s) : ℂ) ≠ 0 := ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (sub_pos.mpr hu)).ne'
  have hz : z = 1 := mul_right_cancel₀ nz (h₀.symm.trans (one_mul _).symm)
  have hp : (Real.sqrt s : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne'
  rw [hz,one_mul,lower,lower,show 2*Real.pi*(1/2) = Real.pi by ring] at h₁
  have eq := mul_left_cancel₀ hp h₁
  norm_num [Qubit.osc_eq] at eq

/-- Total and reference actions have equal residual contributions.
    No such physical cancellation follows from the path alone. -/
theorem isolated {s A S R : ℝ} (hs : 0 ≤ s) (cancel : S = action A s + R) :
    S - R = -2 * Real.pi * A * s := by
  rw [cancel,add_sub_cancel_right,weighted hs]

/-- On a solution of the spinor equation i dv = H v the kinetic
    integrand equals the energy expectation. Here H denotes H v. -/
theorem on_shell (v dv H : E) (law : I • dv = H) :
    HilbertMatter.kinetic v dv - (⟪v,H⟫_ℂ).re = 0 := by
  rw [← law,inner_smul_right,HilbertMatter.kinetic]
  simp

theorem on_background (a x y : ℝ) (v dv : E) (ha : 0 < a)
    (law : I • dv = HilbertMatter.ham a x y v) :
    HilbertMatter.density (HilbertMatter.kinetic v dv) (HilbertMatter.free v)
      (HilbertMatter.coupling x y v) (HilbertMatter.q0 a) = 0 := by
  rw [HilbertMatter.on_background a x y v dv ha]
  exact on_shell v dv _ law

/-- A prescribed two-level drive diag(0,-2π), separate from the coupled model. -/
def drive (p : E) := ket 0 (((-2*Real.pi:ℝ):ℂ) * p 1)

theorem driven (s t : ℝ) : I • deriv (v s) t = drive (v s t) := by
  rw [(velocity s t).deriv,drive,v,Qubit.ket_one]
  ext i
  fin_cases i <;> simp [Qubit.ket_zero,Qubit.ket_one,mul_assoc]
  ring_nf
  simp

theorem driven_cancellation (s t : ℝ) :
    HilbertMatter.kinetic (v s t) (deriv (v s) t) -
    (⟪v s t,drive (v s t)⟫_ℂ).re = 0 := on_shell _ _ _ (driven s t)

end Latitude
