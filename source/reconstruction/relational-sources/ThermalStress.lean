import Hydrostatic

/-!
Compatibility of a spectral scaling exponent with fluid stress.
No field equation or inverse-square spatial profile enters this argument.
-/
noncomputable section
namespace ThermalStress
open Set Filter RadiativeBalance

variable {N ρ p T : ℝ → ℝ} {a b x c w : ℝ} {k : ℕ}

/-- The exponent is k+1. The input compares a mode of a positive
thermal family, without specifying the equation of state. -/
def LocalLaw (N ρ : ℝ → ℝ) (k : ℕ) (x : ℝ) : Prop :=
  0 < N x ∧ DifferentiableAt ℝ N x ∧ DifferentiableAt ℝ ρ x ∧
  HasDerivAt (fun y => ρ y * N y^(k+1)) 0 x

theorem spectrum (hn : 0 < N x) (ht : 0 < T x)
    (dn : DifferentiableAt ℝ N x) (dr : DifferentiableAt ℝ ρ x)
    (h : ∀ᶠ y in nhds x, 0 < T y ∧ ρ y = c * T y^(k+1) ∧
       Link (T x) (T y) (N y / N x)) : LocalLaw N ρ k x := by
  refine ⟨hn,dn,dr,?_⟩
  apply (hasDerivAt_const x (c * (T x * N x)^(k+1))).congr_of_eventuallyEq
  filter_upwards [h] with y hy
  have e := (div_eq_div_iff hn.ne' hy.1.ne').mp ((link_iff ht hy.1).mp hy.2.2)
  change ρ y * N y^(k+1) = _
  rw [hy.2.1, mul_assoc, ← mul_pow, mul_comm (T y), e]

theorem differential (h : LocalLaw N ρ k x) :
    deriv ρ x * N x + (k+1:ℝ) * ρ x * deriv N x = 0 := by
  have d := (h.2.2.1.hasDerivAt.fun_mul (h.2.1.hasDerivAt.fun_pow (k+1))).unique h.2.2.2
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ] at d
  apply mul_right_cancel₀ (pow_ne_zero k h.1.ne')
  linear_combination d

def Fluid (N ρ p : ℝ → ℝ) (x : ℝ) : Prop :=
  DifferentiableAt ℝ p x ∧ deriv p x = -(ρ x + p x) * (deriv N x / N x)

/-- A pressure offset proportional to 1/N remains possible. -/
theorem first_integral (h : LocalLaw N ρ k x) (hp : Fluid N ρ p x) :
    HasDerivAt (fun y => N y * (k*p y - ρ y)) 0 x := by
  have d := h.2.1.hasDerivAt.fun_mul
    ((hp.1.hasDerivAt.const_mul (k:ℝ)).fun_sub h.2.2.1.hasDerivAt)
  apply d.congr_deriv
  have balance := hp.2
  have pos := h.1
  field_simp at balance
  linear_combination k * balance - differential h

theorem one_anchor (h : ∀ x ∈ Icc a b, LocalLaw N ρ k x)
    (f : ∀ x ∈ Icc a b, Fluid N ρ p x) (anchor : k*p a = ρ a)
    (hx : x ∈ Icc a b) : k*p x = ρ x := by
  have d := fun y hy => first_integral (h y hy) (f y hy)
  have e := constant_of_has_deriv_right_zero
    (fun z hz => (d z hz).continuousAt.continuousWithinAt)
    (fun z hz => (d z (Ico_subset_Icc_self hz)).hasDerivWithinAt) x hx
  rw [anchor, sub_self, mul_zero] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (h x hx).1.ne')

/-- At nonzero slope, a fixed linear equation of state determines the
thermal exponent and conversely. No matching at a boundary is required. -/
theorem selection (h : LocalLaw N ρ k x) (hr : 0 < ρ x) (gradient : deriv N x ≠ 0) :
    Fluid N ρ (fun y => w*ρ y) x ↔ k*w = 1 := by
  have d := h.2.2.1.hasDerivAt.const_mul w
  have pos := h.1
  constructor
  · intro f
    have e := f.2
    rw [d.deriv] at e
    field_simp at e
    apply sub_eq_zero.mp
    apply mul_right_cancel₀ (mul_ne_zero hr.ne' gradient)
    linear_combination w * differential h - e
  · intro e
    refine ⟨d.differentiableAt,?_⟩
    rw [d.deriv]
    field_simp
    linear_combination w * differential h - ρ x * deriv N x * e

theorem photons (h : LocalLaw N ρ 3 x) (hr : 0 < ρ x) (gradient : deriv N x ≠ 0) :
    Fluid N ρ (fun y => w*ρ y) x ↔ w = 1/3 := by
  rw [selection h hr gradient]
  norm_num
  constructor <;> intro t <;> linarith

end ThermalStress
