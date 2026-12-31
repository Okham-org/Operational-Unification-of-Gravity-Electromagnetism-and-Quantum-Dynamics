import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Only the preparation data and first derivatives in the supplied matter model
   are imposed. The first result has no equation of motion for the geometry. -/
noncomputable section
namespace MatterResponse

def slope (f y : ℝ → ℝ) := deriv f 0 / deriv y 0

def traceDensity (r z : ℝ → ℝ) (ε m : ℝ) (t : ℝ) :=
  12*ε*m*z t / r t^3

def matter (r x y u v z : ℝ → ℝ) (ε m g : ℝ) (t : ℝ) :=
  ε*(m*r t*z t + g*(x t*u t + y t*v t)) / r t^4

/-- Derivatives refer to any clock with positive or negative nonzero gain a.
    Rho - 3p is for the twelve sectors, while the work is for one sector. -/
theorem source {r x y u v z : ℝ → ℝ} {a L b w Q m g ε : ℝ}
    (ha : a ≠ 0) (hQ : Q ≠ 0)
    (r0 : r 0 = 1) (x0 : x 0 = 1) (y0 : y 0 = 0)
    (u0 : u 0 = 0) (v0 : v 0 = 1) (z0 : z 0 = 0)
    (dr : HasDerivAt r L 0) (dx : HasDerivAt x b 0) (dy : HasDerivAt y (Q*a) 0)
    (du : HasDerivAt u (-2*m*a) 0) (dv : HasDerivAt v w 0)
    (dz : HasDerivAt z (2*g*a) 0) :
    let U := -slope u y / 2
    let W := slope (matter r x y u v z ε m g) y
    U = m/Q ∧ W = ε*g ∧ slope (traceDensity r z ε m) y = 24*U*W := by
  have tr := (dz.const_mul (12*ε*m)).div (dr.pow 3) (by simp [r0])
  have mat := (((dr.const_mul m).mul dz).add
    (((dx.mul du).add (dy.mul dv)).const_mul g) |>.const_mul ε).div
    (dr.pow 4) (by simp [r0])
  have hm : HasDerivAt (matter r x y u v z ε m g) (ε*g*(Q*a)) 0 := by
    apply mat.congr_deriv
    simp [r0,x0,y0,u0,v0,z0]
    ring
  have ht : HasDerivAt (traceDensity r z ε m) (24*ε*m*g*a) 0 := by
    apply tr.congr_deriv
    simp [r0,z0]
    ring
  simp only [slope,ht.deriv,hm.deriv,dy.deriv,du.deriv]
  refine ⟨?_,?_,?_⟩ <;> field_simp

/-- A constant cosmological term changes the intercept and cancels in
    the derivative. The trace equation itself is an additional hypothesis. -/
theorem einstein {R Θ y : ℝ → ℝ} {c Λ G U W : ℝ}
    (hc : 0 < c) (hu : U ≠ 0) (hw : W ≠ 0)
    (d : DifferentiableAt ℝ Θ 0) (hz : Θ 0 = 0)
    (law : ∀ᶠ t in nhds (0:ℝ), R t = 4*Λ + (8*Real.pi*G/c^4)*Θ t)
    (resp : slope Θ y = 24*U*W) :
    R 0 = 4*Λ ∧ G = c^4*slope R y/(192*Real.pi*U*W) := by
  have h := ((d.hasDerivAt.const_mul (8*Real.pi*G/c^4)).const_add (4*Λ)).congr_of_eventuallyEq law
  refine ⟨by rw [law.self_of_nhds,hz,mul_zero,add_zero],?_⟩
  unfold slope at resp ⊢
  rw [h.deriv,mul_div_assoc _ (deriv Θ 0) (deriv y 0),resp]
  have hp := Real.pi_pos
  field_simp
  ring

/-- The trace law is assumed for each of two events. Taking differences
    removes the common intercept. A nonzero source contrast is needed to
    invert this relation. No clock or sector multiplicity occurs here. -/
theorem finite_trace {R₁ R₂ Θ₁ Θ₂ c Λ G : ℝ} (hc : 0 < c)
    (a : R₁ = 4*Λ + (8*Real.pi*G/c^4)*Θ₁)
    (b : R₂ = 4*Λ + (8*Real.pi*G/c^4)*Θ₂) :
    R₂-R₁ = (8*Real.pi*G/c^4)*(Θ₂-Θ₁) ∧
    (Θ₂ ≠ Θ₁ → (R₂-R₁)/(Θ₂-Θ₁) = 8*Real.pi*G/c^4) ∧
    (Θ₂ = Θ₁ → R₂ = R₁) ∧
    (Θ₂ ≠ Θ₁ → G = c^4*(R₂-R₁)/(8*Real.pi*(Θ₂-Θ₁))) := by
  have eq : R₂-R₁ = (8*Real.pi*G/c^4)*(Θ₂-Θ₁) := by rw [a,b]; ring
  refine ⟨eq,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · rw [eq,mul_div_cancel_right₀ _ (sub_ne_zero.mpr h)]
  · rw [b,a,h]
  · have ne := sub_ne_zero.mpr h
    have hp := Real.pi_pos
    rw [eq]
    field_simp


end MatterResponse
