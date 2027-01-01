import AnalogWide
noncomputable section
namespace Analog
open Real

/-- A one-update delay replaces the live quadrature by the previous one. -/
def delayed (g : ℝ) (p : ℝ × ℝ) := (p.2, p.2 - g * sin p.1)

theorem delay_cycle :
    let a := π/2
    let d := delayed a
    d (a,a) = (a,0) ∧ d (a,0) = (0,-a) ∧ d (0,-a) = (-a,-a) ∧
    d (-a,-a) = (-a,0) ∧ d (-a,0) = (0,a) ∧ d (0,a) = (a,a) := by
  simp [delayed]

theorem delay_difference (σ κ : ℝ) (h : κ * ArmProjection.radius σ = π/2) :
    step σ κ (step σ κ (π/2)) = 0 ∧
    (delayed (π/2) (delayed (π/2) (π/2,π/2))).2 = -(π/2) ∧ -(π/2) ≠ 0 := by
  simp [law, h, delayed, Real.pi_ne_zero]

#print axioms delay_cycle
#print axioms delay_difference
end Analog
