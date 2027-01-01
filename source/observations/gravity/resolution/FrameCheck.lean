import Resolution

/-! A finite algebraic frame check for the shared-screen convention.
The pair (x,y) uses Resolution.shear x y = x²/2 + 2y².
The map below is a quarter turn in the normalized coordinates
(x/√2, √2*y), not a quarter turn in the raw components. -/
namespace FrameCheck
noncomputable section

def rotX (_x y : ℝ) : ℝ := -2*y
def rotY (x _y : ℝ) : ℝ := x/2

theorem power_rot (x y : ℝ) :
    Resolution.shear (rotX x y) (rotY x y) = Resolution.shear x y := by
  unfold Resolution.shear rotX rotY
  ring

def pairGap (x₁ y₁ x₂ y₂ : ℝ) : ℝ :=
  (Resolution.shear x₁ y₁ + Resolution.shear x₂ y₂)/2 -
    Resolution.shear ((x₁+x₂)/2) ((y₁+y₂)/2)

theorem pairGap_difference (x₁ y₁ x₂ y₂ : ℝ) :
    pairGap x₁ y₁ x₂ y₂ = Resolution.shear (x₁-x₂) (y₁-y₂)/4 := by
  unfold pairGap Resolution.shear
  ring

theorem common_rotation (x₁ y₁ x₂ y₂ : ℝ) :
    pairGap (rotX x₁ y₁) (rotY x₁ y₁)
      (rotX x₂ y₂) (rotY x₂ y₂) = pairGap x₁ y₁ x₂ y₂ := by
  unfold pairGap Resolution.shear rotX rotY
  ring

theorem sample_rotation_counterexample :
    pairGap 2 0 2 0 = 0 ∧
    pairGap 2 0 (rotX 2 0) (rotY 2 0) = 1 ∧
    Resolution.shear (rotX 2 0) (rotY 2 0) = Resolution.shear 2 0 := by
  norm_num [pairGap, Resolution.shear, rotX, rotY]

end
end FrameCheck
