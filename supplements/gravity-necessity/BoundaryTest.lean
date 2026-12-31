import Mathlib.Tactic

/-!
The surface is at outward proper distance h = 0. Only the exterior
derivative is used, allowing a different interior. The mean curvature
is the sum of the two principal curvatures, positive for an outward
Euclidean sphere. The round area, the proper-distance chart and the
Schwarzschild radial equation are geometric inputs.
-/
noncomputable section
namespace BoundaryTest
open Set

def area (r : ℝ → ℝ) (h : ℝ) := 4 * Real.pi * (r h)^2

/-- Outward logarithmic area gradient on the static slice. -/
def H (r : ℝ → ℝ) := derivWithin (fun h => Real.log (area r h)) (Ici 0) 0

def geom (R h : ℝ) := (R*h/2)^2

def mass (R h : ℝ) := R/2 * (1 - geom R h)

def KH (R h₁ h₂ E : ℝ) := -R^3 * (h₂^2 - h₁^2) / (8*E)

/-- The clock channel uses the recorded rates, which need not be calibrated. -/
def KN (R n₁ n₂ E : ℝ) := -R * (n₂^2 - n₁^2) / (2*E)

def bias (R h n : ℝ) := n^2 - geom R h

variable {R v μ E : ℝ} {r : ℝ → ℝ}

theorem area_gradient (rad : r 0 = R) (pos : 0 < R)
    (diff : HasDerivWithinAt r v (Ici 0) 0) : H r = 2*v/R := by
  have p := Real.pi_pos
  have f := (diff.fun_pow 2).const_mul (4*Real.pi)
  have nz : 4 * Real.pi * (r 0)^2 ≠ 0 := by rw [rad]; positivity
  have D := (f.log nz).derivWithin (uniqueDiffOn_Ici 0 0 (by simp))
  unfold H area
  rw [D, rad]
  norm_num
  field_simp

/-- The squared radial derivative is the only Schwarzschild input.
It is independent of the reported surface clock readings. -/
theorem recover (rad : r 0 = R) (pos : 0 < R)
    (diff : HasDerivWithinAt r v (Ici 0) 0) (vac : v^2 = 1 - 2*μ/R) :
    mass R (H r) = μ := by
  rw [area_gradient rad pos diff]
  unfold mass geom
  rw [show R * (2*v/R) / 2 = v by field_simp, vac]
  field_simp
  ring

theorem fixed_radius (R h₁ h₂ : ℝ) :
    mass R h₂ - mass R h₁ = -R^3 * (h₂^2 - h₁^2) / 8 := by
  unfold mass geom
  ring

theorem from_boundary {r₁ r₂ : ℝ → ℝ} {v₁ v₂ μ₁ μ₂ : ℝ}
    (pos : 0 < R) (nz : E ≠ 0)
    (rad₁ : r₁ 0 = R) (rad₂ : r₂ 0 = R)
    (diff₁ : HasDerivWithinAt r₁ v₁ (Ici 0) 0)
    (diff₂ : HasDerivWithinAt r₂ v₂ (Ici 0) 0)
    (vac₁ : v₁^2 = 1 - 2*μ₁/R) (vac₂ : v₂^2 = 1 - 2*μ₂/R) :
    KH R (H r₁) (H r₂) E = (μ₂ - μ₁)/E := by
  rw [← recover rad₁ pos diff₁ vac₁, ← recover rad₂ pos diff₂ vac₂, fixed_radius]
  unfold KH
  field_simp

/-- Two equivalent ways to difference a two-by-two array. -/
theorem regroup (a b c d : ℝ) :
    (a - b) - (c - d) = (a - c) - (b - d) := by ring

/-- The signed mismatch is expressed entirely in squared-rate offsets. -/
theorem discrepancy (R h₁ h₂ n₁ n₂ E : ℝ) :
    KN R n₁ n₂ E - KH R h₁ h₂ E =
      -R * (bias R h₂ n₂ - bias R h₁ n₁) / (2*E) := by
  unfold bias
  rw [regroup]
  unfold KN KH geom
  ring

theorem detection {h₁ h₂ n₁ n₂ : ℝ} (pos : 0 < R) (nz : E ≠ 0) :
    KN R n₁ n₂ E = KH R h₁ h₂ E ↔ bias R h₂ n₂ = bias R h₁ n₁ := by
  rw [← sub_eq_zero, discrepancy, div_eq_zero_iff, mul_eq_zero]
  simp [pos.ne', nz, sub_eq_zero]

/-- With one calibrated state, agreement tests the absolute rate at the other
state, provided the positive branches have been selected. -/
theorem anchor {h₁ h₂ n₁ n₂ : ℝ} (pos : 0 < R) (nz : E ≠ 0)
    (start : n₁ = R*h₁/2) (ph : 0 < h₂) (pn : 0 < n₂) :
    KN R n₁ n₂ E = KH R h₁ h₂ E ↔ n₂ = R*h₂/2 := by
  rw [detection pos nz, start]
  unfold bias geom
  rw [sub_self, sub_eq_zero, sq_eq_sq₀ pn.le (by positivity)]

/-- A common affine gain on squared rates multiplies the response. -/
theorem gain {h₁ h₂ n₁ n₂ g b : ℝ}
    (a₁ : n₁^2 = g * geom R h₁ + b) (a₂ : n₂^2 = g * geom R h₂ + b) :
    KN R n₁ n₂ E = g * KH R h₁ h₂ E := by
  unfold KN KH
  rw [a₁,a₂]
  unfold geom
  ring

/-- A positive, nonzero response with a hidden common offset. All reported
rates and geometric rates lie between zero and one. The example uses
dimensionless numerical readings in fixed length and energy units. -/
theorem hidden :
    mass 2 (4/5) = 9/25 ∧ mass 2 (2/5) = 21/25 ∧
    bias 2 (4/5) (7/10) = -3/20 ∧ bias 2 (2/5) (1/10) = -3/20 ∧
    KH 2 (4/5) (2/5) 1 = 12/25 ∧ KN 2 (7/10) (1/10) 1 = 12/25 := by
  norm_num [mass, geom, bias, KN, KH]

/-- For signed transfers, a tolerance in response units translates to a
tolerance on the change of squared-rate offset. The level remains free. -/
theorem tolerance {h₁ h₂ n₁ n₂ δ : ℝ} (pos : 0 < R) (nz : E ≠ 0) :
    |KN R n₁ n₂ E - KH R h₁ h₂ E| ≤ δ ↔
      |bias R h₂ n₂ - bias R h₁ n₁| ≤ 2 * |E| * δ / R := by
  rw [discrepancy, abs_div, abs_mul, abs_neg, abs_of_pos pos, abs_mul,
    abs_of_pos (show (0:ℝ) < 2 by norm_num),
    div_le_iff₀ (by positivity), le_div_iff₀ pos, mul_comm R, mul_comm δ]

/-- A calibrated source law makes the surface clock estimate a proxy
for the pair coefficient. Its test against the geometry still needs
one state-level anchor to identify an offset. -/
theorem comparison {h₁ h₂ n₁ n₂ k : ℝ} (pos : 0 < R) (nz : E ≠ 0)
    (source : n₂^2 - n₁^2 = 2*k*E) :
    -R*k = KH R h₁ h₂ E ↔ bias R h₂ n₂ = bias R h₁ n₁ := by
  have eq : KN R n₁ n₂ E = -R*k := by
    unfold KN
    rw [source]
    field_simp
  rw [← eq, detection pos nz]

end BoundaryTest
