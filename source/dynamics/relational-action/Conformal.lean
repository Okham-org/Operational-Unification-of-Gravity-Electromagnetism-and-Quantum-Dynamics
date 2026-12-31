import Mechanics
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
Conformal lapse B, scale x, transverse mode y.  Time derivatives v,w
are varied together with x,y.  The prescribed matter data u,j,z remain
fixed during these three independent variations.
-/
noncomputable section
namespace Conformal
open Mechanics ActionCore

def density (Λ κ k x v y w B u j z : ℝ) : ℝ :=
  -3 * v^2 / B - Λ * x^4 * B +
    κ * (w^2 / (2 * B) - B * k^2 * y^2 / 2 - x * B * (u + y * j) + z)

/-- Vary B in the original density, then evaluate its derivative at B=1. -/
theorem lapse_deriv (Λ κ k x v y w u j z : ℝ) :
    HasDerivAt (fun B => density Λ κ k x v y w B u j z)
      (3 * v^2 - Λ * x^4 - κ * (w^2 / 2 + k^2 * y^2 / 2 + x * (u + y * j))) 1 := by
  have hb := hasDerivAt_id' (1 : ℝ)
  have hg := ((hasDerivAt_const (1 : ℝ) (-3 * v^2)).div hb (by norm_num)).sub
    (hb.const_mul (Λ * x^4))
  have hm := ((hasDerivAt_const (1 : ℝ) (w^2)).div (hb.const_mul 2) (by norm_num)).sub
    (((hb.mul_const (k^2)).mul_const (y^2)).div_const 2)
  have hc := (hb.const_mul x).mul_const (u + y * j)
  unfold density
  convert hg.add (((hm.sub hc).add_const z).const_mul κ) using 1
  ring

/-- The lapse equation is the vanishing derivative, at each instant. -/
theorem lapse_iff (Λ κ k x v y w u j z : ℝ) :
    HasDerivAt (fun B => density Λ κ k x v y w B u j z) 0 1 ↔
      3 * v^2 - Λ * x^4 - κ * (w^2 / 2 + k^2 * y^2 / 2 + x * (u + y * j)) = 0 := by
  have h := lapse_deriv Λ κ k x v y w u j z
  exact ⟨fun h0 => h.unique h0, fun he => he ▸ h⟩

theorem density_one (Λ κ k x v y w u j z : ℝ) :
    density Λ κ k x v y w 1 u j z =
      -3 * v^2 - Λ * x^4 + κ * (w^2 / 2 - k^2 * y^2 / 2 - x * (u + y * j) + z) := by
  simp [density]

variable (Λ κ k : ℝ) (a A : Curve) (u j z : ℝ → ℝ)
  (cu : Continuous u) (cj : Continuous j) (cz : Continuous z)

/-- Full density at unit conformal lapse, varying the scale. -/
def scale (cu : Continuous u) (cj : Continuous j) (cz : Continuous z) : Density where
  L := fun t x v => density Λ κ k x v (A.x t) (A.v t) 1 (u t) (j t) (z t)
  X := fun t x _ => -4 * Λ * x^3 - κ * (u t + A.x t * j t)
  P := fun _ _ v => -6 * v
  cL := by
    have := cx A
    have := A.cv
    simp only [density_one]
    fun_prop
  cX := by have := cx A; fun_prop
  cP := by fun_prop
  diff := by
    intro t x v h r e
    simp only [density_one]
    have hx := ((hasDerivAt_id' e).mul_const h).const_add x
    have hv := ((hasDerivAt_id' e).mul_const r).const_add v
    have hg := ((hv.pow 2).const_mul (-3)).sub ((hx.pow 4).const_mul Λ)
    have hm := ((hx.mul_const (u t + A.x t * j t)).const_sub
      ((A.v t)^2 / 2 - k^2 * (A.x t)^2 / 2)).add_const (z t)
    convert hg.add (hm.const_mul κ) using 1
    norm_num
    ring

/-- Same density and lapse, now varying the transverse potential. -/
def potential (cu : Continuous u) (cj : Continuous j) (cz : Continuous z) : Density where
  L := fun t y w => density Λ κ k (a.x t) (a.v t) y w 1 (u t) (j t) (z t)
  X := fun t y _ => κ * (-(k^2) * y - a.x t * j t)
  P := fun _ _ w => κ * w
  cL := by
    have := cx a
    have := a.cv
    simp only [density_one]
    fun_prop
  cX := by have := cx a; fun_prop
  cP := by fun_prop
  diff := by
    intro t y w h r e
    simp only [density_one]
    have hy := ((hasDerivAt_id' e).mul_const h).const_add y
    have hw := ((hasDerivAt_id' e).mul_const r).const_add w
    have hm := ((hw.pow 2).div_const 2).sub (((hy.pow 2).const_mul (k^2)).div_const 2)
    have hc := ((hy.mul_const (j t)).const_add (u t)).const_mul (a.x t)
    convert (((hm.sub hc).add_const (z t)).const_mul κ).const_add
      (-3 * (a.v t)^2 - Λ * (a.x t)^4) using 1
    norm_num
    ring

/-- Both one-coordinate restrictions have exactly the same unperturbed density. -/
theorem same_density (t : ℝ) :
    (scale Λ κ k A u j z cu cj cz).L t (a.x t) (a.v t) =
    (potential Λ κ k a u j z cu cj cz).L t (A.x t) (A.v t) := rfl

theorem scale_iff (acc : ℝ → ℝ) (cacc : Continuous acc)
    (hacc : ∀ t, HasDerivAt a.v (acc t) t) :
    Stationary (path (scale Λ κ k A u j z cu cj cz) a) ↔
      ∀ t, 6 * acc t = 4 * Λ * (a.x t)^3 + κ * (u t + A.x t * j t) := by
  rw [euler_lagrange (scale Λ κ k A u j z cu cj cz) a (fun t => -6 * acc t)
    (continuous_const.mul cacc) (fun t => (hacc t).const_mul (-6))]
  simp only [force, scale]
  exact forall_congr' fun t => by constructor <;> intro h <;> linarith only [h]

theorem potential_iff (acc : ℝ → ℝ) (cacc : Continuous acc)
    (hacc : ∀ t, HasDerivAt A.v (acc t) t) (hκ : κ ≠ 0) :
    Stationary (path (potential Λ κ k a u j z cu cj cz) A) ↔
      ∀ t, acc t + k^2 * A.x t = -(a.x t) * j t := by
  rw [euler_lagrange (potential Λ κ k a u j z cu cj cz) A (fun t => κ * acc t)
    (continuous_const.mul cacc) (fun t => (hacc t).const_mul κ)]
  simp only [force, potential, mul_right_inj' hκ]
  exact forall_congr' fun t => by constructor <;> intro h <;> linarith only [h]

end Conformal
