import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Electroweak tree-level consistency check. The neutral mass-squared
matrix in the (W³, B) basis and the charged mass are inputs from the
one-doublet Standard Model. This is algebra, not a derivation of the action. -/
namespace Mezcla
noncomputable section

def masaW2 (g v : ℝ) := v^2 * g^2 / 4
def masaZ2 (g b v : ℝ) := v^2 * (g^2 + b^2) / 4

def neutra (g b v x y : ℝ) : ℝ × ℝ :=
  (v^2/4 * g * (g*x-b*y), -(v^2/4) * b * (g*x-b*y))

def N (r x y : ℝ) : ℝ × ℝ := (x-r*y, -r*(x-r*y))

theorem dividir {g v : ℝ} (hg : g ≠ 0) (hv : v ≠ 0) (b x y : ℝ) :
    ((neutra g b v x y).1 / masaW2 g v, (neutra g b v x y).2 / masaW2 g v) =
    N (b/g) x y := by
  apply Prod.ext <;> simp only [neutra, masaW2, N] <;> field_simp

theorem foton (r : ℝ) : N r r 1 = (0,0) := by simp [N]

theorem nucleo (r x y : ℝ) : N r x y = (0,0) ↔ x = r*y := by
  simp [N, sub_eq_zero]; tauto

theorem masivo (r : ℝ) : N r 1 (-r) = (1+r^2, (1+r^2)*(-r)) := by
  unfold N
  congr 1 <;> ring

theorem ortogonales (r : ℝ) : r * 1 + 1 * (-r) = 0 := by ring

/-- Decomposition in the two orthogonal directions. -/
theorem descomponer (r x y : ℝ) :
    let a := (r*x+y) / (1+r^2)
    let z := (x-r*y) / (1+r^2)
    (x,y) = (a*r+z, a-z*r) := by
  have pos : 0 < 1+r^2 := by nlinarith [sq_nonneg r]
  dsimp only
  apply Prod.ext <;> simp only <;> field_simp <;> ring

theorem razon {g v : ℝ} (hg : g ≠ 0) (hv : v ≠ 0) (b : ℝ) :
    masaZ2 g b v / masaW2 g v = 1 + (b/g)^2 := by
  unfold masaZ2 masaW2
  field_simp

theorem recuperable {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    1+r^2 = 1+s^2 ↔ r=s := by
  constructor
  · intro h
    nlinarith [sq_nonneg (r-s)]
  · rintro rfl
    rfl

theorem dos_razones (r s : ℝ) (hne : r ≠ s) :
    N r r 1 = (0,0) ∧ N s s 1 = (0,0) ∧ N r s 1 ≠ (0,0) := by
  exact ⟨foton _,foton _,by simpa [nucleo] using Ne.symm hne⟩

end
end Mezcla
