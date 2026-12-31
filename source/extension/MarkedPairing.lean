import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Simultaneous changes of marking for lattice coordinates and angle coordinates.
The integral bilinear ansatz and the orientation of the cycles are assumptions. -/
namespace MarkedPairing
abbrev Z2 := ℤ × ℤ
def bil (a b c d : ℤ) (x y : Z2) :=
  a*x.1*y.1 + b*x.1*y.2 + c*x.2*y.1 + d*x.2*y.2
def shearX (x : Z2) : Z2 := (x.1+x.2,x.2)
def shearY (x : Z2) : Z2 := (x.1,x.1+x.2)
def wedge (x y : Z2) := x.1*y.2-x.2*y.1
def act (a b c d : ℤ) (x : Z2) : Z2 := (a*x.1+b*x.2,c*x.1+d*x.2)
def natural (B : Z2 → Z2 → ℤ) : Prop :=
  (∀ x y, B (shearX x) (shearX y) = B x y) ∧
  (∀ x y, B (shearY x) (shearY y) = B x y)

theorem determinant (a b c d : ℤ) (x y : Z2) :
    wedge (act a b c d x) (act a b c d y) = (a*d-b*c)*wedge x y := by
  simp only [wedge,act]
  ring

theorem coefficients {a b c d : ℤ} (h : natural (bil a b c d)) :
    a = 0 ∧ c = -b ∧ d = 0 := by
  have ha := h.1 (1,0) (0,1)
  have hd := h.2 (0,1) (1,0)
  have hm := h.1 (0,1) (0,1)
  simp [shearX,shearY,bil] at ha hd hm
  exact ⟨by linarith, by linarith, by linarith⟩

theorem classification (a b c d : ℤ) :
    natural (bil a b c d) ↔ (∀ x y, bil a b c d x y = b * wedge x y) := by
  constructor
  · intro h
    obtain ⟨rfl,rfl,rfl⟩ := coefficients h
    intro x y
    simp only [bil,wedge]
    ring
  · intro h
    constructor <;> intro x y <;> rw [h,h] <;> simp only [wedge,shearX,shearY] <;> ring

theorem oriented {a b c d : ℤ} (h : natural (bil a b c d))
    (hunit : bil a b c d (1,0) (0,1) = 1) (x y : Z2) :
    bil a b c d x y = wedge x y := by
  simp [bil] at hunit
  rw [(classification a b c d).mp h, hunit, one_mul]

theorem dot_fails : ¬natural (bil 1 0 0 1) := by
  intro h
  have eq := (coefficients h).1
  norm_num at eq

theorem rotate (x y : Z2) : wedge x y = bil 1 0 0 1 x (y.2,-y.1) := by
  simp only [bil,wedge]
  ring

-- The two additive identities tried in OKHAM for transporting cycles.
theorem shearX_add (x y : Z2) : shearX (x+y) = shearX x + shearX y := by
  apply Prod.ext <;> simp [shearX]; ring

theorem shearY_add (x y : Z2) : shearY (x+y) = shearY x + shearY y := by
  apply Prod.ext <;> simp [shearY]; ring
end MarkedPairing
