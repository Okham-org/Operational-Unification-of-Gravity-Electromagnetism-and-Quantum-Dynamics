import Mathlib

/- Instantaneous Newtonian model in a nonrotating frame. The tidal tensor of
   one exterior source is supplied as a linear action on a displacement.
   g is the magnitude of the downward acceleration. The source pair sums
   below model four identical spheres exterior to the test region. -/
noncomputable section
namespace Compensation

structure V where
  x : ℝ
  y : ℝ
  z : ℝ

def add (a b : V) : V := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def dot (u v : V) := u.x*v.x+u.y*v.y+u.z*v.z
def tidal (s : ℝ) (u v : V) : V :=
  ⟨s*(3*dot u v*u.x-v.x),s*(3*dot u v*u.y-v.y),s*(3*dot u v*u.z-v.z)⟩
def sources (b : ℝ) (v : V) : V :=
  add (add (tidal (b/4) ⟨1,0,0⟩ v) (tidal (b/4) ⟨-1,0,0⟩ v))
      (add (tidal (b/4) ⟨0,1,0⟩ v) (tidal (b/4) ⟨0,-1,0⟩ v))
def total (γ b : ℝ) (v : V) : V := add (tidal γ ⟨0,0,-1⟩ v) (sources b v)
def center (g a : ℝ) : V :=
  add ⟨0,0,-g⟩ (add (add ⟨a,0,0⟩ ⟨-a,0,0⟩) (add ⟨0,a,0⟩ ⟨0,-a,0⟩))

theorem unchanged (g a : ℝ) : center g a = ⟨0,0,-g⟩ := by
  simp [center,add]

theorem residual (γ b : ℝ) (v : V) : total γ b v =
    ⟨(b/2-γ)*v.x, (b/2-γ)*v.y, (2*γ-b)*v.z⟩ := by
  simp only [total, sources, tidal, dot, add, V.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem cancelled (γ b : ℝ) :
    (∀ v, total γ b v = ⟨0,0,0⟩) ↔ b = 2*γ := by
  constructor
  · intro h
    have e := congrArg V.z (h ⟨0,0,1⟩)
    rw [residual] at e
    simp only [mul_one] at e
    linarith
  · rintro rfl v
    rw [residual]
    simp

theorem mass (G M r γ : ℝ) (hg : 0 < G) (hr : 0 < r) :
    (∀ v, total γ (G*M/r^3) v = ⟨0,0,0⟩) ↔ M = 2*γ*r^3/G := by
  rw [cancelled]
  field_simp

/-- At height z off the plane, the source acceleration per unit z is
   weaker than the linear extrapolation. q denotes distance to a source. -/
theorem finite (γ r q z : ℝ) (hg : 0 < γ) (hr : 0 < r) (hq : r < q) (hz : 0 < z) :
    0 < 2*γ*z - 2*γ*r^3*z/q^3 := by
  have pq : 0 < q := lt_trans hr hq
  have h : r^3 < q^3 := by gcongr
  rw [sub_pos, div_lt_iff₀ (by positivity)]
  nlinarith only [mul_lt_mul_of_pos_left h (show 0 < 2*γ*z by positivity)]

end Compensation
#print axioms Compensation.unchanged
#print axioms Compensation.residual
#print axioms Compensation.cancelled
#print axioms Compensation.mass
#print axioms Compensation.finite
