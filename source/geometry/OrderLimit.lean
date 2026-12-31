import OrderTest
import Mathlib.Topology.Algebra.Order.Field

/-!
# Consecutive propagators and a signed three-sample test

Inputs: real coordinate jets for the vector parts of the two propagators,
second-order jets for the two state readings, and (where stated) the initial
Einstein constraint. The ODE, the derivation of the jets, the physical meaning
of the coordinate probabilities and the constraint itself are not proved here.
All limits are right limits in the chosen clock.
-/
namespace OrderLimit
open Filter Topology
noncomputable section

abbrev R := 𝓝[>] (0 : ℝ)
private theorem positiveTime : ∀ᶠ t in R, 0 < t := eventually_mem_nhdsWithin

structure Vec where
  x : ℝ
  y : ℝ
  z : ℝ

def cross (A B : Vec) : Vec :=
  ⟨A.y*B.z - A.z*B.y, A.z*B.x - A.x*B.z, A.x*B.y - A.y*B.x⟩

def P_Y (A B : ℝ → Vec) (t : ℝ) : ℝ := (cross (A t) (B t)).y ^ 2

def Δ (A B : ℝ → Vec) (t : ℝ) : ℝ :=
  (cross (A t) (B t)).x ^ 2 + P_Y A B t + (cross (A t) (B t)).z ^ 2

structure Jets (A B : ℝ → Vec) (m g d c p : ℝ) : Prop where
  ax : Tendsto (fun t => (A t).x / t) R (𝓝 g)
  ay : Tendsto (fun t => (A t).y / t) R (𝓝 0)
  az : Tendsto (fun t => (A t).z / t) R (𝓝 m)
  dx : Tendsto (fun t => ((B t).x - (A t).x) / t^2) R (𝓝 (g*p+c*g))
  dy : Tendsto (fun t => ((B t).y - (A t).y) / t^2) R (𝓝 g)
  dz : Tendsto (fun t => ((B t).z - (A t).z) / t^2) R (𝓝 (m*d+c*m))

theorem component {x y u v : ℝ → ℝ} {a b e f : ℝ}
    (hx : Tendsto (fun t => x t / t) R (𝓝 a))
    (hy : Tendsto (fun t => y t / t) R (𝓝 b))
    (hu : Tendsto (fun t => (u t - x t) / t^2) R (𝓝 e))
    (hv : Tendsto (fun t => (v t - y t) / t^2) R (𝓝 f)) :
    Tendsto (fun t => (x t*v t-y t*u t)/t^3) R (𝓝 (a*f-b*e)) := by
  apply ((hx.mul hv).sub (hy.mul hu)).congr'
  filter_upwards [positiveTime] with t ht
  field_simp
  ring

variable {A B : ℝ → Vec} {m g d c p κ : ℝ}

/-- The signed Y amplitude precedes squaring and loses the clock term c. -/
theorem signedY (h : Jets A B m g d c p) :
    Tendsto (fun t => (cross (A t) (B t)).y / t^3) R (𝓝 (m*g*(p-d))) := by
  have he : m*g*(p-d) = m*(g*p+c*g) - g*(m*d+c*m) := by ring
  rw [he]
  exact component h.az h.ax h.dz h.dx

theorem projected (h : Jets A B m g d c p) :
    Tendsto (fun t => P_Y A B t / t^6) R (𝓝 (m^2*g^2*(p-d)^2)) := by
  have he : m^2*g^2*(p-d)^2 = (m*g*(p-d))^2 := by ring
  rw [he]
  apply ((signedY h).pow 2).congr'
  exact Eventually.of_forall (fun t => by simp only [P_Y, div_pow, ← pow_mul])

theorem total (h : Jets A B m g d c p) :
    Tendsto (fun t => Δ A B t / t^6) R (𝓝 (g^4 + m^2*g^2 + m^2*g^2*(p-d)^2)) := by
  have hx := (component h.ay h.az h.dy h.dz).pow 2
  have hz := (component h.ax h.ay h.dx h.dy).pow 2
  have he : g^4 + m^2*g^2 + m^2*g^2*(p-d)^2 =
      (0*(m*d+c*m)-m*g)^2 + m^2*g^2*(p-d)^2 + (g*g-0*(g*p+c*g))^2 := by ring
  rw [he]
  apply ((hx.add (projected h)).add hz).congr'
  exact Eventually.of_forall (fun t => by
    simp only [Δ, cross, add_div, div_pow, ← pow_mul])

theorem einstein (h : Jets A B m g d c 0) (constraint : d^2 = 2*κ*(10+(0:ℝ)^2)) :
    Tendsto (fun t => P_Y A B t / t^6) R (𝓝 (20*κ*m^2*g^2)) := by
  have he : 20*κ*m^2*g^2 = m^2*g^2*(0-d)^2 := by
    rw [zero_sub, neg_sq, constraint]
    ring
  rw [he]
  exact projected h

/-- A reading centered at its value at zero and the two Taylor coefficients.
Only the quadratic remainder limit is assumed. -/
structure Jet₂ (f : ℝ → ℝ) (a b : ℝ) : Prop where
  zero : f 0 = 0
  expansion : Tendsto (fun t => (f t-a*t)/t^2) R (𝓝 (b/2))

private theorem doubleTime : Tendsto (fun t => 2*t) R R := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Tendsto (fun t : ℝ => t) R (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using h.const_mul 2
  · filter_upwards [positiveTime] with t ht
    exact mul_pos (by norm_num : (0 : ℝ) < 2) ht

theorem Jet₂.first {f : ℝ → ℝ} {a b : ℝ} (h : Jet₂ f a b) :
    Tendsto (fun t => f t / t) R (𝓝 a) := by
  have ht : Tendsto (fun t : ℝ => t) R (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have he : a + 0*(b/2) = a := by ring
  have hl := (ht.mul h.expansion).const_add a
  rw [he] at hl
  apply hl.congr'
  filter_upwards [positiveTime] with t hp
  field_simp
  ring

theorem Jet₂.second {f : ℝ → ℝ} {a b : ℝ} (h : Jet₂ f a b) :
    Tendsto (fun t => (f (2*t)-2*f t)/t^2) R (𝓝 b) := by
  have hl := ((h.expansion.comp doubleTime).const_mul 4).sub (h.expansion.const_mul 2)
  have he : 4*(b/2) - 2*(b/2) = b := by ring
  rw [he] at hl
  apply hl.congr'
  filter_upwards [positiveTime] with t ht
  simp only [Function.comp_apply]
  field_simp
  ring

/-- Centering makes the three sampling times 0, t and 2t explicit. -/
def area (u z : ℝ → ℝ) (t : ℝ) : ℝ :=
  (u t - u 0)*(z (2*t) - z 0) - (z t - z 0)*(u (2*t) - u 0)

variable {u z : ℝ → ℝ}

theorem determinant {a b e f : ℝ} (hu : Jet₂ u a e) (hz : Jet₂ z b f) :
    Tendsto (fun t => area u z t / t^3) R (𝓝 (a*f-b*e)) := by
  apply ((hu.first.mul hz.second).sub (hz.first.mul hu.second)).congr'
  filter_upwards [positiveTime] with t ht
  simp only [area, hu.zero, hz.zero, sub_zero]
  field_simp
  ring

theorem signedReadout (hu : Jet₂ u (-2*m) (-2*m*(d+c))) (hz : Jet₂ z (2*g) (2*g*(p+c))) :
    Tendsto (fun t => area u z t / t^3) R (𝓝 (4*m*g*(d-p))) := by
  rw [← (OrderTest.velocityControl m g d c p).2]
  exact determinant hu hz

/-- The measured signals need not agree at finite times. Their normalized
difference tends to zero, with the same coefficient M²/16 in both channels. -/
theorem agreement (h : Jets A B m g d c p)
    (hu : Jet₂ u (-2*m) (-2*m*(d+c))) (hz : Jet₂ z (2*g) (2*g*(p+c))) :
    Tendsto (fun t => P_Y A B t / t^6 - (area u z t / t^3)^2 / 16) R (𝓝 0) := by
  have hl := (projected h).sub (((signedReadout hu hz).pow 2).div_const 16)
  have he : m^2*g^2*(p-d)^2 - (4*m*g*(d-p))^2/16 = 0 := by ring
  rw [he] at hl
  exact hl

#print axioms signedY
#print axioms projected
#print axioms total
#print axioms einstein
#print axioms determinant
#print axioms signedReadout
#print axioms agreement
end
end OrderLimit
