import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Ring.Basic

/- Algebra of the order test. The differential equation, the small-time
   input limits and the geometric Langlands theorems are separate inputs. -/
namespace OrderTest

theorem twoLevels {K : Type*} [Field K] [CharZero K] (a b c d : K) :
    ((a*c+b*d)/2 - (a+b)/2*((c+d)/2))^2 =
    ((a^2+b^2)/2 - ((a+b)/2)^2) * ((c^2+d^2)/2 - ((c+d)/2)^2) := by
  ring

theorem coherentRepeat {K : Type*} [Field K] [CharZero K] (a b : K) :
    (a^2+b^2)/2 = 2*((a+b)/2)^2 - a*b := by ring

theorem genusTwo {G : Type*} [Group G] (a b : G) :
    (a*b*a⁻¹*b⁻¹) * (b*a*b⁻¹*a⁻¹) = 1 := by
  simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left, mul_inv_cancel]

-- X(A)=a, X(B)=b, X(AB)=a*b-x*u-y*v-z*w in SU(2) coordinates.
theorem threeTraces (a b x y z u v w : ℝ)
    (ha : 1-a^2 = x^2+y^2+z^2) (hb : 1-b^2 = u^2+v^2+w^2) :
    (1-a^2)*(1-b^2) - (a*b-x*u-y*v-z*w-a*b)^2 =
    (y*w-z*v)^2+(z*u-x*w)^2+(x*v-y*u)^2 := by
  rw [ha, hb]
  ring

-- Quaternion components of (AB-BA)/2. Scalar component vanishes.
theorem darkPort (a b x y z u v w : ℝ) :
    ((a*u+b*x+y*w-z*v-(b*x+a*u+v*z-w*y))/2)^2 +
    ((a*v+b*y+z*u-x*w-(b*y+a*v+w*x-u*z))/2)^2 +
    ((a*w+b*z+x*v-y*u-(b*z+a*w+u*y-v*x))/2)^2 =
    (y*w-z*v)^2+(z*u-x*w)^2+(x*v-y*u)^2 := by ring

theorem vanishing (x y z u v w : ℝ) :
    (y*w-z*v)^2+(z*u-x*w)^2+(x*v-y*u)^2 = 0 ↔
    y*w=z*v ∧ z*u=x*w ∧ x*v=y*u := by
  constructor
  · intro h
    have a := sq_nonneg (y*w-z*v)
    have b := sq_nonneg (z*u-x*w)
    have c := sq_nonneg (x*v-y*u)
    have d : (y*w-z*v)^2=0 := by linarith
    have e : (z*u-x*w)^2=0 := by linarith
    have f : (x*v-y*u)^2=0 := by linarith
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp d),
      sub_eq_zero.mp (sq_eq_zero_iff.mp e), sub_eq_zero.mp (sq_eq_zero_iff.mp f)⟩
  · rintro ⟨h1,h2,h3⟩
    rw [h1,h2,h3]
    ring
theorem halfTurns :
    (1-(0:ℝ)^2)*(1-0^2)-(0-0*0)^2 = 1 := by ring

-- Write vec(A) = t*(x,y,z), vec(B)-vec(A) = t^2*(u,v,w).
theorem scaled (t x y z u v w : ℝ) (ht : t ≠ 0) :
    ((t*y*(t*z+t^2*w)-t*z*(t*y+t^2*v))^2 +
     (t*z*(t*x+t^2*u)-t*x*(t*z+t^2*w))^2 +
     (t*x*(t*y+t^2*v)-t*y*(t*x+t^2*u))^2) / t^6 =
    (y*w-z*v)^2+(z*u-x*w)^2+(x*v-y*u)^2 := by
  apply (div_eq_iff (pow_ne_zero 6 ht)).2
  ring

open Filter Topology
-- c allows the parallel correction introduced by a change of clock.
theorem orderLimit {I : Type*} {l : Filter I} {x y z u v w : I → ℝ}
    (m g d c : ℝ) (hx : Tendsto x l (𝓝 g)) (hy : Tendsto y l (𝓝 0))
    (hz : Tendsto z l (𝓝 m)) (hu : Tendsto u l (𝓝 (c*g)))
    (hv : Tendsto v l (𝓝 g)) (hw : Tendsto w l (𝓝 (m*d+c*m))) :
    Tendsto (fun i => (y i*w i-z i*v i)^2 + (z i*u i-x i*w i)^2 +
      (x i*v i-y i*u i)^2) l (𝓝 (g^4 + m^2*g^2*(1+d^2))) := by
  have h := ((((hy.mul hw).sub (hz.mul hv)).pow 2).add
    (((hz.mul hu).sub (hx.mul hw)).pow 2)).add (((hx.mul hv).sub (hy.mul hu)).pow 2)
  have he : (0*(m*d+c*m)-m*g)^2+(m*(c*g)-g*(m*d+c*m))^2+(g*g-0*(c*g))^2 =
      g^4 + m^2*g^2*(1+d^2) := by ring
  rw [← he]
  exact h

theorem positive (m g d : ℝ) (hg : g ≠ 0) :
    0 < g^4 + m^2*g^2*(1+d^2) := by positivity

theorem measured (m g d c : ℝ) :
    16*(g^4 + m^2*g^2*(1+d^2)) =
     (2*g)^2*((-2*m)^2+(2*g)^2) +
     ((-2*m)*(2*g*c)-(2*g)*(-2*m*d-2*m*c))^2 := by ring

theorem gravTerm (m g d κ : ℝ) (h : d^2 = 20*κ) :
    (g^4 + m^2*g^2*(1+d^2)) - g^2*(g^2+m^2) = 20*κ*m^2*g^2 := by
  rw [h]
  ring

theorem ricciPrediction (m g d κ : ℝ) (h : d^2 = 20*κ) (hm : m ≠ 0) (hg : g ≠ 0) :
    6*((g^4 + m^2*g^2*(1+d^2)) - g^2*(g^2+m^2))/(5*m*g) = 24*κ*m*g := by
  rw [gravTerm m g d κ h]
  field_simp
  ring

-- In ψ=|+Y⟩ the projection onto the same state sees only the Y component.
-- This is the joint probability, not a probability conditional on the dark port.
theorem projectedLimit {I : Type*} {l : Filter I} {x z u w : I → ℝ}
    (m g d c κ : ℝ) (hd : d^2 = 20*κ)
    (hx : Tendsto x l (𝓝 g)) (hz : Tendsto z l (𝓝 m))
    (hu : Tendsto u l (𝓝 (c*g))) (hw : Tendsto w l (𝓝 (m*d+c*m))) :
    Tendsto (fun i => (z i*u i-x i*w i)^2) l (𝓝 (20*κ*m^2*g^2)) := by
  have he : (m*(c*g)-g*(m*d+c*m))^2 = 20*κ*m^2*g^2 := by rw [← hd]; ring
  rw [← he]
  exact ((hz.mul hu).sub (hx.mul hw)).pow 2

theorem projectedScaled (t x z u w : ℝ) (ht : t ≠ 0) :
    (t*z*(t*x+t^2*u)-t*x*(t*z+t^2*w))^2/t^6 = (z*u-x*w)^2 := by
  apply (div_eq_iff (pow_ne_zero 6 ht)).2
  ring

theorem projectionTomography (m g d c : ℝ) :
    ((-2*m)*(2*g*c)-(2*g)*(-2*m*d-2*m*c))^2 =
    16*(m*(c*g)-g*(m*d+c*m))^2 := by ring

theorem projectionCalibration (m g κ : ℝ) (hm : m ≠ 0) (hg : g ≠ 0) :
    4*(20*κ*m^2*g^2)/(5*(-2*m)^2*(2*g)^2) = κ := by
  field_simp
  ring

theorem sameAxis (m g d : ℝ) :
    (m*(g*d)-g*(m*d))^2=0 := by ring
-- Relax x'(0)=0. Here p=x'(0), d=r'(0), y'(0)=1 and c accounts for clock change.
theorem velocityControl (m g d c p : ℝ) :
    (m*(g*p+c*g)-g*(m*d+c*m))^2 = m^2*g^2*(p-d)^2 ∧
    (-2*m)*(2*g*(p+c))-(2*g)*(-2*m*(d+c)) = 4*m*g*(d-p) := by
  constructor <;> ring

theorem signedReadout (m g d p κ : ℝ)
    (hm : m ≠ 0) (hg : g ≠ 0) (hd : d^2 = 2*κ*(10+p^2)) :
    (p-(4*m*g*(d-p))/((-2*m)*(2*g)))^2 / (2*(10+p^2)) = κ := by
  have he : p-(4*m*g*(d-p))/((-2*m)*(2*g)) = d := by
    field_simp
    ring
  rw [he, hd]
  apply (div_eq_iff (by positivity : (2:ℝ)*(10+p^2) ≠ 0)).2
  ring

theorem matchedControl :
    (0:ℝ)^2=2*0*(10+2^2) ∧ (2:ℝ)^2=2*(1/5)*(10+0^2) ∧
    (2:ℝ)^2*7^2*(2-0)^2=784 ∧ (2:ℝ)^2*7^2*(0-2)^2=784 ∧
    (2:ℝ)^2=2*(1/7)*(10+2^2) ∧ (2:ℝ)^2*7^2*(2-2)^2=0 := by
  norm_num
-- Both examples use a nonzero coupling and the very same electric reading.
theorem positivePair :
    (-1:ℝ)^2=2*(1/22)*(10+1^2) ∧ (3:ℝ)^2=2*(9/22)*(10+1^2) ∧
    (2:ℝ)^2*7^2*(1-(-1))^2=784 ∧ (2:ℝ)^2*7^2*(1-3)^2=784 ∧
    (4:ℝ)*2*7*(-1-1) = -112 ∧ (4:ℝ)*2*7*(3-1) = 112 := by
  norm_num

end OrderTest
#print axioms OrderTest.twoLevels
#print axioms OrderTest.coherentRepeat
#print axioms OrderTest.genusTwo
#print axioms OrderTest.threeTraces
#print axioms OrderTest.halfTurns
#print axioms OrderTest.scaled
#print axioms OrderTest.orderLimit
#print axioms OrderTest.positive
#print axioms OrderTest.measured
#print axioms OrderTest.gravTerm
#print axioms OrderTest.ricciPrediction

#print axioms OrderTest.darkPort
#print axioms OrderTest.vanishing
#print axioms OrderTest.projectedLimit
#print axioms OrderTest.projectedScaled
#print axioms OrderTest.projectionTomography
#print axioms OrderTest.projectionCalibration
#print axioms OrderTest.sameAxis
#print axioms OrderTest.velocityControl
#print axioms OrderTest.signedReadout
#print axioms OrderTest.matchedControl
#print axioms OrderTest.positivePair
