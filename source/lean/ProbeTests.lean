import Lazos
import Mathlib.Tactic.LinearCombination

/-! Discriminating probes. No field equation or microscopic dynamics is inferred. -/
namespace ProbeTests
open Ejemplos Lazos Matrix

/-- Calibration by reciprocal linear response, with independent column gains. -/
theorem one_gain {I : Type*} (root : I) (K G : I → I → ℝ) (c : I → ℝ)
    (symK : ∀ i j, K i j = K j i) (symG : ∀ i j, G i j = G j i)
    (cols : ∀ i j, G i j = c j * K i j)
    (path : ∀ i, Relation.ReflTransGen (fun u v => K u v ≠ 0) root i) :
    ∀ i j, G i j = c root * K i j := by
  have linked (u v : I) (edge : K u v ≠ 0) : c v = c u := by
    apply mul_right_cancel₀ edge
    rw [← cols, symG u v, cols v u, symK v u]
  have constant (j : I) : c j = c root := by
    induction path j with
    | refl => rfl
    | tail _ edge ih => exact (linked _ _ edge).trans ih
  intro i j
  rw [cols, constant j]

/-- At fixed speed and absolute charge-to-mass ratio let the readings
be ordered ++,+-,-+,--. The odd-in-speed, even-in-charge component
is the one independent obstruction. -/
theorem reversal_iff (a b c d : ℝ) :
    (∃ g e m : ℝ, a = g+e+m ∧ b = g+e-m ∧ c = g-e-m ∧ d = g-e+m) ↔
      a-b+c-d = 0 := by
  constructor
  · rintro ⟨g,e,m,rfl,rfl,rfl,rfl⟩
    ring
  · intro h
    refine ⟨(a+b+c+d)/4,(a+b-c-d)/4,(a-b-c+d)/4,?_⟩
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith

theorem drag_residual (g e m z : ℝ) :
    (g+e+m-z) - (g+e-m+z) + (g-e-m-z) - (g-e+m+z) = -4*z := by ring

/-- A boost on the (E, c p_z) plane, with the transverse components fixed. -/
theorem boost (E P : ℝ) :
    ((5*E+3*P)/4)^2 - ((3*E+5*P)/4)^2 = E^2-P^2 ∧
    (5*E+3*E)/4 = 2*E ∧ (5*E+3*(-E))/4 = E/2 := by
  constructor
  · ring
  constructor <;> ring

theorem boost_needs_momentum :
    ¬ ∃ read : ℝ → ℝ, ∀ E P : ℝ, 0 < E → P^2 = E^2 → read E = (5*E+3*P)/4 := by
  rintro ⟨read,h⟩
  have e := (h 1 1 one_pos rfl).symm.trans (h 1 (-1) one_pos (by norm_num))
  norm_num at e

/-- Midpoint position update. Components of q and v before the step are
x,y and p,q. After the step the impulse is (a,b), for a unit mass. -/
theorem angular_step (x y p q a b h : ℝ) :
    (x+h*(p+a/2))*(q+b) - (y+h*(q+b/2))*(p+a) - (x*q-y*p) =
      (x+h*(p+a/2)/2)*b - (y+h*(q+b/2)/2)*a := by ring

theorem pair_torque (x y u v a b : ℝ) :
    (x*b-y*a)+(u*(-b)-v*(-a)) = (x-u)*b-(y-v)*a := by ring

theorem central (x y u v k : ℝ) :
    (x-u)*(k*(y-v))-(y-v)*(k*(x-u)) = 0 := by ring

/-- Ordered traces of all words of lengths one and two on the three
positive generators coincide. The length-three word distinguishes them. -/
theorem short_traces :
    let U : Fin 3 → SU2 := ![A₂, B₂, A₂*B₂]
    let V : Fin 3 → SU2 := ![A₂, B₂, B₂*A₂]
    (∀ i, traza (U i) = traza (V i)) ∧
    (∀ i j, traza (U i * U j) = traza (V i * V j)) ∧
    traza (U 0 * U 1 * U 2) = -2 ∧ traza (V 0 * V 1 * V 2) = 2 := by
  dsimp only
  constructor
  · intro i
    fin_cases i <;> norm_num [traza, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, A₂, B₂]
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [traza, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, A₂, B₂]
  norm_num [traza, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, A₂, B₂]

theorem common_frame (g a b c : SU2) :
    traza ((g*a*g⁻¹)*(g*b*g⁻¹)*(g*c*g⁻¹)) = traza (a*b*c) := by
  have cyc (x y : SU2) : traza (x*y) = traza (y*x) := by
    simp only [traza, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [show (g*a*g⁻¹)*(g*b*g⁻¹)*(g*c*g⁻¹) = g*(a*b*c*g⁻¹) by group, cyc]
  congr 1
  group

/-- A three-dimensional diagonal test of volume preservation for
the midpoint method. The entries are the multipliers of the generator. -/
theorem volume_iff (a b c t : ℝ) (ht : 0 < t)
    (ok : (1-t*a)*(1-t*b)*(1-t*c) ≠ 0) :
    (1+t*a)*(1+t*b)*(1+t*c)/((1-t*a)*(1-t*b)*(1-t*c)) = 1 ↔
    a+b+c+t^2*a*b*c = 0 := by
  rw [div_eq_one_iff_eq ok, ← sub_eq_zero,
    show (1+t*a)*(1+t*b)*(1+t*c) - (1-t*a)*(1-t*b)*(1-t*c) =
      2*t*(a+b+c+t^2*a*b*c) by ring, mul_eq_zero]
  simp [(show 2*t ≠ 0 by positivity)]

theorem volume_example :
    (1:ℝ)+1+(-2) = 0 ∧
    ((1:ℝ)+1/4)^2 * (1-2/4) / ((1-1/4)^2 * (1+2/4)) = 25/27 := by norm_num

end ProbeTests
