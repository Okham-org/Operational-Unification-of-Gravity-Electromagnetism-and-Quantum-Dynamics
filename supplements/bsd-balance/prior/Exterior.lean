import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Schwarzschild exterior as a supplied metric family. m is a length,
r is areal radius, z is outward proper distance. Interpreting m as
G M / c² would require that physical convention separately. The
calculation makes no weak-field expansion and proves no field equation.
-/

noncomputable section
namespace Exterior
open Filter
open scoped Topology

def N (m r : ℝ) := Real.sqrt (1 - 2*m/r)
def slope (m r : ℝ) := m / (r^2 * N m r)
def tide (m r : ℝ) := -2*m/r^3
def lapse (m : ℝ) (R : ℝ → ℝ) (z : ℝ) := N m (R z)
def velocity (m : ℝ) (R : ℝ → ℝ) (z : ℝ) := m / (R z)^2

variable {m r z : ℝ} {R : ℝ → ℝ}

theorem domain (hm : 0 < m) (hr : 2*m < r) :
    0 < r ∧ 0 < 1 - 2*m/r ∧ 0 < N m r := by
  have p : 0 < r := by linarith
  have q : 0 < 1 - 2*m/r := sub_pos.mpr ((div_lt_one p).mpr hr)
  exact ⟨p,q,Real.sqrt_pos.mpr q⟩

theorem first (hm : 0 < m) (hr : 2*m < R z)
    (d : HasDerivAt R (N m (R z)) z) :
    HasDerivAt (lapse m R) (velocity m R z) z := by
  obtain ⟨p,q,s⟩ := domain hm hr
  have a := (((hasDerivAt_const z (2*m)).fun_div d p.ne').const_sub 1).sqrt q.ne'
  unfold velocity
  change HasDerivAt (lapse m R) (_ / (2 * N m (R z))) z at a
  convert a using 1
  field_simp
  ring

theorem second (hm : 0 < m) (hr : 2*m < R z)
    (d : HasDerivAt R (N m (R z)) z) :
    HasDerivAt (velocity m R) (tide m (R z) * lapse m R z) z := by
  have p := (domain hm hr).1
  have a := (hasDerivAt_const z m).fun_div (d.fun_pow 2) (pow_ne_zero _ p.ne')
  unfold velocity tide lapse
  convert a using 1
  norm_num
  field_simp

theorem readings (hm : 0 < m) (hr : 2*m < R z)
    (d : ∀ᶠ t in 𝓝 z, HasDerivAt R (N m (R t)) t) :
    deriv (lapse m R) z / lapse m R z = slope m (R z) ∧
    deriv (deriv (lapse m R)) z / lapse m R z = tide m (R z) := by
  have p : 0 < lapse m R z := (domain hm hr).2.2
  have near : deriv (lapse m R) =ᶠ[𝓝 z] velocity m R := by
    filter_upwards [d,d.self_of_nhds.continuousAt.eventually (lt_mem_nhds hr)] with t dt ht
    exact (first hm ht dt).deriv
  constructor
  · rw [near.self_of_nhds]
    rw [velocity,lapse,slope,div_div]
  · rw [near.deriv_eq,(second hm hr d.self_of_nhds).deriv,mul_div_cancel_right₀ _ p.ne']

def compactness (H T : ℝ) := 2*H^2 / (4*H^2 - T)
def radius (H T : ℝ) := Real.sqrt (-2 * compactness H T / T)
def length (H T : ℝ) := radius H T * compactness H T

theorem signs (hm : 0 < m) (hr : 2*m < r) :
    0 < slope m r ∧ tide m r < 0 := by
  obtain ⟨p,_,n⟩ := domain hm hr
  unfold slope tide
  constructor
  · positivity
  · exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hm) (by positivity)

/-- The compactness convention here is m/r, not the doubled ratio. -/
theorem inverse (hm : 0 < m) (hr : 2*m < r) :
    compactness (slope m r) (tide m r) = m/r ∧
    radius (slope m r) (tide m r) = r ∧
    length (slope m r) (tide m r) = m := by
  obtain ⟨p,q,n⟩ := domain hm hr
  obtain ⟨_,neg⟩ := signs hm hr
  have rad : N m r ^ 2 = 1 - 2*m/r := Real.sq_sqrt q.le
  have den : 0 < 4 * (slope m r)^2 - tide m r := sub_pos.mpr
    (lt_of_lt_of_le neg (by positivity))
  have a : compactness (slope m r) (tide m r) = m/r := by
    apply (div_eq_iff den.ne').mpr
    unfold slope tide
    rw [div_pow,mul_pow,rad]
    field_simp
    ring
  have b : radius (slope m r) (tide m r) = r := by
    have e : -2 * (m / r) / tide m r = r^2 := by
      unfold tide
      field_simp
    rw [radius,a,e,Real.sqrt_sq p.le]
  exact ⟨a,b,by rw [length,a,b,mul_div_cancel₀ _ p.ne']⟩

theorem unique {m' r' : ℝ} (hm : 0 < m) (hr : 2*m < r)
    (hm' : 0 < m') (hr' : 2*m' < r')
    (h : slope m r = slope m' r') (t : tide m r = tide m' r') :
    m = m' ∧ r = r' := by
  obtain ⟨_,a,b⟩ := inverse hm hr
  obtain ⟨_,c,d⟩ := inverse hm' hr'
  rw [h,t] at a b
  exact ⟨b.symm.trans d,a.symm.trans c⟩

/-- Affine (Rindler) and exponential lapse profiles matched at the origin.
These are local comparisons of lapse profiles. -/
def affine (n H z : ℝ) := n * (1 + H*z)
def exponential (n H z : ℝ) := n * Real.exp (H*z)

theorem affine_deriv (n H z : ℝ) :
    HasDerivAt (affine n H) (n * H) z := by
  simpa [affine] using! (((hasDerivAt_id' z).const_mul H).const_add 1).const_mul n

theorem exp_deriv (n H z : ℝ) :
    HasDerivAt (exponential n H) (exponential n H z * H) z := by
  simpa [exponential,mul_assoc] using! (((hasDerivAt_id' z).const_mul H).exp).const_mul n

theorem baselines (H : ℝ) {n : ℝ} (hn : 0 < n) :
    affine n H 0 = n ∧ exponential n H 0 = n ∧
    deriv (affine n H) 0/n = H ∧ deriv (exponential n H) 0/n = H ∧
    deriv (deriv (affine n H)) 0/n = 0 ∧
    deriv (deriv (exponential n H)) 0/n = H^2 := by
  have a : deriv (affine n H) = fun _ => n*H := funext fun z => (affine_deriv n H z).deriv
  have e : deriv (exponential n H) = fun z => exponential n H z * H :=
    funext fun z => (exp_deriv n H z).deriv
  have b : exponential n H 0 = n := by simp [exponential]
  rw [a,e,((exp_deriv n H 0).mul_const H).deriv,b]
  simp [affine,b,hn.ne',mul_assoc,sq]

/-- At fixed normalized slope, the three second derivatives are strictly
ordered whenever m > 0. No second-order Taylor expansion is required. -/
theorem distinguish (hm : 0 < m) (hr : 2*m < r) :
    let n := N m r
    let H := slope m r
    tide m r < deriv (deriv (affine n H)) 0/n ∧
    deriv (deriv (affine n H)) 0/n < deriv (deriv (exponential n H)) 0/n := by
  intro n H
  obtain ⟨_,_,_,_,a,b⟩ := baselines H (show 0 < n from (domain hm hr).2.2)
  rw [a,b]
  exact ⟨(signs hm hr).2,pow_pos (signs hm hr).1 _⟩

end Exterior
