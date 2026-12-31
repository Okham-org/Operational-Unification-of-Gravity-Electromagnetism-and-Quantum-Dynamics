import Exterior
import ClockRelease
import Operational

/-! Three meanings of mass. A conserved account label is not identified
with a source mass. A freely moving test mass multiplies the given action.
A static source enters a specified Schwarzschild solution through m=GM/c².
The exterior calculations compare separate solutions, each normalized
at its own infinity. They are not a two-body solution. -/
noncomputable section
namespace MassTest
open Exterior

/-- At fixed observed release law, multiplying the whole action by the
same positive mass on both sides leaves the equation unchanged. -/
theorem test_mass {m : ℝ} (hm : 0 < m)
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {Q : V → ℝ} (s : EchoForm.Survey Q) (n : ℝ) (a w : V) (d : ℝ) :
    m * (n * EchoForm.optical s a w) = m * (-d) ↔
      n * EchoForm.optical s a w = -d := by
  exact mul_right_inj' hm.ne'

/-- The energy labels in the operational account can differ and the clock
increments still coincide. The labels can also coincide with different
increments. No statement about physical mass is used here. -/
theorem independent (x y : ℝ) {p : ℝ} (hp : 0 < p) :
    ∃ r : Operational.Profile false, ∃ z : Bool → Operational.State,
      Operational.instrument.energy (z false) = 1 + x^2 ∧
      Operational.instrument.energy (z true) = 1 + y^2 ∧
      (∀ t : ℝ, 0 < t →
        Operational.interval (z true) (Operational.advance r z t true) /
        Operational.interval (z false) (Operational.advance r z t false) = p) := by
  let r : Operational.Profile false := ⟨fun i => if i then p else 1,
    by rintro (_|_) <;> simp [hp],rfl⟩
  let z : Bool → Operational.State := fun i => if i then (y,0) else (x,0)
  refine ⟨r,z,?_,?_,fun t ht => Operational.calibrated r z ht true⟩
  · simp [Operational.instrument,z,add_comm]
  · simp [Operational.instrument,z,add_comm]

variable {m r k : ℝ}

theorem radius_order (hm : 0 < m) (hr : 2*m < r) {u : ℝ} (hu : r < u) :
    N m r < N m u := by
  exact Real.sqrt_lt_sqrt (domain hm hr).2.1.le
    (sub_lt_sub_left (div_lt_div_of_pos_left (by positivity) (domain hm hr).1 hu) 1)

theorem mass_order (hm : 0 < m) (h : m < k) (hr : 2*k < r) :
    N k r < N m r := by
  have hk := hm.trans h
  exact Real.sqrt_lt_sqrt (domain hk hr).2.1.le
    (sub_lt_sub_left (div_lt_div_of_pos_right (by linarith) (domain hk hr).1) 1)

theorem same_rate_iff (hm : 0 < m) (hr : 2*m < r) {u : ℝ}
    (hk : 0 < k) (hu : 2*k < u) : N m r = N k u ↔ m/r = k/u := by
  have sq1 : N m r ^ 2 = 1 - 2*m/r := Real.sq_sqrt (domain hm hr).2.1.le
  have sq2 : N k u ^ 2 = 1 - 2*k/u := Real.sq_sqrt (domain hk hu).2.1.le
  rw [mul_div_assoc] at sq1 sq2
  constructor
  · intro h
    rw [h] at sq1
    linarith
  · intro h
    unfold N
    rw [mul_div_assoc,h,mul_div_assoc]

/-- Same lapse, generally different proper support and curvature. -/
theorem rescale (hm : 0 < m) (hr : 2*m < r) (hk : 0 < k) :
    2*(k*m) < k*r ∧ N (k*m) (k*r) = N m r ∧
    Exterior.slope (k*m) (k*r) = Exterior.slope m r / k ∧ tide (k*m) (k*r) = tide m r / k^2 := by
  have out : 2*(k*m) < k*r := by
    rw [← mul_assoc, mul_comm 2 k, mul_assoc]
    exact mul_lt_mul_of_pos_left hr hk
  have eq := (same_rate_iff (mul_pos hk hm) out hm hr).mpr (mul_div_mul_left _ _ hk.ne')
  obtain ⟨pr,_,pn⟩ := domain hm hr
  refine ⟨out,eq,?_,?_⟩
  · unfold Exterior.slope
    rw [eq]
    field_simp
  · unfold tide
    field_simp

theorem doubled (hm : 0 < m) (hr : 2*m < r) :
    N (2*m) (2*r) = N m r ∧
    0 < Exterior.slope (2*m) (2*r) ∧ Exterior.slope (2*m) (2*r) < Exterior.slope m r ∧
    tide m r < tide (2*m) (2*r) ∧ tide (2*m) (2*r) < 0 := by
  obtain ⟨_,eq,aa,kk⟩ := rescale hm hr two_pos
  obtain ⟨a,t⟩ := signs hm hr
  rw [aa,kk]
  exact ⟨eq,by linarith,by linarith,by linarith,by linarith⟩

end MassTest
