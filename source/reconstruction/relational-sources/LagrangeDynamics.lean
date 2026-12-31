import LagrangeSpace
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Positivity

/-!
Regular two-dimensional Lagrange example with velocity-dependent Hessian.
The source is an imposed constant transverse coupling B. Different B give
different solutions at the same energy, even starting at identical position
and velocity. No gravitational interpretation is needed.
-/
noncomputable section
namespace LagrangeDynamics
open LagrangeSpace Real

abbrev Plane := ℝ × ℝ

def dot (u w : Plane) := u.1*w.1 + u.2*w.2
def speed2 (v : Plane) := dot v v

def action (B : ℝ) (x v : Plane) :=
  speed2 v / 2 + speed2 v ^ 2 / 4 + B * x.1 * v.2 - 1

theorem smooth (B : ℝ) (x : Plane) : ContDiff ℝ 3 (action B x) := by
  unfold action speed2 dot
  fun_prop

theorem line (v u : Plane) :
    HasDerivAt (fun t : ℝ => v + t • u) u 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add v

theorem along (v u : Plane) (f : Plane → ℝ) (d : DifferentiableAt ℝ f v) :
    HasDerivAt (fun t : ℝ => f (v + t • u)) (fderiv ℝ f v u) 0 :=
  d.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line v u) (by simp)

theorem lineX (v u : Plane) :
    HasDerivAt (fun t : ℝ => (v + t • u).1) u.1 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const u.1).const_add v.1

theorem lineY (v u : Plane) :
    HasDerivAt (fun t : ℝ => (v + t • u).2) u.2 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const u.2).const_add v.2

theorem speed_change (v u : Plane) :
    HasDerivAt (fun t : ℝ => speed2 (v + t • u)) (2 * dot v u) 0 := by
  exact (((lineX v u).fun_mul (lineX v u)).fun_add ((lineY v u).fun_mul (lineY v u))).congr_deriv
    (by simp [dot]; ring)

theorem momentum (B : ℝ) (x v w : Plane) :
    fderiv ℝ (action B x) v w = (1 + speed2 v) * dot v w + B * x.1 * w.2 := by
  have d := speed_change v w
  have e := ((((d.div_const 2).fun_add ((d.fun_pow 2).div_const 4))).fun_add
    ((lineY v w).const_mul (B * x.1))).sub_const 1
  apply (along v w _ ((smooth B x).differentiable (by norm_num) v)).unique
  exact e.congr_deriv (by simp; ring)

theorem hessian (B : ℝ) (x v u w : Plane) :
    H (action B x) v u w =
      (1 + speed2 v) * dot u w + 2 * dot v u * dot v w := by
  have d := ((firstC (smooth B x)).differentiable (by norm_num) v).hasFDerivAt
  have z := d.comp_hasDerivAt_of_eq 0 (line v u) (by simp)
  have f := z.clm_apply (hasDerivAt_const (0:ℝ) w)
  simp only [map_zero,add_zero,Function.comp_apply,momentum] at f
  have dw := ((lineX v u).mul_const w.1).fun_add ((lineY v u).mul_const w.2)
  have a := (((speed_change v u).const_add 1).fun_mul dw).add_const (B * x.1 * w.2)
  apply f.unique
  exact a.congr_deriv (by simp [dot]; ring)

theorem speed_nonneg (v : Plane) : 0 ≤ speed2 v := by
  simp only [speed2,dot,← sq]
  positivity

theorem definite (B : ℝ) (x v u : Plane) (hu : u ≠ 0) :
    0 < H (action B x) v u u := by
  have k : 0 < dot u u := by
    unfold dot
    by_cases h : u.1 = 0
    · have h' : u.2 ≠ 0 := fun p => hu (Prod.ext h p)
      nlinarith [sq_pos_of_ne_zero h']
    · nlinarith [sq_pos_of_ne_zero h]
  rw [hessian]
  exact add_pos_of_pos_of_nonneg (mul_pos (by linarith [speed_nonneg v]) k)
    (by nlinarith [sq_nonneg (dot v u)])

theorem regular (B : ℝ) (x : Plane) : Regular (action B x) := by
  intro v u w h
  by_contra e
  have p := definite B x v (u-w) (sub_ne_zero.mpr e)
  rw [map_sub (H (action B x) v),h,sub_self] at p
  exact lt_irrefl (0:ℝ) p

theorem velocity_dependence (B : ℝ) (x : Plane) :
    H (action B x) 0 (1,0) (1,0) = 1 ∧
    H (action B x) (1,0) (1,0) (1,0) = 4 := by
  norm_num [hessian,speed2,dot]

theorem same_energy (B : ℝ) (x v : Plane) :
    energy (action B x) v = 1 + speed2 v / 2 + 3 * speed2 v ^ 2 / 4 := by
  rw [energy,momentum]
  unfold action speed2
  ring


theorem position_gradient (B : ℝ) (x v w : Plane) :
    fderiv ℝ (fun y => action B y v) x w = B*w.1*v.2 := by
  have sm : DifferentiableAt ℝ (fun y => action B y v) x := by
    unfold action
    fun_prop
  apply (along x w _ sm).unique
  exact ((((lineX x w).const_mul B).mul_const v.2).const_add
    (speed2 v / 2 + speed2 v ^ 2 / 4)).sub_const 1

/-- On the unit-speed shell B=2k gives angular frequency k.
Position, velocity, and the momentum equation are tested separately. -/
def orbit (k t : ℝ) : Plane := (sin (k*t) / k, (cos (k*t) - 1) / k)
def tangent (k t : ℝ) : Plane := (cos (k*t), -sin (k*t))

theorem common_start (k : ℝ) : orbit k 0 = 0 ∧ tangent k 0 = (1,0) := by
  simp [orbit,tangent]

theorem velocity {k : ℝ} (hk : k ≠ 0) (t : ℝ) :
    HasDerivAt (orbit k) (tangent k t) t := by
  have d := (hasDerivAt_id' t).const_mul k
  have a := (d.sin.div_const k).prodMk ((d.cos.sub_const 1).div_const k)
  exact a.congr_deriv (by simp [tangent,hk,neg_div])

theorem unit_speed (k t : ℝ) : speed2 (tangent k t) = 1 := by
  simp only [speed2,dot,tangent,← sq,neg_sq]
  exact Real.cos_sq_add_sin_sq _

theorem budget (k t : ℝ) :
    energy (action (2*k) (orbit k t)) (tangent k t) = 9/4 := by
  rw [same_energy,unit_speed]
  norm_num

theorem projection {k : ℝ} (hk : k ≠ 0) (w : Plane) (t : ℝ) :
    fderiv ℝ (action (2*k) (orbit k t)) (tangent k t) w = 2 * cos (k*t) * w.1 := by
  rw [momentum,unit_speed]
  simp only [dot,orbit,tangent]
  field_simp
  ring

/-- Euler-Lagrange for every spatial test direction, all real times. -/
theorem dynamics {k : ℝ} (hk : k ≠ 0) (w : Plane) (t : ℝ) :
    HasDerivAt (fun s => fderiv ℝ (action (2*k) (orbit k s)) (tangent k s) w)
      (fderiv ℝ (fun y => action (2*k) y (tangent k t)) (orbit k t) w) t := by
  simp_rw [projection hk, position_gradient]
  have d := (((hasDerivAt_id' t).const_mul k).cos.const_mul 2).mul_const w.1
  exact d.congr_deriv (by simp [tangent]; ring)

/-- A relational trace independent of the label t. At each non-origin
point the transverse coupling follows from the two recorded coordinates. -/
theorem trace {k : ℝ} (hk : k ≠ 0) (t : ℝ) :
    k * speed2 (orbit k t) = -2 * (orbit k t).2 := by
  unfold speed2 dot orbit
  dsimp only
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq (k*t)]

theorem distinct {a b t s : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (ne : a ≠ b)
    (same : orbit a t = orbit b s) : orbit a t = 0 := by
  have e : a * speed2 (orbit a t) = b * speed2 (orbit a t) := by
    rw [trace ha,same,trace hb]
  have z : speed2 (orbit a t) = 0 := by
    by_contra h
    exact ne (mul_right_cancel₀ h e)
  unfold speed2 dot at z
  exact Prod.ext (show (orbit a t).1 = 0 from by nlinarith [sq_nonneg ((orbit a t).2)])
    (show (orbit a t).2 = 0 from by nlinarith [sq_nonneg ((orbit a t).1)])

end LagrangeDynamics

