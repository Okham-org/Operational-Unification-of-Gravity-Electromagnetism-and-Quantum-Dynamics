import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Test whether the same two local histories can also satisfy the metric
quadratic trace equation. The homogeneous d'Alembertian and the trace
equation are inputs. No variation of a metric action is formalized here.

Signature (-,+,+,+), x⁰ = c t, t in conformal seconds. R is the
physical Ricci scalar in inverse square metres. The source variable
is energy density minus three times pressure.
-/
noncomputable section
namespace GravityContrast
open Filter
open scoped Topology

variable {c g L v Λ β : ℝ} {r z R x y u b : ℝ → ℝ}

/-- The prepared spin gives z′(0) = 2g and z″(0) = 0. -/
theorem spin_jet {Q w : ℝ} (hx : x 0 = 1) (hy : y 0 = 0) (hu : u 0 = 0) (hb : b 0 = 1)
    (dx : HasDerivAt x 0 0) (dy : HasDerivAt y Q 0)
    (du : HasDerivAt u w 0) (db : HasDerivAt b 0 0)
    (dz : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt z (2*g*(x t*b t - y t*u t)) t) :
    HasDerivAt z (2*g) 0 ∧ HasDerivAt (deriv z) 0 0 := by
  refine ⟨by simpa [hx,hy,hu,hb] using dz.self_of_nhds,?_⟩
  have d := ((dx.fun_mul db).fun_sub (dy.fun_mul du)).const_mul (2*g)
  have e : deriv z =ᶠ[𝓝 (0:ℝ)] fun t => 2*g*(x t*b t - y t*u t) :=
    dz.mono fun _ h => h.deriv
  simpa [hy,hu] using d.congr_of_eventuallyEq e

/-- Differentiate r³R = A z twice along the reference history.
    The second derivative of r drops out at a zero of z. -/
theorem curvature_jet {A p w : ℝ} (hr : r 0 = 1) (hz : z 0 = 0)
    (dr : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ r t)
    (dr0 : deriv r 0 = L) (ddr : HasDerivAt (deriv r) w 0)
    (dR : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ R t)
    (dz : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ z t)
    (dz0 : deriv z 0 = p) (ddz : HasDerivAt (deriv z) 0 0)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), r t^3 * R t = A * z t) :
    R 0 = 0 ∧ deriv R 0 = A*p ∧ HasDerivAt (deriv R) (-6*L*(A*p)) 0 := by
  have h0 : R 0 = 0 := by simpa [hr,hz] using h.self_of_nhds
  have e : ∀ᶠ t in 𝓝 (0:ℝ), 3*r t^2*deriv r t*R t + r t^3*deriv R t = A*deriv z t := by
    filter_upwards [dr,dR,dz,h.eventually_nhds] with t hr' hR' hz' ht
    have d := ((hr'.hasDerivAt.fun_pow 3).fun_mul hR'.hasDerivAt).congr_of_eventuallyEq
      (show (fun t => A*z t) =ᶠ[𝓝 t] fun t => r t^3*R t from ht.mono fun _ u => u.symm)
    simpa using d.unique (hz'.hasDerivAt.const_mul A)
  have v0 : deriv R 0 = A*p := by simpa [hr,h0,dz0] using e.self_of_nhds
  refine ⟨h0,v0,?_⟩
  have r1 := dr.self_of_nhds.hasDerivAt
  have d := ((ddz.const_mul A).fun_sub
    ((((r1.fun_pow 2).const_mul 3).fun_mul ddr).fun_mul dR.self_of_nhds.hasDerivAt)).div
    (r1.fun_pow 3) (by simp [hr])
  have eq : deriv R =ᶠ[𝓝 (0:ℝ)] (fun t => A * deriv z t -
      3 * r t ^ 2 * deriv r t * R t) / (fun t => r t ^ 3) := by
    filter_upwards [e,r1.continuousAt.eventually_ne (show r 0 ≠ 0 by simp [hr])] with t ht ht'
    exact (eq_div_iff (pow_ne_zero 3 ht')).mpr (by linarith only [ht])
  apply (d.congr_of_eventuallyEq eq).congr_deriv
  simp [hr,h0,dr0,dz0,v0]
  ring

/-- The measured physical curvature slope before changing clock, in the
    reference model with conformal seconds. -/
theorem reference_speed (κ m g c : ℝ) :
    (12*κ*m/c^2)*(2*g) = 24*κ*m*g/c^2 := by ring

/-- Homogeneous scalar wave operator in a flat conformal metric. -/
def box (c : ℝ) (r R : ℝ → ℝ) (t : ℝ) :=
  -deriv (fun s => r s ^ 2 * deriv R s) t / (c^2 * r t ^ 4)

theorem box_at {d : ℝ} (hr : r 0 = 1) (dr : HasDerivAt r L 0)
    (dR : deriv R 0 = v) (ddR : HasDerivAt (deriv R) d 0) :
    box c r R 0 = -(d + 2*L*v) / c^2 := by
  rw [box,((dr.fun_pow 2).fun_mul ddR).deriv,hr,dR]
  norm_num
  ring

theorem crossing_box (hr : r 0 = 1) (dr : HasDerivAt r L 0)
    (dR : deriv R 0 = v) (ddR : HasDerivAt (deriv R) (-6*L*v) 0) :
    box c r R 0 = 4*L*v/c^2 := by
  rw [box_at hr dr dR ddR]
  ring

def quadratic (Λ β R : ℝ) := R - 2*Λ + β*R^2
def F (β R : ℝ) := 1 + 2*β*R

theorem f_deriv (Λ β R : ℝ) : HasDerivAt (quadratic Λ β) (F β R) R := by
  have d := ((hasDerivAt_id' R).sub_const (2*Λ)).fun_add
    (((hasDerivAt_id' R).fun_pow 2).const_mul β)
  apply d.congr_deriv
  simp [F]
  ring

/-- For F = df/dR the constant term disappears from the wave operator. -/
theorem box_F (dr : DifferentiableAt ℝ r 0)
    (dR : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ R t)
    (ddR : DifferentiableAt ℝ (deriv R) 0) :
    box c r (fun t => F β (R t)) 0 = 2*β * box c r R 0 := by
  have d := (dr.hasDerivAt.fun_pow 2).fun_mul ddR.hasDerivAt
  have h : (fun t => r t^2 * deriv (fun s => F β (R s)) t) =ᶠ[𝓝 (0:ℝ)]
      fun t => 2*β*(r t^2*deriv R t) := by
    filter_upwards [dR] with t ht
    have e : deriv (fun s => F β (R s)) t = 2*β*deriv R t :=
      ((ht.hasDerivAt.const_mul (2*β)).const_add 1).deriv
    rw [e]
    ring
  rw [box,box,((d.const_mul (2*β)).congr_of_eventuallyEq h).deriv,d.deriv]
  ring

/-- Negative of the geometric trace, paired with Θ = ρ − 3p. -/
def tracePart (Λ β R B : ℝ) := 2*quadratic Λ β R - F β R*R - 3*B

theorem trace_identity (Λ β R B : ℝ) :
    tracePart Λ β R (2*β*B) = R - 4*Λ - 6*β*B := by
  unfold tracePart quadratic F
  ring

theorem trace_box (dr : DifferentiableAt ℝ r 0)
    (dR : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ R t)
    (ddR : DifferentiableAt ℝ (deriv R) 0) :
    tracePart Λ β (R 0) (box c r (fun t => F β (R t)) 0) =
      R 0 - 4*Λ - 6*β*box c r R 0 := by
  rw [box_F dr dR ddR,trace_identity]

/-- Exact event test for R = Θ = 0. No choice of gravitational coupling
    alters this equality at a trace-free event. -/
theorem crossing_law (hc : 0 < c) (hr : r 0 = 1) (dr : HasDerivAt r L 0)
    (hR : R 0 = 0) (dR : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ R t)
    (dR0 : deriv R 0 = v) (ddR : HasDerivAt (deriv R) (-6*L*v) 0) :
    tracePart Λ β (R 0) (box c r (fun t => F β (R t)) 0) = 0 ↔
      c^2*Λ + 6*β*L*v = 0 := by
  rw [trace_box dr.differentiableAt dR ddR.differentiableAt,hR,
      crossing_box hr dr dR0 ddR]
  field_simp
  constructor <;> intro e <;> linarith only [e]

theorem opposite_iff (hc : 0 < c) (hL : L ≠ 0) (hv : v ≠ 0) :
    (c^2*Λ + 6*β*L*v = 0 ∧ c^2*Λ + 6*β*(-L)*v = 0) ↔ Λ = 0 ∧ β = 0 := by
  constructor
  · rintro ⟨p,n⟩
    constructor
    · apply mul_left_cancel₀ (pow_ne_zero 2 hc.ne')
      linarith only [p,n]
    · apply mul_left_cancel₀ (mul_ne_zero hL hv)
      linarith only [p,n]
  · rintro ⟨rfl,rfl⟩
    simp

/-- The nonzero reference expansion and curvature velocity are essential. -/
theorem degenerate (hc : 0 < c) (h : L*v = 0) :
    (c^2*Λ + 6*β*L*v = 0 ∧ c^2*Λ + 6*β*(-L)*v = 0) ↔ Λ = 0 := by
  rcases mul_eq_zero.mp h with e|e <;> simp [e,hc.ne']

/-- The two histories share the parameters Λ, β and the first curvature
    derivative v. Only the trace at their common preparation is tested. -/
structure Crossing (c L v Λ β : ℝ) (r R : ℝ → ℝ) : Prop where
  hr : r 0 = 1
  dr : HasDerivAt r L 0
  hR : R 0 = 0
  dR : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ R t
  dR0 : deriv R 0 = v
  ddR : HasDerivAt (deriv R) (-6*L*v) 0
  law : tracePart Λ β (R 0) (box c r (fun t => F β (R t)) 0) = 0

/-- Construct the event from the original history and a proposed
    quadratic trace equation at its trace-free preparation. -/
theorem reference_crossing {κ m w : ℝ} (hr : r 0 = 1) (hz : z 0 = 0)
    (dr : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ r t)
    (dr0 : deriv r 0 = L) (ddr : HasDerivAt (deriv r) w 0)
    (dR : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ R t)
    (dz : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ z t)
    (dz0 : HasDerivAt z (2*g) 0) (ddz : HasDerivAt (deriv z) 0 0)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), r t^3 * R t = (12*κ*m/c^2) * z t)
    (law : tracePart Λ β (R 0) (box c r (fun t => F β (R t)) 0) = 0) :
    Crossing c L (24*κ*m*g/c^2) Λ β r R := by
  have e := curvature_jet hr hz dr dr0 ddr dR dz dz0.deriv ddz h
  rw [reference_speed] at e
  exact ⟨hr,dr0 ▸ dr.self_of_nhds.hasDerivAt,e.1,dR,e.2.1,e.2.2,law⟩

theorem two_branches {s S : ℝ → ℝ} (hc : 0 < c) (hL : L ≠ 0) (hv : v ≠ 0)
    (p : Crossing c L v Λ β r R) (n : Crossing c (-L) v Λ β s S) :
    Λ = 0 ∧ β = 0 := by
  apply (opposite_iff hc hL hv).mp
  exact ⟨(crossing_law hc p.hr p.dr p.hR p.dR p.dR0 p.ddR).mp p.law,
         (crossing_law hc n.hr n.dr n.hR n.dR n.dR0 n.ddR).mp n.law⟩

/-- Along a local response curve, B is the measured wave operator on R.
    The trace must hold in a neighborhood for this step. -/
theorem trace_deriv {B Θ : ℝ → ℝ} {w h a : ℝ}
    (law : ∀ᶠ t in 𝓝 (0:ℝ), R t - 4*Λ - 6*β*B t = a*Θ t)
    (dR : HasDerivAt R v 0) (dB : HasDerivAt B w 0) (dΘ : HasDerivAt Θ h 0) :
    v - 6*β*w = a*h := by
  have d := (dR.sub_const (4*Λ)).fun_sub (dB.const_mul (6*β))
  have e : (fun t => a*Θ t) =ᶠ[𝓝 (0:ℝ)] fun t => R t - 4*Λ - 6*β*B t :=
    law.mono fun _ h => h.symm
  exact (d.congr_of_eventuallyEq e).unique (dΘ.const_mul a)

/-- U and W are the dimensionless slope and the per-sector work density
    per unit y. Their trace normalization is supplied independently. -/
theorem slope_response {G U W C D : ℝ}
    (hc : 0 < c) (hu : U ≠ 0) (hw : W ≠ 0)
    (slope : C - 6*β*D = (8*Real.pi*G/c^4)*(24*U*W)) :
    G = c^4*C/(192*Real.pi*U*W) - 6*β*c^4*D/(192*Real.pi*U*W) := by
  have hp := Real.pi_pos
  field_simp at slope ⊢
  linarith only [slope]

/-- Derivatives against a common local reading with nonzero speed Q. -/
theorem response_against {G U W Q w : ℝ} {Θ B : ℝ → ℝ}
    (hc : 0 < c) (hu : U ≠ 0) (hw : W ≠ 0) (hq : Q ≠ 0)
    (law : ∀ᶠ t in 𝓝 (0:ℝ), R t - 4*Λ - 6*β*B t = (8*Real.pi*G/c^4)*Θ t)
    (dR : HasDerivAt R v 0) (dB : HasDerivAt B w 0)
    (dΘ : HasDerivAt Θ (24*U*W*Q) 0) :
    G = c^4*(v/Q)/(192*Real.pi*U*W) - 6*β*c^4*(w/Q)/(192*Real.pi*U*W) := by
  apply slope_response hc hu hw
  rw [← mul_div_assoc,← sub_div,trace_deriv law dR dB dΘ,← mul_assoc,mul_div_cancel_right₀ _ hq]

end GravityContrast
