import ClockGradient
import Mathlib.Analysis.Calculus.MeanValue

/-!
# From a two-channel action to a local release experiment

A static rectilinear radar chart uses time units on both axes. Positive
profiles V may differ between test bodies. Euler--Lagrange dynamics and
the prescription for the two null rates are explicit physical inputs.
No field equation, source law, or universal profile is assumed.
-/

namespace ReleaseStudy
noncomputable section
open Real ClockGradient

def lag (V : ℝ → ℝ) (x v : ℝ) : ℝ := -V x * √(1-v^2)

def momentum (V : ℝ → ℝ) (x v : ℝ) : ℝ := V x * v / √(1-v^2)

/-- The input channels use the rate of the base observer to measure
the common factor N. Multiplication by the rest energy is extra. -/
theorem channel_action {C : ℝ → ℝ → ℝ} (p : Channels C)
    (N : ℝ → ℝ) (E x v : ℝ) (hn : 0 < N x) (hv : |v| < 1) :
    -E * C (N x*(1-v)) (N x*(1+v)) = lag (fun z => E * N z) x v := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hv
  rw [geometric_mean p (mul_pos hn (by linarith)) (mul_pos hn (by linarith)),
    show N x*(1-v)*(N x*(1+v)) = (N x)^2 * (1-v^2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn.le]
  unfold lag
  ring

theorem momentum_derivative (V : ℝ → ℝ) (x v : ℝ) (hv : 0 < 1-v^2) :
    HasDerivAt (lag V x) (momentum V x v) v := by
  have b := (((hasDerivAt_id' v).fun_pow 2).const_sub 1).sqrt hv.ne'
  have r := b.const_mul (-V x)
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at r
  unfold momentum lag
  convert r using 1
  ring

/-- The derivative of Euler--Lagrange momentum at a release from rest.
The functions X and v are position and radar velocity on the path.
Only their values and derivatives at the release event are needed. -/
theorem impulse {V X v : ℝ → ℝ} {a t : ℝ}
    (dV : DifferentiableAt ℝ V (X t)) (dX : HasDerivAt X 0 t)
    (rest : v t = 0) (dv : HasDerivAt v a t) :
    HasDerivAt (fun s => momentum V (X s) (v s)) (V (X t)*a) t := by
  have p := HasDerivAt.comp (h := X) (h₂ := V) t dV.hasDerivAt dX
  have positive : 0 < 1-(v t)^2 := by norm_num [rest]
  have s := ((dv.fun_pow 2).const_sub 1).sqrt positive.ne'
  have r := (p.fun_mul dv).fun_div s (Real.sqrt_ne_zero'.mpr positive)
  simpa [momentum, Function.comp_apply, rest] using r

/-- The Euler--Lagrange equation at one event, with no trajectory
existence, stability or global extremality assumption. -/
def equation (V X v : ℝ → ℝ) (t : ℝ) : Prop :=
  deriv (fun s => momentum V (X s) (v s)) t =
    deriv (fun y => lag V y (v t)) (X t)

def release (V : ℝ → ℝ) (x : ℝ) : ℝ := -(deriv V x / V x)

theorem release_iff {V X v : ℝ → ℝ} {a t : ℝ}
    (positive : 0 < V (X t)) (dV : DifferentiableAt ℝ V (X t))
    (dX : HasDerivAt X 0 t) (rest : v t = 0) (dv : HasDerivAt v a t) :
    equation V X v t ↔ a = release V (X t) := by
  unfold equation
  rw [(impulse dV dX rest dv).deriv, rest]
  have z : (fun y => lag V y 0) = -V := by funext y; simp [lag]
  rw [z, dV.hasDerivAt.neg.deriv]
  unfold release
  rw [← neg_div, eq_div_iff positive.ne', mul_comm a]

/-- At every position the differential acceleration of two test bodies
is exactly the gradient of their log ratio with a minus sign. -/
theorem ratio_gradient {V W : ℝ → ℝ} {x : ℝ} (vp : 0 < V x) (wp : 0 < W x)
    (dv : DifferentiableAt ℝ V x) (dw : DifferentiableAt ℝ W x) :
    HasDerivAt (fun t => log (V t / W t)) (release W x - release V x) x := by
  have h := (dv.hasDerivAt.fun_div dw.hasDerivAt wp.ne').log (div_pos vp wp).ne'
  unfold release
  convert h using 1
  field_simp
  ring

/-- On the full radar line, same release at every site is equivalent
to equality of the profiles normalized at the origin. -/
theorem universal_iff {V W : ℝ → ℝ} (vp : ∀ x, 0 < V x) (wp : ∀ x, 0 < W x)
    (dv : Differentiable ℝ V) (dw : Differentiable ℝ W) :
    (∀ x, release V x = release W x) ↔
      ∀ x, V x / V 0 = W x / W 0 := by
  have h (x : ℝ) := ratio_gradient (vp x) (wp x) (dv x) (dw x)
  have rearrange (x : ℝ) : log (V x / W x) = log (V 0 / W 0) ↔
      V x / V 0 = W x / W 0 := by
    have logeq : log (V x / W x) = log (V 0 / W 0) ↔ V x / W x = V 0 / W 0 := by
      refine ⟨fun e => ?_, congrArg Real.log⟩
      simpa only [Real.exp_log (div_pos (vp x) (wp x)), Real.exp_log (div_pos (vp 0) (wp 0))]
        using congrArg Real.exp e
    rw [logeq,
      div_eq_div_iff (wp x).ne' (wp 0).ne', div_eq_div_iff (vp 0).ne' (wp 0).ne',
      mul_comm (V 0)]
  constructor
  · intro same x
    apply (rearrange x).mp
    apply is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt)
    intro y
    rw [(h y).deriv, same y, sub_self]
  · intro eq x
    have e : (fun y => log (V y / W y)) = fun _ => log (V 0 / W 0) :=
      funext (fun y => (rearrange y).mpr (eq y))
    have step := h x
    rw [e] at step
    exact (sub_eq_zero.mp (step.unique (hasDerivAt_const _ _))).symm

/-- A common rate factor cancels the scale E, even for an excitation. -/
theorem scaled {N : ℝ → ℝ} {E x : ℝ} (he : 0 < E)
    (d : DifferentiableAt ℝ N x) :
    release (fun t => E * N t) x = release N x := by
  unfold release
  rw [(d.hasDerivAt.const_mul E).deriv, mul_div_mul_left _ _ he.ne']

/-- In a static radar chart with dl=c N dx and dtau=N dt at rest,
physical acceleration at release is the radar acceleration times c/N.
This conversion and the identification of N are additional inputs. -/
theorem static_release {N : ℝ → ℝ} {E x c : ℝ} (hc : 0 < c) (he : 0 < E)
    (hn : 0 < N x) (d : DifferentiableAt ℝ N x) :
    c / N x * release (fun t => E*N t) x =
      -(c^2 * (deriv N x / (c * N x)) / N x) := by
  rw [scaled he d]
  unfold release
  field_simp

/-- A smooth interpolant of two rates, in units where the two radar
labels are 0 and 1. The endpoint log ratio p need not be small. -/
def bridge (p a x : ℝ) := exp (p*x + (-a-p) * (x*(1-x)))

theorem bridge_deriv (p a x : ℝ) :
    HasDerivAt (bridge p a)
      (bridge p a x * (p + (-a-p) * (1-2*x))) x := by
  have d := hasDerivAt_id' x
  have h := ((d.const_mul p).add
      ((d.fun_mul (d.const_sub 1)).const_mul (-a-p))).exp
  simp only [Pi.add_apply] at h
  unfold bridge
  convert h using 1
  ring

/-- Two anchored clock readings leave the release acceleration arbitrary,
even with a positive smooth profile and the same release dynamics. -/
theorem arbitrary_release (p a : ℝ) :
    (∀ x, 0 < bridge p a x) ∧ Differentiable ℝ (bridge p a) ∧
    bridge p a 0 = 1 ∧ bridge p a 1 = exp p ∧ release (bridge p a) 0 = a := by
  refine ⟨fun _ => exp_pos _, fun x => (bridge_deriv p a x).differentiableAt, ?_, ?_, ?_⟩
  · simp [bridge]
  · simp [bridge]
  · rw [release, (bridge_deriv p a 0).deriv]
    simp [bridge]

/-- Every gap keeps the same sign of the clock slope if a is close
enough to the affine-interpolation value. This does not select a. -/
theorem rising {p a x : ℝ} (control : |a+p| < p) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 < deriv (bridge p a) x := by
  rw [(bridge_deriv p a x).deriv]
  apply mul_pos (exp_pos _)
  have d : |1-2*x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have aux : |(-a-p)*(1-2*x)| < p := by
    rw [abs_mul, show -a-p = -(a+p) by ring, abs_neg]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) d) control
  linarith only [(abs_lt.mp aux).1]

/-- A profile linear in log rate fixes a constant radar release.
This is the additional interpolation choice a=-p. -/
theorem affine_log (p x : ℝ) :
    release (bridge p (-p)) x = -p := by
  rw [release, (bridge_deriv p (-p) x).deriv]
  have h : bridge p (-p) x ≠ 0 := (Real.exp_pos _).ne'
  simp [mul_div_cancel_left₀ _ h]

/-- At the base with N(0)=1, assume that reversible lifting work is
the change in V, and use the measured inertial mass calibration.
The rate of a released body here is relative to static observers. -/
theorem lift_release {V : ℝ → ℝ} {m c : ℝ} (hc : 0 < c) (hm : 0 < m)
    (cal : V 0 = m*c^2) :
    deriv V 0 / c = -m * (c * release V 0) := by
  unfold release
  rw [cal]
  field_simp

/-- For two levels of a single body and a calibrated lower level,
the predicted difference in lifting forces is equivalent to common fall. -/
theorem differential_iff {V W : ℝ → ℝ} {m n c g : ℝ} (hc : 0 < c)
    (hm : 0 < m) (hn : 0 < n) (cv : V 0 = m*c^2) (cw : W 0 = n*c^2)
    (base : c * release V 0 = -g) :
    deriv W 0 / c - deriv V 0 / c = g * (n-m) ↔ c * release W 0 = -g := by
  rw [lift_release hc hm cv, lift_release hc hn cw, base]
  constructor
  · intro h
    apply mul_left_cancel₀ hn.ne'
    linarith
  · intro h
    rw [h]
    ring

/-- Spatial primitive in a proper-distance coordinate. -/
theorem primitive {N : ℝ → ℝ} {z : ℝ} (c : ℝ) (p : 0 < N z)
    (d : DifferentiableAt ℝ N z) :
    HasDerivAt (fun s => -(c^2)*log (N s)) (c^2 * release N z) z := by
  unfold release
  convert (d.hasDerivAt.log p.ne').const_mul (-(c^2)) using 1
  ring

end
end ReleaseStudy
