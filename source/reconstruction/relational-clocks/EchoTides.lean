import StaticTides
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-!
# A clock comparison parameterized by echoes

The independent reading u is signed half the round-trip time in seconds on
the base clock. R is the remote clock rate relative to that base. A physical
bridge assumes a stationary comparison, reciprocal radial null propagation,
no turnaround delay, and an oriented proper length s along the same channel.
The branch s' = c R is derived from the supplied local null condition.
Tides require a spatial geodesic, as in a static radial symmetry direction.
-/

noncomputable section
namespace EchoTides

open Filter Set
open scoped Topology

variable {R s F : ℝ → ℝ} {c : ℝ}

/-- In the static null model, base clock time parameterizes each outward
ray. Signed orientation eliminates the negative square root. -/
theorem null_speed {u v : ℝ} (hc : 0 < c) (hr : 0 < R u)
    (hs : HasDerivAt s v u) (orient : 0 ≤ v)
    (null : -(c * R u)^2 + v^2 = 0) :
    HasDerivAt s (c * R u) u := by
  have h : v^2 = (c * R u)^2 := by linarith
  have k := congrArg Real.sqrt h
  rw [Real.sqrt_sq orient, Real.sqrt_sq (mul_pos hc hr).le] at k
  exact k ▸ hs

/-- The proper separation of the two stations can be reconstructed
without a supplied ruler, conditional on the propagation law. -/
theorem separation {a b : ℝ} (h : ∀ u ∈ uIcc a b, HasDerivAt s (c * R u) u)
    (cont : ContinuousOn R (uIcc a b)) :
    s b - s a = c * ∫ u in a..b, R u := by
  rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun u => c * R u) h
        ((continuousOn_const.mul cont).intervalIntegrable)]

/-- The derivative cR already involves the rate measurement. Differentiating
again contributes a square of the first derivative, even in a flat model. -/
structure Channel (R s F : ℝ → ℝ) (c : ℝ) : Prop where
  speed : 0 < c
  origin : s 0 = 0
  base : 0 < F 0
  rate : ∀ᶠ u in 𝓝 (0 : ℝ), R u = F (s u) / F 0
  nullLaw : ∀ᶠ u in 𝓝 (0 : ℝ), HasDerivAt s (c * R u) u
  smooth : ∀ᶠ u in 𝓝 (0 : ℝ), DifferentiableAt ℝ F (s u)
  twice : DifferentiableAt ℝ (deriv F) 0

theorem normalized (h : Channel R s F c) : R 0 = 1 := by
  rw [h.rate.self_of_nhds, h.origin, div_self h.base.ne']

theorem chain (h : Channel R s F c) :
    ∀ᶠ u in 𝓝 (0 : ℝ),
      HasDerivAt R (deriv F (s u) * (c * R u) / F 0) u := by
  filter_upwards [h.rate.eventually_nhds, h.nullLaw, h.smooth] with u eq ds df
  exact ((df.hasDerivAt.comp u ds).div_const (F 0)).congr_of_eventuallyEq eq

theorem first (h : Channel R s F c) :
    HasDerivAt R (deriv F 0 * c / F 0) 0 := by
  simpa only [h.origin, normalized h, mul_one] using (chain h).self_of_nhds

theorem second (h : Channel R s F c) :
    HasDerivAt (deriv R)
      ((deriv (deriv F) 0 * c * c + deriv F 0 * (c * deriv R 0)) / F 0) 0 := by
  have ds := h.nullLaw.self_of_nhds
  rw [normalized h, mul_one] at ds
  have ddf : DifferentiableAt ℝ (deriv F) (s 0) := by rw [h.origin]; exact h.twice
  have dc := ddf.hasDerivAt.comp 0 ds
  have dr := (first h).differentiableAt.hasDerivAt
  have m := (dc.fun_mul (dr.const_mul c)).div_const (F 0)
  simp only [Function.comp_apply, h.origin, normalized h, mul_one] at m
  exact m.congr_of_eventuallyEq ((chain h).mono fun _ d => d.deriv)

/-- Local inversion at the base. The first output gives the signed
static support acceleration. The second requires a geodesic for its
identification with a tidal component. -/
theorem recover (h : Channel R s F c) :
    c * deriv R 0 = c^2 * deriv F 0 / F 0 ∧
    (deriv (deriv R) 0 - (deriv R 0)^2) / c^2 = deriv (deriv F) 0 / F 0 := by
  rw [(second h).deriv, (first h).deriv]
  have hc := h.speed.ne'
  have hf := h.base.ne'
  constructor
  · field_simp
  · field_simp
    ring

/-- A spatial geodesic may be supplied by StaticTides.along_curve.
The static metric is used only in this geometric interpretation. -/
theorem geodesic (h : Channel R s F c) (J : StaticTides.Jet) (v : StaticTides.Vec)
    (base : F 0 = J.N)
    (path : HasDerivAt (deriv F) (StaticTides.geodesicSecond J v) 0) :
    (deriv (deriv R) 0 - (deriv R 0)^2) / c^2 =
      StaticTides.along (StaticTides.tide J) v := by
  rw [(recover h).2, path.deriv, base, StaticTides.geodesic]

/-- In a single direction the vanishing of the normalized second proper
derivative is testable even at zero gradient. It does not imply flatness. -/
theorem zero_iff (h : Channel R s F c) :
    deriv (deriv F) 0 / F 0 = 0 ↔ deriv (deriv R) 0 = (deriv R 0)^2 := by
  rw [← (recover h).2, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 h.speed.ne'),
      sub_eq_zero]

/-- Without a null law, a known first-order distance calibration d
is sufficient at a stationary point of the observed clock rate.
The unknown second derivative of the station-to-length map drops out.
At nonzero gradient the next family demonstrates an actual ambiguity. -/
theorem stationary {d : ℝ} (hd : d ≠ 0) (hs : s 0 = 0)
    (ds : HasDerivAt s d 0) (base : 0 < F 0)
    (rate : ∀ᶠ u in 𝓝 (0 : ℝ), R u = F (s u) / F 0)
    (smooth : ∀ᶠ u in 𝓝 (0 : ℝ), DifferentiableAt ℝ F (s u) ∧ DifferentiableAt ℝ s u)
    (twiceF : DifferentiableAt ℝ (deriv F) 0)
    (twiceS : DifferentiableAt ℝ (deriv s) 0) (stop : deriv R 0 = 0) :
    deriv F 0 = 0 ∧ deriv (deriv R) 0 / d^2 = deriv (deriv F) 0 / F 0 := by
  have eq : deriv R =ᶠ[𝓝 0] fun u => deriv F (s u) * deriv s u / F 0 := by
    filter_upwards [rate.eventually_nhds, smooth] with u hu H
    exact (((H.1.hasDerivAt.comp u H.2.hasDerivAt).div_const (F 0)).congr_of_eventuallyEq
      hu).deriv
  have flat := eq.self_of_nhds
  dsimp only at flat
  rw [stop, hs, ds.deriv, eq_comm, div_eq_zero_iff, or_iff_left base.ne', mul_eq_zero,
    or_iff_left hd] at flat
  have ddf : DifferentiableAt ℝ (deriv F) (s 0) := by rwa [hs]
  have m := (((ddf.hasDerivAt.comp 0 ds).fun_mul twiceS.hasDerivAt).div_const
    (F 0)).congr_of_eventuallyEq eq
  refine ⟨flat, ?_⟩
  rw [m.deriv, Function.comp_apply, hs, ds.deriv, flat, zero_mul, add_zero]
  have hf := base.ne'
  field_simp

/-! ## What is lost if the station labels have no propagation calibration?

Fix one list of clock readings exp(k x) at all real station labels x.
Choose any real parameter a. Each choice gives an increasing length
assignment L_a and a positive lapse Q_{k,a} on the occupied interval.
The unit of length at the base is fixed for the entire family.
-/

open Real

def lengthMap (a x : ℝ) : ℝ :=
  if a = 0 then x else (exp (a*x) - 1) / a

def profile (k a z : ℝ) : ℝ :=
  if a = 0 then exp (k*z) else exp ((k/a) * log (1+a*z))

theorem interval (a x : ℝ) : 1 + a * lengthMap a x = exp (a*x) := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [lengthMap, ite_eq_right ha, mul_div_cancel₀ _ ha]
    ring

theorem same_readings (k a x : ℝ) :
    profile k a (lengthMap a x) = exp (k*x) := by
  by_cases ha : a = 0
  · simp [profile, lengthMap, ha]
  · rw [profile, ite_eq_right ha, interval, log_exp]
    congr 1
    field_simp

theorem length_derivative (a x : ℝ) :
    HasDerivAt (lengthMap a) (exp (a*x)) x := by
  unfold lengthMap
  by_cases ha : a = 0
  · simpa [ha] using hasDerivAt_id' x
  · have d := ((((hasDerivAt_id' x).const_mul a).exp).sub_const 1).div_const a
    simpa [ha] using d

theorem lapse_derivative (k a z : ℝ) (hz : 0 < 1+a*z) :
    HasDerivAt (profile k a) (profile k a z * k / (1+a*z)) z := by
  unfold profile
  by_cases ha : a = 0
  · simpa [ha] using ((hasDerivAt_id' z).const_mul k).exp
  · have d := (((((hasDerivAt_id' z).const_mul a).const_add 1).log hz.ne').const_mul
        (k/a)).exp
    simp only [ite_eq_right ha]
    convert d using 1
    field_simp

theorem base_rate (k a : ℝ) : profile k a 0 = 1 := by
  simpa [lengthMap] using same_readings k a 0

theorem base_gradient (k a : ℝ) : HasDerivAt (profile k a) k 0 := by
  simpa only [base_rate, mul_zero, add_zero, one_mul, div_one] using
    lapse_derivative k a 0 (by simp)

theorem base_second (k a : ℝ) :
    HasDerivAt (deriv (profile k a)) (k * (k-a)) 0 := by
  have near : ∀ᶠ z : ℝ in 𝓝 0, 0 < 1+a*z :=
    (show ContinuousAt (fun z : ℝ => 1+a*z) 0 by fun_prop).eventually
      (lt_mem_nhds (by simp))
  have eq : deriv (profile k a) =ᶠ[𝓝 0] fun z => profile k a z * k / (1+a*z) :=
    near.mono fun z hz => (lapse_derivative k a z hz).deriv
  have denom := ((hasDerivAt_id' (0 : ℝ)).const_mul a).const_add 1
  have d := ((base_gradient k a).mul_const k).fun_div denom (by simp)
  apply HasDerivAt.congr_of_eventuallyEq _ eq
  simpa [base_rate, mul_sub] using d

/-- Every real normalized second derivative occurs with the same complete
rate readings, the same base gradient and the same base unit of length.
Distinct choices describe different proper separations on the fixed
stations, not a change of coordinates on a fixed physical metric. -/
theorem arbitrary_tide (k B : ℝ) (hk : k ≠ 0) :
    ∃ L Q : ℝ → ℝ, L 0 = 0 ∧ HasDerivAt L 1 0 ∧ StrictMono L ∧
      (∀ x, Q (L x) = exp (k*x)) ∧ Q 0 = 1 ∧
      HasDerivAt Q k 0 ∧ HasDerivAt (deriv Q) B 0 := by
  let a := k - B/k
  refine ⟨lengthMap a, profile k a, by simp [lengthMap],
    by simpa using length_derivative a 0, ?_, same_readings k a,
    base_rate k a, base_gradient k a, ?_⟩
  · exact strictMono_of_deriv_pos (fun x => by
      rw [(length_derivative a x).deriv]
      exact exp_pos _)
  · have h : k * (k - a) = B := by rw [show k-a = B/k by simp [a], mul_div_cancel₀ _ hk]
    rw [← h]
    exact base_second k a

/-- In units c=1 the echo law eliminates all but the a=k choice for
these particular exponential readings. The test only needs one nonzero
label where the local length derivative is measured. -/
theorem echo_selects {k a x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (lengthMap a) (exp (k*x)) x ↔ a = k := by
  constructor
  · intro h
    exact mul_right_cancel₀ hx (exp_injective ((length_derivative a x).unique h))
  · rintro rfl
    exact length_derivative _ _

end EchoTides
