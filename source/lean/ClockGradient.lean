import Unified
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# What fixes a relational clock gradient?

Local extension of the v0.5 sources. The joint comparison model does not
couple a clock to an accelerometer. Parts II and III introduce explicit
additional physical inputs. The last part distinguishes proper distance
and signed radar distance in a stationary comparison.

All rates below are clock rates relative to a base clock. Light sent
from the base to the upper clock has the reciprocal frequency ratio.
-/

namespace ClockGradient
noncomputable section
open Filter Real UnifiedStudy JointStudy ProtocolStudy TransportStudy

/-! ## I. Independence, even for the full joint comparison rule -/

def apparatus (k : ℝ) : Family := witness (fun _ => 2) k 0

def unitRate (W : Family) (i : ℝ) := clock (W i) 1

theorem admissible (k : ℝ) :
    Standards (apparatus k) ∧ Matches delta (apparatus k) ∧
    (∀ i, DimensionModels.Laws (protocol (apparatus k i))) ∧
    (∀ i, unitRate (apparatus k) i = exp (k*i)) := by
  obtain ⟨std, matches', _, level⟩ := realization (fun _ => 2) k 0
  refine ⟨std, matches', ?_, ?_⟩
  · intro i
    apply site_laws matches' std
    rw [level i]
    norm_num
  · intro i
    unfold unitRate apparatus clock
    rw [level i]
    simp [witness, origin, south]

/-- Every local normalized reading agrees, even for mixed trials. -/
theorem same_local (a b i : ℝ) (x : Trial) :
    (apparatus a i x - 2) / unitRate (apparatus a) i =
    (apparatus b i x - 2) / unitRate (apparatus b) i := by
  rw [(admissible a).2.2.2, (admissible b).2.2.2]
  simp only [apparatus, witness, add_sub_cancel_left]
  field_simp [Real.exp_ne_zero]

/-- Even after attaching the same external positive numbers g,c to both
models, the joint comparison law does not force the physical gradient. -/
theorem distinct_rates {g c h : ℝ} (hg : 0 < g) (hc : 0 < c) (hh : 0 < h) :
    apparatus (g/c^2) 0 = apparatus (2*g/c^2) 0 ∧
    unitRate (apparatus (g/c^2)) h < unitRate (apparatus (2*g/c^2)) h := by
  constructor
  · funext x
    simp [apparatus, witness]
  · rw [(admissible _).2.2.2, (admissible _).2.2.2, exp_lt_exp]
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by linarith) (by positivity)) hh

/-! ## II. Independent local energy test

Suppose a reversible cycle has established E (R(h)-1) = W(h), where
W is the extra lifting work on the excited state, referred to the base.
Transport of the transition energy with the clock rate is a physical
assumption, as is the rest-energy relation E = dm c². -/

theorem cycle_gradient {R W : ℝ → ℝ} {E k F : ℝ}
    (balance : ∀ h, W h = E * (R h - 1))
    (clockSlope : HasDerivAt R k 0) (workSlope : HasDerivAt W F 0) :
    F = E * k := by
  have e : W = fun h => E * (R h - 1) := funext balance
  rw [e] at workSlope
  exact workSlope.unique ((clockSlope.sub_const 1).const_mul E)

/-- Within this cycle, the coefficient is equivalent to universality of
the force on an increment of inertial mass, even for a single transition. -/
theorem weight_iff {E k F dm c g : ℝ} (hc : 0 < c) (hd : 0 < dm)
    (rest : E = dm * c^2) (cycle : F = E*k) :
    k = g/c^2 ↔ F = g * dm := by
  rw [cycle, rest, eq_div_iff (by positivity : c^2 ≠ 0)]
  constructor
  · intro h
    linear_combination dm * h
  · intro h
    apply mul_left_cancel₀ hd.ne'
    linear_combination h

/-! ## III. Two light channels and signed radar distance in 1+1 dimensions

For a reference with rapidity eta and constants c > 0, the positive
null-coordinate rates at the two radar times are exp(-eta(t-h/c)) and
exp(eta(t+h/c)). This is added Lorentz kinematics. No field equation
is used. A general clock rule C takes positive dimensionless rates to a positive
rate. Composition here concerns independent channel scale factors.
-/

structure Channels (C : ℝ → ℝ → ℝ) : Prop where
  pos : ∀ u v, 0 < u → 0 < v → 0 < C u v
  equal : ∀ u, 0 < u → C u u = u
  swap : ∀ u v, 0 < u → 0 < v → C u v = C v u
  compose : ∀ u v w z, 0 < u → 0 < v → 0 < w → 0 < z →
    C (u*w) (v*z) = C u v * C w z

theorem geometric_mean {C : ℝ → ℝ → ℝ} (p : Channels C)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : C u v = √(u*v) := by
  have e := p.compose u v v u hu hv hv hu
  rw [mul_comm v u, p.equal _ (mul_pos hu hv), ← p.swap u v hu hv, ← sq] at e
  rw [e, Real.sqrt_sq (p.pos u v hu hv).le]

theorem channel_example : Channels (fun u v => √(u*v)) := by
  constructor
  · intro u v hu hv
    exact Real.sqrt_pos.2 (mul_pos hu hv)
  · intro u hu
    exact (by rw [← sq, Real.sqrt_sq hu.le])
  · intro u v _ _
    rw [mul_comm]
  · intro u v w z hu hv _ _
    rw [show u*w*(v*z) = u*v*(w*z) by ring, Real.sqrt_mul (mul_pos hu hv).le]

def radar (η : ℝ → ℝ) (c t h : ℝ) :=
  exp ((η (t+h/c) - η (t-h/c))/2)

theorem echo_formula {C : ℝ → ℝ → ℝ} (p : Channels C)
    (η : ℝ → ℝ) (c t h : ℝ) :
    C (exp (-η (t-h/c))) (exp (η (t+h/c))) = radar η c t h := by
  rw [geometric_mean p (exp_pos _) (exp_pos _), ← exp_add, ← exp_half]
  unfold radar
  congr 1
  ring

/-- At the origin, the signed proper acceleration of the base is
g = c * eta'(t). It may vary with t. No stationarity is needed. -/
theorem local_gradient {η : ℝ → ℝ} {c g t : ℝ}
    (hc : 0 < c) (acc : HasDerivAt η (g/c) t) :
    HasDerivAt (radar η c t) (g/c^2) 0 := by
  have h : HasDerivAt (fun x : ℝ => x/c) (1/c) 0 := (hasDerivAt_id' 0).div_const c
  have hp : HasDerivAt η (g/c) (t+0/c) := by simpa using acc
  have hm : HasDerivAt η (g/c) (t-0/c) := by simpa using acc
  have rp := HasDerivAt.comp (h := fun y : ℝ => t+y/c) (h₂ := η) (0 : ℝ) hp (h.const_add t)
  have rm := HasDerivAt.comp (h := fun y : ℝ => t-y/c) (h₂ := η) (0 : ℝ) hm (h.const_sub t)
  have r := ((rp.sub rm).div_const 2).exp
  simp only [Pi.sub_apply, Function.comp_apply, zero_div, add_zero, sub_zero, sub_self, exp_zero, one_mul] at r
  rw [show (g / c * (1 / c) - g / c * -(1 / c)) / 2 = g / c ^ 2 by
    field_simp
    ring] at r
  exact r

def Steady (η : ℝ → ℝ) (c : ℝ) :=
  ∀ t u h, radar η c t h = radar η c u h

/-- Independence of the echo time at every fixed signed radar distance
forces affine rapidity. In particular no exponential clock is postulated. -/
theorem steady_iff {η : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (cont : Continuous η) :
    Steady η c ↔ ∃ a b : ℝ, ∀ t, η t = a*t + b := by
  constructor
  · intro steady
    apply ExcursionStudy.stationary_affine _ cont
    intro x y u
    have e := steady ((x+y)/2+u) ((x+y)/2) ((x-y)/2*c)
    unfold radar at e
    rw [mul_div_cancel_right₀ _ hc.ne',
        show (x+y)/2+u+(x-y)/2 = x+u by ring,
        show (x+y)/2+u-(x-y)/2 = y+u by ring,
        show (x+y)/2+(x-y)/2 = x by ring,
        show (x+y)/2-(x-y)/2 = y by ring] at e
    linarith only [Real.exp_injective e]
  · rintro ⟨a,b,l⟩ t u h
    simp only [radar,l]
    congr 1
    ring

/-- The measured acceleration at one epoch sets the slope everywhere
under the steady radar hypothesis. -/
theorem steady_prediction {η : ℝ → ℝ} {c g t₀ : ℝ} (hc : 0 < c)
    (cont : Continuous η) (steady : Steady η c) (acc : HasDerivAt η (g/c) t₀)
    (t h : ℝ) : radar η c t h = exp ((g/c^2)*h) := by
  obtain ⟨a,b,l⟩ := (steady_iff hc cont).mp steady
  have eq : η = fun x => a*x+b := funext l
  have s : HasDerivAt η a t₀ := by
    rw [eq]
    simpa using (((hasDerivAt_id' t₀).const_mul a).add_const b)
  have k := s.unique acc
  simp only [radar,l,k]
  congr 1
  field_simp
  ring

/-- At one fixed signed radar distance the observable can be constant
even for variable acceleration. What is constrained is an increment
over one round trip. -/
def steadyAt (η : ℝ → ℝ) (c h : ℝ) :=
  ∀ t u, radar η c t h = radar η c u h

def periods (f : ℝ → ℝ) : AddSubgroup ℝ where
  carrier := {d | ∀ t, f (t + d) = f t}
  zero_mem' := by intro t; simp
  add_mem' := by
    intro u v hu hv t
    rw [← add_assoc, hv, hu]
  neg_mem' := by
    intro u hu t
    simpa using (hu (t + -u)).symm

theorem increment_period {η : ℝ → ℝ} {c h : ℝ}
    (hs : steadyAt η c h) (s : ℝ) :
    2*h/c ∈ periods (fun x => η (x+s) - η x) := by
  intro t
  have e := Real.exp_injective (hs (t+s+h/c) (t+h/c))
  rw [show t+s+h/c+h/c = t+2*h/c+s by ring,
      show t+s+h/c-h/c = t+s by ring,
      show t+h/c+h/c = t+2*h/c by ring,
      show t+h/c-h/c = t by ring] at e
  dsimp only
  linarith only [e]

/-- Two exact, incommensurate, time-independent radar comparisons imply
the full stationary law. This requires all observation times and a
continuous rapidity. It is not a finite-precision inference. -/
theorem two_echoes {η : ℝ → ℝ} {c h j : ℝ} (hc : 0 < c)
    (cont : Continuous η) (irr : Irrational (h/j))
    (p : steadyAt η c h) (q : steadyAt η c j) : Steady η c := by
  have hi : Irrational ((2*h/c)/(2*j/c)) := by
    rwa [div_div_div_cancel_right₀ hc.ne', mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  have dense := dense_addSubgroupClosure_pair_iff.mpr hi
  apply (steady_iff hc cont).mpr
  apply ExcursionStudy.stationary_affine _ cont
  intro x y s
  let f := fun t => η (t+s) - η t
  have cf : Continuous f := (cont.comp (continuous_id.add continuous_const)).sub cont
  have small : AddSubgroup.closure ({2*h/c,2*j/c} : Set ℝ) ≤ periods f :=
    (AddSubgroup.closure_le _).mpr (Set.pair_subset_iff.mpr
      ⟨increment_period p s, increment_period q s⟩)
  have incl : (AddSubgroup.closure ({2*h/c,2*j/c} : Set ℝ) : Set ℝ) ⊆
      {t | f (y+t) = f y} := fun _ ht => small ht y
  have closed : IsClosed {t | f (y+t) = f y} :=
    isClosed_eq (cf.comp (continuous_const.add continuous_id)) continuous_const
  have e : f (y+(x-y)) = f y := closed.closure_subset (closure_mono incl (dense (x-y)))
  rw [show y+(x-y) = x by ring] at e
  unfold f at e
  linarith only [e]

/-- Synthesis for two comparisons, an independent accelerometer
measurement at one instant and no a priori choice of clock exponent. -/
theorem two_distance_prediction {η : ℝ → ℝ} {c g h j t₀ : ℝ}
    (hc : 0 < c) (cont : Continuous η) (irr : Irrational (h/j))
    (p : steadyAt η c h) (q : steadyAt η c j)
    (acc : HasDerivAt η (g/c) t₀) (t x : ℝ) :
    radar η c t x = exp ((g/c^2)*x) :=
  steady_prediction hc cont (two_echoes hc cont irr p q) acc t x

/-- A periodic perturbation of rapidity can be invisible at one
distance. The signed round-trip interval 2h/c is one of its periods. -/
theorem one_echo_blind {a c h : ℝ} {f : ℝ → ℝ}
    (repeatF : Function.Periodic f (2*h/c)) (t : ℝ) :
    radar (fun s => a*s + f s) c t h = exp (a*h/c) := by
  have e := repeatF (t-h/c)
  rw [show t-h/c + 2*h/c = t+h/c by ring] at e
  simp only [radar,e]
  congr 1
  ring

/-! ## IV. Static rate comparisons -/

/-- The radar and proper-distance laws describe the same accelerated
laboratory. The radar-distance formula is supplied by the null travel time. -/
theorem rindler {k z : ℝ} (hk : k ≠ 0) (domain : 0 < 1+k*z) :
    exp (k*(log (1+k*z)/k)) = 1+k*z := by
  rw [mul_div_cancel₀ _ hk, exp_log domain]

/-- Conversely, if the exponential is postulated in proper height z,
the base radar distance is D=(1-exp(-kz))/k in a static radial metric.
In terms of D this same model has the rational clock rate below. -/
theorem exponential_in_radar {k z : ℝ} (hk : k ≠ 0) :
    1 / (1 - k*((1 - exp (-(k*z)))/k)) = exp (k*z) := by
  rw [mul_div_cancel₀ _ hk, sub_sub_cancel, Real.exp_neg, one_div, inv_inv]

theorem proper_second_difference (k d : ℝ) :
    exp (k*(2*d)) - 2*exp (k*d) + 1 = (exp (k*d) - 1)^2 ∧
    (1+k*(2*d)) - 2*(1+k*d) + 1 = 0 := by
  rw [show k*(2*d)=k*d+k*d by ring, exp_add]
  constructor <;> ring

/-- Static lapse and its areal-radius parameter, with m = GM/c².
The Schwarzschild metric is an INPUT here. Along outward radial proper
length h it gives dr/dh = N. No weak-field expansion enters. -/
def lapse (m : ℝ) (r : ℝ → ℝ) (h : ℝ) := √(1 - 2*m/r h)

theorem schwarzschild_first {m h : ℝ} {r : ℝ → ℝ}
    (radius : 0 < r h) (outside : 0 < 1 - 2*m/r h)
    (radial : HasDerivAt r (lapse m r h) h) :
    HasDerivAt (lapse m r) (m / r h ^ 2) h := by
  have a := ((hasDerivAt_const h (2*m)).div radial radius.ne').const_sub 1
  have b := a.sqrt outside.ne'
  simp only [Pi.div_apply] at b
  have nz : √(1 - 2*m/r h) ≠ 0 := (Real.sqrt_pos.mpr outside).ne'
  unfold lapse at *
  convert b using 1
  generalize √(1 - 2*m/r h) = q at nz ⊢
  field_simp
  ring

/-- Only the exterior neighbourhood is required. The derivative of the
lapse with respect to proper length has a strictly negative derivative
for positive mass. -/
theorem schwarzschild_second {m h : ℝ} {r : ℝ → ℝ}
    (localExt : ∀ᶠ s in nhds h, 0 < r s ∧ 0 < 1 - 2*m/r s ∧
        HasDerivAt r (lapse m r s) s) :
    HasDerivAt (deriv (lapse m r)) (-2*m / r h ^ 3 * lapse m r h) h := by
  obtain ⟨radius, _, radial⟩ := localExt.self_of_nhds
  have d := (hasDerivAt_const h m).div (radial.fun_pow 2) (pow_ne_zero _ radius.ne')
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_mul, zero_sub] at d
  have e : deriv (lapse m r) =ᶠ[nhds h] (fun s => m/(r s)^2) := by
    filter_upwards [localExt] with s hs
    exact (schwarzschild_first hs.1 hs.2.1 hs.2.2).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ e
  convert d using 1
  field_simp

theorem exp_second (k h : ℝ) :
    HasDerivAt (deriv (fun s => exp (k*s))) (exp (k*h) * k^2) h := by
  have d (x : ℝ) : HasDerivAt (fun s => exp (k*s)) (exp (k*x)*k) x := by
    simpa using ((hasDerivAt_id' x).const_mul k).exp
  rw [show deriv (fun s => exp (k*s)) = fun s => exp (k*s)*k from
        funext (fun x => (d x).deriv), sq, ← mul_assoc]
  exact (d h).mul_const k

/-- The two positive profiles cannot have the same second derivative
even if a positive multiplicative normalization is allowed. -/
theorem opposite_signs {m R A N : ℝ} (hm : 0 < m) (hr : 0 < R)
    (ha : 0 < A) (hn : 0 < N) (k h : ℝ) :
    -2*m / R^3 * N < A * (exp (k*h) * k^2) := by
  have neg : -2*m / R^3 * N < 0 := by
    rw [neg_mul, neg_div, neg_mul]
    exact neg_neg_of_pos (by positivity)
  exact lt_of_lt_of_le neg (by positivity)

end
end ClockGradient
