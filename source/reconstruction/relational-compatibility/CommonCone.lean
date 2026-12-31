import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Collinear inertial comparisons in common units. Parity reversal supplies
the inverse, and successive changes of frame still have equal diagonal
coefficients. Neither clock calibration nor an invariant signal speed
is encoded in this assumption. A free segment action below is a scalar
under the actual transformations, with continuous additive rest values.
-/
noncomputable section
namespace CommonCone

/-- Linear map (t,x) ↦ (a t+b x, d t+e x). Parity flips both cross
coefficients. Only the diagonal entries of the inverse test are needed. -/
structure Boost where
  a : ℝ
  b : ℝ
  d : ℝ
  e : ℝ
  future : 0 < a
  oriented : 0 < e
  inverseT : a^2-b*d = 1
  inverseX : e^2-b*d = 1

variable (B : Boost)

def time (t x : ℝ) := B.a*t + B.b*x
def space (t x : ℝ) := B.d*t + B.e*x
def velocity := -B.d/B.a

theorem equal : B.e = B.a := by
  nlinarith [B.inverseT,B.inverseX,B.future,B.oriented]

theorem reciprocal (t x : ℝ) :
    time B (time B t x) (-space B t x) = t ∧
    -space B (time B t x) (-space B t x) = x := by
  unfold time space
  rw [equal]
  constructor
  · linear_combination t * B.inverseT
  · linear_combination x * B.inverseT

theorem rest (t : ℝ) : space B t (velocity B*t) = 0 := by
  have pos := B.future
  rw [space,equal,velocity]
  field_simp
  ring

/-- Only one compositional requirement is used. It is necessary if
the composite belongs to the same reciprocal class. -/
def compatible (D : Boost) :=
  B.a*D.a + B.b*D.d = B.d*D.b + B.e*D.e

def shares (K : ℝ) := B.b = K*B.d

theorem composition (D : Boost) :
    compatible B D ↔ B.b*D.d = B.d*D.b := by
  rw [compatible,equal,equal D,add_comm (B.d*D.b),add_right_inj]

theorem common {ι : Type*} (F : ι → Boost) (i : ι) (moving : (F i).d ≠ 0) :
    (∀ j, compatible (F i) (F j)) ↔ ∃! K : ℝ, ∀ j, shares (F j) K := by
  constructor
  · intro h
    refine ⟨(F i).b/(F i).d,?_,?_⟩
    · intro j
      rw [shares,div_mul_eq_mul_div,eq_div_iff moving,mul_comm]
      exact ((composition _ _).mp (h j)).symm
    · intro k hk
      exact (eq_div_iff moving).mpr (hk i).symm
  · rintro ⟨K,h,_⟩ j
    rw [composition,h i,h j]
    ring

variable {K c : ℝ}

theorem normalization (h : shares B K) :
    B.a^2 * (1-K*(velocity B)^2) = 1 := by
  have pos := B.future
  have e := B.inverseT
  rw [h] at e
  rw [velocity]
  field_simp
  linarith

theorem admissible (h : shares B K) : 0 < 1-K*(velocity B)^2 :=
  pos_of_mul_pos_right (by rw [normalization B h]; norm_num) (sq_nonneg B.a)

theorem gamma (h : shares B K) : B.a = 1 / Real.sqrt (1-K*(velocity B)^2) := by
  have p := admissible B h
  have g := B.future
  rw [eq_div_iff (by positivity)]
  have e : (B.a * Real.sqrt (1-K*(velocity B)^2))^2 = 1 := by
    rw [mul_pow,Real.sq_sqrt p.le,normalization B h]
  nlinarith [show 0 < B.a * Real.sqrt (1-K*(velocity B)^2) by positivity]

def preserves (s : ℝ) := space B 1 s = s*time B 1 s

theorem signal (h : shares B K) (moving : B.d ≠ 0) :
    preserves B c ↔ K*c^2 = 1 := by
  rw [preserves,space,time,h,equal]
  constructor
  · intro e
    apply mul_right_cancel₀ moving
    linear_combination -e
  · intro e
    linear_combination -B.d * e

theorem finite_speed (h : shares B K) (moving : B.d ≠ 0) (hc : 0 < c)
    (light : preserves B c) :
    K = 1/c^2 ∧ (velocity B)^2 < c^2 ∧ preserves B (-c) := by
  have e := (signal B h moving).mp light
  have k := (eq_div_iff (by positivity : c^2 ≠ 0)).mpr e
  refine ⟨k,?_,(signal B h moving).mpr (by rw [neg_sq,e])⟩
  have g := admissible B h
  rw [k] at g
  field_simp at g
  linarith

theorem unique_speed (h : shares B K) (moving : B.d ≠ 0)
    {s : ℝ} (hc : 0 < c) (hs : 0 < s) (x : preserves B c) (y : preserves B s) :
    c = s := by
  have e := (finite_speed B h moving hc x).1.symm.trans (finite_speed B h moving hs y).1
  have d : s^2 = c^2 := by simpa using
    (div_eq_div_iff (by positivity : c^2 ≠ 0) (by positivity : s^2 ≠ 0)).mp e
  nlinarith

theorem galilean (h : shares B 0) (t x : ℝ) :
    time B t x = t ∧ space B t x = x - velocity B*t := by
  have a : B.a = 1 := by simpa using gamma B h
  unfold shares at h
  simp [time,space,velocity,h,equal,a,add_comm]

theorem interval (h : shares B K) (t x : ℝ) :
    (time B t x)^2 - K*(space B t x)^2 = t^2-K*x^2 := by
  have e := B.inverseT
  rw [h] at e
  rw [time,space,h,equal]
  linear_combination (t^2-K*x^2) * e

/-- All positive choices of finite invariant speed, as well as K=0,
have reciprocal examples. The positive branch fixes the boost gain. -/
def canonical (K v : ℝ) (hv : 0 < 1-K*v^2) : Boost := by
  let a := 1/Real.sqrt (1-K*v^2)
  have p : 0 < a := by unfold a; positivity
  have e : a^2 - K * (-a*v) * (-a*v) = 1 := by
    calc
      _ = a^2 * (1-K*v^2) := by ring
      _ = 1 := by
        unfold a
        rw [div_pow, Real.sq_sqrt hv.le,div_mul_cancel₀ _ hv.ne',one_pow]
  exact ⟨a,K*(-a*v),-a*v,a,p,p,e,e⟩

theorem realize {v : ℝ} (hv : 0 < 1-K*v^2) :
    shares (canonical K v hv) K ∧ velocity (canonical K v hv) = v := by
  refine ⟨rfl,?_⟩
  have p := (canonical K v hv).future
  rw [velocity,div_eq_iff p.ne']
  change -(- (canonical K v hv).a*v) = _
  ring

theorem family {v u : ℝ} (hv : 0 < 1-K*v^2) (hu : 0 < 1-K*u^2) :
    compatible (canonical K v hv) (canonical K u hu) := by
  rw [composition,(realize hv).1,(realize hu).1]
  ring

/-- A negative K is excluded if every locally admissible speed occurs
and two successive boosts at that speed preserve a future time axis.
This global coverage condition is separate from local reciprocity. -/
theorem nonnegative
    (future : ∀ v, ∀ h : 0 < 1-K*v^2,
      let D := canonical K v h
      0 < time D (time D 1 0) (space D 1 0)) : 0 ≤ K := by
  by_contra! h
  let v := Real.sqrt (-1/K)
  have s : v^2 = -1/K := Real.sq_sqrt (div_pos_of_neg_of_neg (by norm_num) h).le
  have zero : 1+K*v^2 = 0 := by rw [s,mul_div_cancel₀ _ h.ne]; norm_num
  have pos : 0 < 1-K*v^2 := by linarith
  let D := canonical K v pos
  have r : 0 < time D (time D 1 0) (space D 1 0) := future v pos
  have e : D.d = -D.a*v := rfl
  have b : D.b = K*D.d := rfl
  rw [time,time,space,b,e] at r
  have id : D.a * (D.a * 1 + K * (-D.a*v) * 0) +
      K * (-D.a*v) * (-D.a*v*1 + D.e*0) = D.a^2*(1+K*v^2) := by ring
  rw [id,zero,mul_zero] at r
  exact lt_irrefl _ r

/-- Future timelike increments in this collinear comparison. -/
def futurePair (K t x : ℝ) := 0 < t ∧ 0 < t^2-K*x^2

theorem future_invariant (h : shares B K) (hk : 0 ≤ K) {t x : ℝ} (p : futurePair K t x) :
    futurePair K (time B t x) (space B t x) := by
  refine ⟨?_,by rw [interval B h]; exact p.2⟩
  have ht := p.1
  have inc : 0 < t - K*velocity B*x := by
    have e : 0 < t^2 - (K*velocity B*x)^2 := by
      have z := mul_nonneg (admissible B h).le (mul_nonneg hk (sq_nonneg x))
      linear_combination p.2 + z
    nlinarith
  have ident : time B t x = B.a * (t - K*velocity B*x) := by
    have p0 := B.future
    rw [time,h,velocity]
    field_simp
    ring
  exact ident.symm ▸ mul_pos B.future inc

/-- Scalar segment functionals. Rest increments extend additively to
signed time. A scalar is required only on the future timelike cone.
Invariance is exact and excludes arbitrary endpoint terms. -/
structure Scalar (K : ℝ) (S : ℝ → ℝ → ℝ) : Prop where
  split : ∀ t u, S (t+u) 0 = S t 0 + S u 0
  regular : Continuous (fun t => S t 0)
  invariant : ∀ D, shares D K → ∀ t x, futurePair K t x →
    S (time D t x) (space D t x) = S t x

variable {S : ℝ → ℝ → ℝ}

theorem rest_scale (s : Scalar K S) (t : ℝ) : S t 0 = S 1 0 * t := by
  have z : S 0 0 = 0 := by
    have e := s.split 0 0
    rw [zero_add] at e
    linarith
  let g : ℝ →+ ℝ := ⟨⟨fun u => S u 0,z⟩,s.split⟩
  have e : S (t*1) 0 = t*S 1 0 := map_real_smul g s.regular t 1
  rwa [mul_one,mul_comm] at e

/-- Bringing the segment to rest fixes its weight up to one scale.
The scalar may be a clock reading or a free-particle action. -/
theorem classify (s : Scalar K S) (hk : 0 ≤ K) {t x : ℝ} (p : futurePair K t x) :
    S t x = S 1 0 * Real.sqrt (t^2-K*x^2) := by
  have ht := p.1
  have hv : 0 < 1-K*(x/t)^2 := by
    field_simp
    linarith [p.2]
  let D := canonical K (x/t) hv
  have h : shares D K := (realize hv).1
  have zero := rest D t
  rw [show velocity D = x/t from (realize hv).2,div_mul_cancel₀ _ ht.ne'] at zero
  have pos := (future_invariant D h hk p).1
  have e := interval D h t x
  rw [zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at e
  rw [← s.invariant D h t x p,zero,rest_scale s,← e,Real.sqrt_sq pos.le]

/-- Every normalization is realized. The negative-time rest extension
is fixed for signed additivity only. -/
def weight (K c t x : ℝ) :=
  if t < 0 then -c * Real.sqrt (t^2-K*x^2) else c * Real.sqrt (t^2-K*x^2)

theorem weight_rest (K c t : ℝ) : weight K c t 0 = c*t := by
  simp only [weight,Real.sqrt_sq_eq_abs,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero]
  split
  · rename_i h; rw [abs_of_neg h]; ring
  · rename_i h; rw [abs_of_nonneg (not_lt.mp h)]

theorem arbitrary (hk : 0 ≤ K) (c : ℝ) : Scalar K (weight K c) ∧ weight K c 1 0 = c := by
  refine ⟨⟨?_,?_,?_⟩,by rw [weight_rest,mul_one]⟩
  · intro t u
    rw [weight_rest,weight_rest,weight_rest,mul_add]
  · simp_rw [weight_rest]
    exact continuous_const.mul continuous_id
  · intro D h t x p
    have f := (future_invariant D h hk p).1
    rw [weight,ite_eq_right (not_lt.mpr f.le),weight,ite_eq_right (not_lt.mpr p.1.le),interval D h]

theorem clock_action {C : ℝ → ℝ → ℝ} (clock : Scalar K C) (unit : C 1 0 = 1)
    (action : Scalar K S) (hk : 0 ≤ K) {t x : ℝ} (p : futurePair K t x) :
    C t x = Real.sqrt (t^2-K*x^2) ∧ S t x = S 1 0 * C t x := by
  rw [classify clock hk p,unit,one_mul,classify action hk p]
  exact ⟨rfl,rfl⟩

/-- Unit-coordinate-time Lagrangian v ↦ S(1,v). Momentum is its
derivative and energy its Legendre transform on the admissible domain. -/
def momentum (S : ℝ → ℝ → ℝ) (v : ℝ) := deriv (S 1) v
def energy (S : ℝ → ℝ → ℝ) (v : ℝ) := v * momentum S v - S 1 v
def restEnergy (S : ℝ → ℝ → ℝ) := -S 1 0
def inertia (S : ℝ → ℝ → ℝ) := deriv (momentum S) 0

variable {v : ℝ}

theorem domain (hv : 0 < 1-K*v^2) :
    ∀ᶠ u in nhds v, 0 < 1-K*u^2 :=
  (show ContinuousAt (fun u : ℝ => 1-K*u^2) v from
    continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))).eventually
      (lt_mem_nhds hv)

theorem lagrangian (s : Scalar K S) (hk : 0 ≤ K) (hv : 0 < 1-K*v^2) :
    S 1 v = -restEnergy S * Real.sqrt (1-K*v^2) := by
  have p : futurePair K 1 v := ⟨one_pos,by simpa using hv⟩
  rw [classify s hk p,one_pow,restEnergy,neg_neg]

theorem canonical_momentum (s : Scalar K S) (hk : 0 ≤ K) (hv : 0 < 1-K*v^2) :
    HasDerivAt (S 1) (restEnergy S*K*v / Real.sqrt (1-K*v^2)) v := by
  have d := ((((hasDerivAt_id' v).fun_pow 2).const_mul K).const_sub 1).sqrt hv.ne'
  apply HasDerivAt.congr_of_eventuallyEq _ ((domain hv).mono fun _ e => lagrangian s hk e)
  apply (d.const_mul (-restEnergy S)).congr_deriv
  norm_num
  ring

theorem charges (s : Scalar K S) (hk : 0 ≤ K) (hv : 0 < 1-K*v^2) :
    energy S v = restEnergy S / Real.sqrt (1-K*v^2) ∧
    momentum S v = K * energy S v * v := by
  have e : energy S v = restEnergy S / Real.sqrt (1-K*v^2) := by
    rw [energy,momentum,(canonical_momentum s hk hv).deriv,lagrangian s hk hv]
    have pos := Real.sqrt_pos.mpr hv
    field_simp
    rw [mul_comm (v^2) K, Real.sq_sqrt hv.le]
    ring
  refine ⟨e,?_⟩
  rw [e,momentum,(canonical_momentum s hk hv).deriv]
  ring

theorem mass_response (s : Scalar K S) (hk : 0 ≤ K) :
    inertia S = restEnergy S*K := by
  have hv : 0 < 1-K*(0:ℝ)^2 := by norm_num
  have d := ((((hasDerivAt_id' (0:ℝ)).fun_pow 2).const_mul K).const_sub 1).sqrt hv.ne'
  have e : HasDerivAt (momentum S) (restEnergy S*K) 0 := by
    have regular : momentum S =ᶠ[nhds (0:ℝ)]
        (fun u => restEnergy S*K*u / Real.sqrt (1-K*u^2)) :=
      (domain hv).mono fun _ h => (canonical_momentum s hk h).deriv
    apply HasDerivAt.congr_of_eventuallyEq _ regular
    apply (((hasDerivAt_id' (0:ℝ)).const_mul (restEnergy S*K)).fun_div d
      (Real.sqrt_pos.mpr hv).ne').congr_deriv
    norm_num
  exact e.deriv

/-- The measured speed and the resting momentum response determine
the rest-energy scale, conditional on exact scalar invariance. -/
theorem mass_shell (s : Scalar K S) (h : shares B K) (moving : B.d ≠ 0)
    (hc : 0 < c) (light : preserves B c) (hv : 0 < 1-K*v^2) :
    restEnergy S = inertia S*c^2 ∧
    (energy S v)^2 - c^2*(momentum S v)^2 = (restEnergy S)^2 := by
  have sig := (signal B h moving).mp light
  have hk : 0 ≤ K := by rw [(finite_speed B h moving hc light).1]; positivity
  obtain ⟨e,p⟩ := charges s hk hv
  constructor
  · rw [mass_response s hk,mul_assoc,sig,mul_one]
  · calc
      _ = (energy S v)^2 * (1-K*v^2) := by
        rw [p]
        linear_combination -K*(energy S v)^2*v^2 * sig
      _ = _ := by
        rw [e,div_pow,Real.sq_sqrt hv.le,div_mul_cancel₀ _ hv.ne']

/-- The reciprocal examples are closed under composition, including the
positivity required for a future-directed time coordinate. -/
theorem closure (D : Boost) (h : shares B K) (j : shares D K) (hk : 0 ≤ K) :
    ∃ F : Boost, shares F K ∧
      (∀ t x, time F t x = time B (time D t x) (space D t x)) ∧
      (∀ t x, space F t x = space B (time D t x) (space D t x)) ∧
      velocity F = (velocity B + velocity D)/(1 + K*velocity B*velocity D) := by
  let a := B.a*D.a + K*B.d*D.d
  let d := B.d*D.a + B.a*D.d
  have pos : 0 < a := by
    have one : futurePair K 1 0 := ⟨one_pos,by norm_num⟩
    have z := (future_invariant B h hk (future_invariant D j hk one)).1
    simpa [time,space,a,show B.b = K*B.d from h] using z
  have det : a^2-K*d*d = 1 := by
    have x := B.inverseT
    have y := D.inverseT
    rw [h] at x
    rw [j] at y
    unfold a d
    linear_combination (D.a^2 - K*D.d*D.d) * x + y
  let F : Boost := ⟨a,K*d,d,a,pos,pos,det,det⟩
  refine ⟨F,rfl,?_,?_,?_⟩
  · intro t x
    simp only [time,space,F,a,d,show B.b = K*B.d from h,show D.b = K*D.d from j,equal D]
    ring
  · intro t x
    simp only [time,space,F,a,d,show D.b = K*D.d from j,equal D,equal B]
    ring
  · have pb := B.future
    have pd := D.future
    have den : 1 + K*velocity B*velocity D = a/(B.a*D.a) := by
      unfold a velocity
      field_simp
    rw [den]
    change -d/a = _
    rw [velocity,velocity]
    field_simp
    unfold d
    ring

/-- The same one-axis result applies in any real normed spatial model
if each straight segment is represented by its radial restriction.
Spatial isotropy enters through this condition. -/
theorem radial {V : Type*} [NormedAddCommGroup V] (L : ℝ → V → ℝ)
    (iso : ∀ t x, L t x = S t ‖x‖) (s : Scalar K S) (hk : 0 ≤ K)
    {t : ℝ} {x : V} (ht : 0 < t) (hx : K*‖x‖^2 < t^2) :
    L t x = L 1 0 * Real.sqrt (t^2-K*‖x‖^2) := by
  rw [iso,iso,norm_zero,classify s hk (show futurePair K t ‖x‖ from ⟨ht,sub_pos.mpr hx⟩)]

/-- A time boundary term adds b times the difference of endpoint times.
It shifts the energy zero but leaves the momentum and inertia unchanged.
A free scalar action and an action class modulo endpoints therefore
carry different information. -/
def shifted (S : ℝ → ℝ → ℝ) (b t x : ℝ) := S t x + b*t

theorem boundary (b : ℝ) (t u r : ℝ) :
    b*(u-t) + b*(r-u) = b*(r-t) := by ring

theorem shift_momentum (S : ℝ → ℝ → ℝ) (b : ℝ) :
    momentum (shifted S b) = momentum S := by
  funext u
  change deriv (fun v => S 1 v+b*1) u = deriv (S 1) u
  rw [deriv_add_const]

theorem obstruction (s : Scalar K S) (hk : 0 ≤ K) (b : ℝ) (hb : b ≠ 0) :
    inertia (shifted S b) = inertia S ∧ restEnergy (shifted S b) = restEnergy S - b ∧
    (0 < K → ¬Scalar K (shifted S b)) := by
  have e : inertia (shifted S b) = inertia S := by rw [inertia,shift_momentum]; rfl
  have r : restEnergy (shifted S b) = restEnergy S - b := by
    simp [restEnergy,shifted]; ring
  refine ⟨e,r,?_⟩
  intro pos bad
  rw [mass_response bad hk,r,mass_response s hk] at e
  exact (mul_ne_zero hb pos.ne') (by linarith)


/-- A single matched timelike trajectory suffices for its segment
weight. D is the moving comparison on which the invariant signal
is seen. B need only be compatible with D. Here no coverage of
all inertial velocities is required. -/
theorem one_trajectory (D : Boost) (moving : D.d ≠ 0)
    (link : compatible D B) (hc : 0 < c) (light : preserves D c)
    (split : ∀ t u, S (t+u) 0 = S t 0 + S u 0)
    (regular : Continuous (fun t => S t 0))
    {t : ℝ} (ht : 0 < t)
    (scalar : S (time B t (velocity B*t)) (space B t (velocity B*t)) = S t (velocity B*t)) :
    (velocity B)^2 < c^2 ∧
    S t (velocity B*t) = S 1 0 * t * Real.sqrt (1 - (velocity B)^2/c^2) := by
  let k := 1/c^2
  have dk : shares D k := by
    have e := (finite_speed D (K := D.b/D.d)
      (div_mul_cancel₀ _ moving).symm moving hc light).1
    exact (div_eq_iff moving).mp e
  have bk : shares B k := by
    apply mul_left_cancel₀ moving
    rw [← (composition D B).mp link,dk]
    ring
  have pos := admissible B bk
  have small : (velocity B)^2 < c^2 := by
    unfold k at pos
    field_simp at pos
    linarith
  have zero : S 0 0 = 0 := by
    have e := split 0 0
    rw [zero_add] at e
    linarith
  let g : ℝ →+ ℝ := ⟨⟨fun u => S u 0,zero⟩,split⟩
  have scale (u : ℝ) : S u 0 = S 1 0*u := by
    have e : S (u*1) 0 = u*S 1 0 := map_real_smul g regular u 1
    rwa [mul_one,mul_comm] at e
  have hk : 0 ≤ k := by unfold k; positivity
  have p : futurePair k t (velocity B*t) := by
    refine ⟨ht,?_⟩
    rw [mul_pow,← mul_assoc,← one_sub_mul]
    exact mul_pos pos (by positivity)
  have f := (future_invariant B bk hk p).1
  have e := interval B bk t (velocity B*t)
  rw [rest,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,mul_pow,← mul_assoc,
      ← one_sub_mul] at e
  have r := congrArg Real.sqrt e
  rw [Real.sqrt_sq f.le,Real.sqrt_mul pos.le,Real.sqrt_sq ht.le] at r
  refine ⟨small,?_⟩
  rw [← scalar,rest,scale,r]
  unfold k
  rw [one_div,inv_mul_eq_div]
  ring

end CommonCone
