import Modelos
import ActionCore
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Operational balance and an inverse canonical problem

The reference and event rules are exactly `DimensionModels.Laws` in v0.10.
Two position readings and a clock reading advance at fixed momenta (x,y,e).
We ask whether their recorded displacements are stationary for a canonical
segment P·ΔQ − h H(P), allowing a positive change of parameter at each P.
Only the specified coordinates and family of actions are tested. Alternative
symplectic forms, auxiliary variables and other actions are outside the test.
-/

noncomputable section
namespace ActionObstruction
open DimensionModels

abbrev Scalar := ℝ → ℝ → ℝ → ℝ

structure State where
  q : ℝ
  r : ℝ
  clock : ℝ
  x : ℝ
  y : ℝ
  e : ℝ

/-- The state increment is measured against a change of the clock record. -/
def advance (b c : ℝ) (s : State) (d : ℝ) : State :=
  {s with q := s.q + d * (s.x + b * s.y), r := s.r + d * (s.y + c * s.x),
          clock := s.clock + d}

theorem compose (b c : ℝ) (s : State) (d f : ℝ) :
    advance b c (advance b c s d) f = advance b c s (d + f) := by
  simp only [advance, State.mk.injEq]
  exact ⟨by ring, by ring, by ring, trivial, trivial, trivial⟩

def primitive (b x y e : ℝ) : ℝ := e + x*x/2 + y*y/2 + b*x*y

/-- A positive, nonconstant conserved quantity, fixed independently of c. -/
def budget (b x y e : ℝ) : ℝ := Real.exp (primitive b x y e)

def observed (b c : ℝ) (s t : State) : Prop :=
  ∃ d : ℝ, 0 < d ∧ t = advance b c s d

def account (b c : ℝ) : Account State where
  step s t := ∃ d : ℝ, t = advance b c s d
  energy s := budget b s.x s.y s.e
  source s := budget b s.x s.y s.e / 2
  observer s := budget b s.x s.y s.e / 2
  memory s := s.clock
  detected := observed b c
  tick := observed b c

theorem laws (b c : ℝ) : Laws (account b c) := by
  constructor
  · rintro s _ ⟨d,hd,rfl⟩
    exact ⟨⟨d,rfl⟩,rfl,ne_of_lt (lt_add_of_pos_right _ hd)⟩
  · exact fun _ => Real.exp_pos _
  · intro s
    have h := (half_pos (Real.exp_pos (primitive b s.x s.y s.e))).le
    exact ⟨h,h,add_halves _⟩
  · rintro s _ ⟨d,rfl⟩
    rfl
  · exact fun _ _ h => h

theorem live (b c : ℝ) (s : State) :
    (account b c).tick s (advance b c s 1) ∧
    (account b c).energy s < (account b c).energy {s with e := s.e + 1} := by
  refine ⟨⟨1,one_pos,rfl⟩,Real.exp_lt_exp.mpr ?_⟩
  simp only [primitive]
  linarith

/-- Test the stationary action at fixed endpoints. The full displacement
is h λ(P) (x+b y, y+c x, 1). The three momenta vary along any curve
differentiable at t. The perturbation is ε and h labels the signed step. -/
def Segments (b c : ℝ) (H rate : Scalar) : Prop :=
  ∀ (x y e : ℝ → ℝ) (t u v w : ℝ),
    HasDerivAt x u t → HasDerivAt y v t → HasDerivAt e w t →
    ActionCore.Stationary (fun h ε : ℝ =>
      h * (rate (x t) (y t) (e t) * ((x t + b*y t) * x (t+ε) +
        (y t + c*x t) * y (t+ε) + e (t+ε)) - H (x (t+ε)) (y (t+ε)) (e (t+ε))))

def Gradient (b c : ℝ) (H rate : Scalar) : Prop :=
  ∀ (x y e : ℝ → ℝ) (t u v w : ℝ),
    HasDerivAt x u t → HasDerivAt y v t → HasDerivAt e w t →
    HasDerivAt (fun s => H (x s) (y s) (e s))
      (rate (x t) (y t) (e t) * ((x t + b*y t)*u + (y t + c*x t)*v + w)) t

theorem variation (b c : ℝ) (H rate : Scalar) :
    Segments b c H rate ↔ Gradient b c H rate := by
  have work (x y e : ℝ → ℝ) (t u v w : ℝ)
      (hx : HasDerivAt x u t) (hy : HasDerivAt y v t) (he : HasDerivAt e w t) :=
    (((hx.const_mul (x t + b*y t)).add (hy.const_mul (y t + c*x t))).add he).const_mul
      (rate (x t) (y t) (e t))
  constructor
  · intro h x y e t u v w hx hy he
    have z := (h x y e t u v w hx hy he 1).comp_of_eq t
      ((hasDerivAt_id' t).sub_const t) (by simp)
    simp only [Function.comp_def, one_mul, add_sub_cancel, zero_mul] at z
    have q := (work x y e t u v w hx hy he).sub z
    simpa only [Pi.add_def,Pi.sub_def,sub_sub_cancel,sub_zero] using q
  · intro g x y e t u v w hx hy he h
    have z := (work x y e t u v w hx hy he).sub (g x y e t u v w hx hy he)
    have q := z.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_add t) (by simp)
    simpa only [sub_self,zero_mul,mul_zero,Pi.add_apply,Pi.sub_apply,Function.comp_def] using q.const_mul h

variable {b c : ℝ} {H rate : Scalar}

/-- A horizontal lift along the first axis, holding the action generator fixed. -/
theorem flatten (g : Gradient b c H rate) (x y e : ℝ) :
    H x y e = H 0 y (e + x*x/2 + b*x*y) := by
  let z := e + x*x/2 + b*x*y
  let E := fun t => z - t*t/2 - b*t*y
  have flat (t : ℝ) : HasDerivAt (fun u => H u y (E u)) 0 t := by
    have d := hasDerivAt_id' t
    have de := ((hasDerivAt_const t z).sub ((d.mul d).div_const 2)).sub
      ((d.const_mul b).mul_const y)
    convert g _ _ _ _ _ _ _ d (hasDerivAt_const t y) de using 1
    ring
  have h := is_const_of_deriv_eq_zero (fun t => (flat t).differentiableAt)
    (fun t => (flat t).deriv) x 0
  have ex : E x = e := by unfold E z; ring
  have ez : E 0 = z := by simp [E]
  rw [ex,ez] at h
  exact h

theorem swap (g : Gradient b c H rate) :
    Gradient c b (fun x y e => H y x e) (fun x y e => rate y x e) := by
  intro x y e t u v w hx hy he
  convert g _ _ _ _ _ _ _ hy hx he using 1
  ring

/-- Eliminate both momenta in one order. Reversing the order will change
the coefficient b to c. No assumption of continuous second derivatives. -/
theorem factor (g : Gradient b c H rate) (x y e : ℝ) :
    H x y e = H 0 0 (primitive b x y e) := by
  rw [flatten g x y e]
  have h := flatten (swap g) y 0 (e + x*x/2 + b*x*y)
  unfold primitive
  convert h using 2
  ring

theorem clock_slope (g : Gradient b c H rate) (x y e : ℝ) :
    HasDerivAt (H x y) (rate x y e) e := by
  simpa using g _ _ _ _ _ _ _ (hasDerivAt_const e x) (hasDerivAt_const e y) (hasDerivAt_id' e)

/-- Going around both sides of a momentum rectangle gives the same H.
Its nonzero clock derivative forces the two cross coefficients to agree. -/
theorem reciprocity (g : Gradient b c H rate) (hr : rate 0 0 0 ≠ 0) : b = c := by
  have loop (t : ℝ) : H 0 0 (t*b) = H 0 0 (t*c) := by
    let e := -(t*t/2 + 1/2)
    have h := (factor g t 1 e).symm.trans (factor (swap g) 1 t e)
    unfold primitive at h
    convert h using 2 <;> unfold e <;> ring
  have d (k : ℝ) := (clock_slope g 0 0 0).comp_of_eq 0
    ((hasDerivAt_id' (0:ℝ)).mul_const k) (by simp)
  have f : (H 0 0 ∘ fun t => t*b) = (H 0 0 ∘ fun t => t*c) := funext loop
  have db := d b
  rw [f] at db
  simpa only [one_mul] using mul_left_cancel₀ hr (db.unique (d c))

theorem primitive_slope {x y e : ℝ → ℝ} {t u v w : ℝ}
    (b : ℝ) (hx : HasDerivAt x u t) (hy : HasDerivAt y v t) (he : HasDerivAt e w t) :
    HasDerivAt (fun s => primitive b (x s) (y s) (e s))
      ((x t + b*y t)*u + (y t + b*x t)*v + w) t := by
  convert ((he.add ((hx.mul hx).div_const 2)).add ((hy.mul hy).div_const 2)).add
    ((hx.const_mul b).mul hy) using 1
  · rfl
  · ring

/-- The entire remaining freedom is a scalar regraduation, with the
clock rate changing by its derivative. -/
theorem classify (hr : rate 0 0 0 ≠ 0) :
    Segments b c H rate ↔ b = c ∧
      ∃ f f' : ℝ → ℝ, (∀ z, HasDerivAt f (f' z) z) ∧
        (∀ x y e, H x y e = f (primitive b x y e)) ∧
        (∀ x y e, rate x y e = f' (primitive b x y e)) := by
  rw [variation]
  constructor
  · intro g
    refine ⟨reciprocity g hr, H 0 0, rate 0 0, clock_slope g 0 0, factor g, ?_⟩
    intro x y e
    have d : HasDerivAt (primitive b x y) 1 e :=
      (((hasDerivAt_id' e).add_const (x*x/2)).add_const (y*y/2)).add_const (b*x*y)
    have k := (clock_slope g 0 0 _).comp e d
    have h : H 0 0 ∘ primitive b x y = H x y := funext fun z => (factor g x y z).symm
    rw [h,mul_one] at k
    exact (clock_slope g x y e).unique k
  · rintro ⟨rfl,f,f',df,h,r⟩ x y e t u v w hx hy he
    simp only [h,r]
    exact (df _).comp t (primitive_slope b hx hy he)

theorem reciprocal_budget (b : ℝ) : Segments b b (budget b) (budget b) := by
  rw [variation]
  intro x y e t u v w hx hy he
  exact (primitive_slope b hx hy he).exp

/-! ## Finite actions with freely varied interior vertices -/

structure Probe (x : ℝ) where
  f : ℝ → ℝ
  slope : ℝ
  atZero : f 0 = x
  diff : HasDerivAt f slope 0

def frozen : Probe 0 := ⟨fun _ => 0,0,rfl,hasDerivAt_const _ _⟩

def probeAt {f : ℝ → ℝ} {a t : ℝ} (h : HasDerivAt f a t) : Probe (f t) where
  f := fun ε => f (t + ε)
  slope := a
  atZero := by simp
  diff := by simpa only [Function.comp_def,mul_one] using
    h.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_add t) (by simp)

structure Offset where
  q : Probe 0
  r : Probe 0
  clock : Probe 0

def fixed : Offset := ⟨frozen,frozen,frozen⟩

structure Leg (x y e : ℝ) where
  h : ℝ
  px : Probe x
  py : Probe y
  pe : Probe e

variable {x y e : ℝ}

def displacement (p : Leg x y e) (u : Offset) (ε : ℝ) : ℝ :=
  p.px.f ε * u.q.f ε + p.py.f ε * u.r.f ε + p.pe.f ε * u.clock.f ε

def boundary (x y e : ℝ) (u : Offset) : ℝ :=
  x * u.q.slope + y * u.r.slope + e * u.clock.slope

theorem boundary_slope (p : Leg x y e) (u : Offset) :
    HasDerivAt (displacement p u) (boundary x y e u) 0 := by
  unfold displacement
  simpa only [boundary,Probe.atZero,mul_zero,zero_add] using
    ((p.px.diff.fun_mul u.q.diff).fun_add (p.py.diff.fun_mul u.r.diff)).fun_add
      (p.pe.diff.fun_mul u.clock.diff)

/-- Vary the momenta and displace the two vertices independently.
The displacement terms add P(ε)·(δQ_right(ε) − δQ_left(ε)). -/
def legAction (b c : ℝ) (H rate : Scalar) (p : Leg x y e) (l r : Offset) (ε : ℝ) : ℝ :=
  p.h * (rate x y e * ((x+b*y)*p.px.f ε + (y+c*x)*p.py.f ε + p.pe.f ε) -
    H (p.px.f ε) (p.py.f ε) (p.pe.f ε)) +
    (displacement p r ε - displacement p l ε)

/-- For an actual pair of readings the segment contribution is P·ΔQ − h H.
The clock displacement is h times the rate evaluated on the original state. -/
theorem recorded (s : State) (p : Leg s.x s.y s.e) (ε : ℝ) :
    let t := advance b c s (p.h * rate s.x s.y s.e)
    legAction b c H rate p fixed fixed ε =
      p.px.f ε * (t.q - s.q) + p.py.f ε * (t.r - s.r) + p.pe.f ε * (t.clock - s.clock)
        - p.h * H (p.px.f ε) (p.py.f ε) (p.pe.f ε) := by
  simp only [legAction,advance,sub_self]
  ring

theorem leg_slope (s : Segments b c H rate) (p : Leg x y e) (l r : Offset) :
    HasDerivAt (legAction b c H rate p l r) (boundary x y e r - boundary x y e l) 0 := by
  have d := s _ _ _ _ _ _ _ p.px.diff p.py.diff p.pe.diff p.h
  simp only [Probe.atZero,zero_add] at d
  unfold legAction
  simpa only [zero_add] using
    d.fun_add ((boundary_slope p r).fun_sub (boundary_slope p l))

def Paths (b c : ℝ) (H rate : Scalar) : Prop :=
  ∀ (x y e : ℝ) (n : ℕ) (p : ℕ → Leg x y e) (u : ℕ → Offset), u 0 = fixed → u n = fixed →
    HasDerivAt (fun ε =>
      ∑ i ∈ Finset.range n, legAction b c H rate (p i) (u i) (u (i+1)) ε) 0 0

/-- Global stationarity in this finite canonical family is equivalent to
the segment test. In the forward implication the interior terms telescope. -/
theorem compose_iff : Segments b c H rate ↔ Paths b c H rate := by
  constructor
  · intro s x y e n p u h₀ hₙ
    have d := HasDerivAt.fun_sum (u := Finset.range n)
      (A := fun i => legAction b c H rate (p i) (u i) (u (i+1)))
      (A' := fun i => boundary x y e (u (i+1)) - boundary x y e (u i))
      (fun i _ => leg_slope s _ _ _)
    rw [Finset.sum_range_sub (fun i => boundary x y e (u i)),h₀,hₙ,sub_self] at d
    exact d
  · intro h x y e t a d f hx hy he step
    have m := h (x t) (y t) (e t) 1
      (fun _ => ⟨step,probeAt hx,probeAt hy,probeAt he⟩) (fun _ => fixed) rfl rfl
    simpa only [Finset.sum_range_one,legAction,sub_self,add_zero,probeAt] using m

def HasAction (b c : ℝ) : Prop :=
  ∃ H rate : Scalar, (∀ x y e, 0 < rate x y e) ∧ Paths b c H rate

theorem action_iff (b c : ℝ) : HasAction b c ↔ b = c := by
  constructor
  · rintro ⟨H,rate,r,h⟩
    exact ((classify (r 0 0 0).ne').mp (compose_iff.mpr h)).1
  · rintro rfl
    exact ⟨budget b, budget b, fun _ _ _ => Real.exp_pos _, compose_iff.mp (reciprocal_budget b)⟩

/-- With the clock calibrated to unit parameter speed, the generator
is forced up to an additive constant. -/
theorem calibrated :
    Paths b c H (fun _ _ _ => 1) ↔ b = c ∧
      ∃ k : ℝ, ∀ x y e, H x y e = primitive b x y e + k := by
  rw [← compose_iff,variation]
  constructor
  · intro g
    refine ⟨reciprocity g one_ne_zero,H 0 0 0,?_⟩
    intro x y e
    have d (t : ℝ) : HasDerivAt (fun s => H 0 0 s - s) 0 t := by
      simpa only [Pi.sub_def,sub_self] using (clock_slope g 0 0 t).sub (hasDerivAt_id' t)
    have h := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
      (fun t => (d t).deriv) (primitive b x y e) 0
    rw [factor g]
    linarith
  · rintro ⟨rfl,k,h⟩ x y e t u v w hx hy he
    simp only [h,one_mul]
    exact (primitive_slope b hx hy he).add_const k

/-- All b,c share the same operational guarantees including a live clock.
The nonreciprocal choices fail the canonical test for every positive rate. -/
theorem obstruction (b c : ℝ) (hne : b ≠ c) :
    Laws (account b c) ∧ (∀ s, (account b c).tick s (advance b c s 1)) ∧
    (∀ s, (account b c).energy s < (account b c).energy {s with e := s.e + 1}) ∧
    ¬ HasAction b c :=
  ⟨laws b c, fun s => (live b c s).1, fun s => (live b c s).2,
    mt (action_iff b c).mp hne⟩

/-- The two records agree on the clock, energy, first position and initial
state. The second displacement distinguishes the reciprocal case. -/
theorem contrast (b c : ℝ) (hne : b ≠ c) :
    HasAction b b ∧ ¬ HasAction b c ∧
    (account b b).energy = (account b c).energy ∧
    ∃ s : State, (advance b b s 1).clock = (advance b c s 1).clock ∧
      (advance b b s 1).q = (advance b c s 1).q ∧
      (advance b b s 1).r ≠ (advance b c s 1).r := by
  refine ⟨(action_iff b b).mpr rfl, mt (action_iff b c).mp hne, rfl,
    ⟨0,0,0,1,0,0⟩,rfl,rfl,?_⟩
  simpa [advance] using hne

/-- Two one-tick trials decide the obstruction within this family.
Launch once with y=1 and once with x=1. Read the cross displacements. -/
theorem cross_readings (b c : ℝ) :
    HasAction b c ↔
      (advance b c ⟨0,0,0,0,1,0⟩ 1).q = (advance b c ⟨0,0,0,1,0,0⟩ 1).r := by
  simp [advance,action_iff]

/-- At b=0 even the entire anchor is independent of the cross response.
The operational implications alone cannot impose canonical stationarity. -/
theorem countermodel :
    Laws (account 0 1) ∧ Laws (account 0 0) ∧
    (account 0 1).energy = (account 0 0).energy ∧
    ¬ HasAction 0 1 ∧ HasAction 0 0 :=
  ⟨laws 0 1,laws 0 0,rfl,mt (action_iff 0 1).mp zero_ne_one,(action_iff 0 0).mpr rfl⟩

end ActionObstruction
