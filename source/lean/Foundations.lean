import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Modelos
import Principios.Records
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-!
# Operational forms of the three postulates

No instance of DimensionModels.Laws is an input to the mechanical construction.
The notions below concern state labels, a chosen class of mechanical systems
and measurements. They do not assert that every physical system belongs to
this class. In particular a mathematical label need not be accessible to a
physical observer. All comparisons are of complete records in the stated
protocol, including whatever memory survives a cycle.
-/

namespace FoundationStudy
open DimensionModels
noncomputable section

section Anchors
variable {X Y : Type*} (R : X → X → Prop)

/-- The class of states connected by a finite zigzag of allowed transitions.
A backward traversal in a zigzag is for comparing labels, not a physical inverse. -/
def label (x : X) := Quotient.mk (Relation.EqvGen.setoid R) x

theorem same_label (x y : X) : label R x = label R y ↔ Relation.EqvGen R x y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem stable_label {x y : X} (h : R x y) : label R x = label R y :=
  (same_label R x y).mpr (.rel x y h)

/-- Every quantity constant across individual transitions is uniquely readable
from the label on attained classes. No numerical invariant is postulated. -/
theorem classify_invariants (A : X → Y) :
    (∀ x y, R x y → A x = A y) ↔
    ∃! L : Set.range (label R) → Y, ∀ x, A x = L (Set.rangeFactorization (label R) x) := by
  rw [Principios.rangeReadout_iff]
  constructor
  · intro step x y h
    have chain := (same_label R x y).mp h
    clear h
    induction chain with
    | rel a b r => exact step a b r
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ha hb => exact ha.trans hb
  · exact fun known x y r => known x y (stable_label R r)

/-- A nonconstant binary invariant exists exactly when some two states
belong to different components. This rules out a universal inference from
the mere existence of a changing state to a discriminating anchor. -/
theorem informative_iff :
    (∃ A : X → Bool, (∀ x y, R x y → A x = A y) ∧ ∃ x y, A x ≠ A y) ↔
      ∃ x y, ¬ Relation.EqvGen R x y := by
  classical
  constructor
  · rintro ⟨A, stable, x, y, ne⟩
    obtain ⟨L, read, _⟩ := (classify_invariants R A).mp stable
    refine ⟨x, y, fun h => ne ?_⟩
    rw [read x, read y]
    exact congrArg L (Subtype.ext ((same_label R x y).mpr h))
  · rintro ⟨x, y, apart⟩
    refine ⟨fun z => decide (label R x = label R z), ?_, x, y, ?_⟩
    · intro a b r
      simp only [stable_label R r]
    · have h := mt (same_label R x y).mp apart
      simp [h]

theorem flip_has_no_informative_anchor (A : Bool → Y)
    (stable : ∀ b, A b = A (!b)) : ∀ a b, A a = A b := by
  intro a b
  cases a <;> cases b <;> first | rfl | exact stable false | exact stable true

end Anchors

section Clocks
variable {M : Type*}

/-- Signed intervals read from two records compose under concatenation.
No zero law, reading function or requirement about detection is assumed. -/
def Composes (D : M → M → ℝ) : Prop :=
  ∀ a b c, D a c = D a b + D b c

theorem difference_iff (D : M → M → ℝ) (base : M) :
    Composes D ↔ ∃ C : M → ℝ, ∀ a b, D a b = C b - C a := by
  constructor
  · intro h
    exact ⟨D base, fun a b => by linarith [h base a b]⟩
  · rintro ⟨C, h⟩ a b c
    rw [h, h, h]
    ring

theorem interval_requires_change {D : M → M → ℝ} (h : Composes D)
    {a b : M} (measured : D a b ≠ 0) : a ≠ b := by
  rintro rfl
  exact measured (by linarith [h a a a])

/-- An unobserved scalar can move or remain fixed over precisely the same
visible dynamics. Its rate leaves every finite internal record unchanged. -/
def extended {X : Type*} (F : X → X) (r : ℝ) (s : X × ℝ) := (F s.1, s.2 + r)

theorem extension_formula {X : Type*} (F : X → X) (x : X) (r t : ℝ) (n : ℕ) :
    (extended F r)^[n] (x,t) = (F^[n] x, t + (n : ℝ) * r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    simp only [extended, Nat.cast_succ, Prod.mk.injEq, true_and]
    ring

theorem hidden_rate_unreadable {X : Type*} (F : X → X) (G : X → M) (x : X) :
    ¬ ∃ L : (ℕ → M) → ℝ, ∀ r : ℝ,
      L (fun n => G (((extended F r)^[n] (x,0)).1)) = r := by
  rintro ⟨L, read⟩
  have a := read 0
  have b := read 1
  simp only [extension_formula] at a b
  exact zero_ne_one (a.symm.trans b)

end Clocks

section Dynamics
abbrev Phase := ℝ × ℝ

/-- Unit mass with an autonomous potential. The common rate may vanish and
vary arbitrarily. The real path label has no assigned unit of duration. -/
structure Path (V : ℝ → ℝ) where
  q : ℝ → ℝ
  p : ℝ → ℝ
  rate : ℝ → ℝ
  position : ∀ u, HasDerivAt q (rate u * p u) u
  potential : ∀ u, DifferentiableAt ℝ V (q u)
  momentum : ∀ u, HasDerivAt p (-rate u * deriv V (q u)) u

def phase {V} (s : Path V) (u : ℝ) : Phase := (s.q u, s.p u)
def kinetic (x : Phase) := x.2 * x.2 / 2
def energy (V : ℝ → ℝ) (x : Phase) := kinetic x + V x.1

variable {V : ℝ → ℝ}

theorem first_integral (s : Path V) (a b : ℝ) :
    energy V (phase s a) = energy V (phase s b) := by
  have d (u : ℝ) : HasDerivAt (fun t => energy V (phase s t)) 0 u := by
    have pot := (s.potential u).hasDerivAt.comp u (s.position u)
    have kin := ((s.momentum u).mul (s.momentum u)).div_const 2
    convert kin.add pot using 1
    · rfl
    · ring
  exact is_const_of_deriv_eq_zero (fun u => (d u).differentiableAt)
    (fun u => (d u).deriv) a b

def Moving (s : Path V) := ∃ a b, s.q a ≠ s.q b

/-- Positivity is a consequence of motion only after fixing a lower
normalization for potential energy. No lower bound is imposed on the rate. -/
theorem motion_cost (s : Path V) (lower : ∀ q, 0 ≤ V q)
    (moving : Moving s) (a : ℝ) : 0 < energy V (phase s a) := by
  by_contra! hz
  have d (u : ℝ) : HasDerivAt s.q 0 u := by
    have h := (first_integral s u a).le.trans hz
    change s.p u * s.p u / 2 + V (s.q u) ≤ 0 at h
    have flat : s.p u = 0 := by nlinarith [lower (s.q u)]
    simpa [flat] using s.position u
  obtain ⟨b,c,hne⟩ := moving
  exact hne (is_const_of_deriv_eq_zero (fun u => (d u).differentiableAt)
    (fun u => (d u).deriv) b c)

/-- The equations of motion alone do not select an absolute zero of energy. -/
theorem zero_offset_witness :
    ∃ s : Path (fun _ => -(1:ℝ)/2), Moving s ∧ ∀ u, energy (fun _ => -(1:ℝ)/2) (phase s u) = 0 := by
  let s : Path (fun _ => -(1:ℝ)/2) :=
    { q := id, p := fun _ => 1, rate := fun _ => 1
      position := fun u => by simpa using hasDerivAt_id u
      potential := fun _ => differentiableAt_const _
      momentum := fun u => by simpa using hasDerivAt_const u (1:ℝ) }
  refine ⟨s, ⟨0, 1, zero_ne_one⟩, fun u => ?_⟩
  norm_num [s,energy,kinetic,phase]

/-- Only phases visited on a trajectory with actual motion are retained.
The definition uses no sign or conservation condition on the energy. -/
def Active (V : ℝ → ℝ) :=
  {x : Phase // ∃ s : Path V, Moving s ∧ ∃ a : ℝ, phase s a = x}

def inPath (s : Path V) (m : Moving s) (a : ℝ) : Active V :=
  ⟨phase s a, s, m, a, rfl⟩

def step (x y : Active V) : Prop :=
  ∃ (s : Path V) (a b : ℝ), a ≤ b ∧ phase s a = x.val ∧ phase s b = y.val

/-- B is a fixed instrument channel. A memory variation inside the same
bin need not trigger detection. The interval reader sees only the output
of this channel and can itself remain insensitive to some changes. -/
def instrument (V : ℝ → ℝ) (M : Phase → ℝ) (B : ℝ → ℝ) (D : ℝ → ℝ → ℝ) :
    Account (Active V) where
  step := step
  energy := fun x => energy V x.val
  source := fun x => kinetic x.val
  observer := fun x => V x.val.1
  memory := fun x => M x.val
  detected := fun x y => step x y ∧ B (M x.val) ≠ B (M y.val)
  tick := fun x y => step x y ∧ 0 < D (B (M x.val)) (B (M y.val))

theorem step_energy (x y : Active V) (h : step x y) :
    energy V x.val = energy V y.val := by
  obtain ⟨s,a,b,_,ha,hb⟩ := h
  rw [← ha, ← hb]
  exact first_integral s a b

/-- Energy is one possible function of the component label. This asserts
neither its uniqueness nor that energy distinguishes all components. -/
theorem energy_from_label (V : ℝ → ℝ) :
    ∃! L : Set.range (label (@step V)) → ℝ, ∀ x : Active V,
      energy V x.val = L (Set.rangeFactorization (label (@step V)) x) :=
  (classify_invariants (@step V) (fun x => energy V x.val)).mp step_energy

/-- All five fields of the notebook's operational Laws follow jointly.
The energy split is a modelling choice. The reading M can lose information.
D is a signed interval on records and need not be a physical proper time. -/
theorem three_operational_forms (lower : ∀ q, 0 ≤ V q)
    (M : Phase → ℝ) (B : ℝ → ℝ) {D : ℝ → ℝ → ℝ} (additive : Composes D) :
    Laws (instrument V M B D) := by
  constructor
  · intro x y h
    exact ⟨h.1, step_energy x y h.1, fun eq => h.2 (congrArg B eq)⟩
  · intro x
    obtain ⟨s, m, a, eq⟩ := x.property
    change 0 < energy V x.val
    rw [← eq]
    exact motion_cost s lower m a
  · intro x
    refine ⟨?_, lower _, rfl⟩
    exact div_nonneg (mul_self_nonneg _) (by norm_num)
  · exact step_energy
  · intro x y tick
    exact ⟨tick.1, interval_requires_change additive tick.2.ne'⟩

def spring (x : ℝ) := x*x/2

def oscillation : Path spring where
  q := Real.sin
  p := Real.cos
  rate := fun _ => 1
  position := fun u => by simpa using Real.hasDerivAt_sin u
  potential := fun x => by unfold spring; fun_prop
  momentum := by
    intro u
    have d := (((hasDerivAt_id' (Real.sin u)).mul
      (hasDerivAt_id' (Real.sin u))).div_const 2).deriv
    change deriv spring (Real.sin u) = _ at d
    rw [d]
    convert Real.hasDerivAt_cos u using 1
    ring

/-- A nonvacuous model with an actual tick, changing internal energy
shares and a conserved total. The instrument reads the potential share. -/
theorem spring_witness :
    ∃ a : Account (Active spring), Laws a ∧ ∃ x y,
      a.tick x y ∧ a.observer x = 0 ∧ a.observer y = 1/2 ∧
      a.source x = 1/2 ∧ a.source y = 0 := by
  have move : Moving oscillation := by
    refine ⟨0, Real.pi/2, ?_⟩
    simp [oscillation]
  let M := fun x : Phase => spring x.1
  let B := fun m : ℝ => if m ≤ 1/4 then (0:ℝ) else 1
  let D := fun x y : ℝ => y - x
  have ok : Composes D := (difference_iff D 0).mpr ⟨id, fun _ _ => rfl⟩
  let x := inPath oscillation move 0
  let y := inPath oscillation move (Real.pi/2)
  have st : step x y := ⟨oscillation, 0, Real.pi/2, by positivity, rfl, rfl⟩
  refine ⟨instrument spring M B D, three_operational_forms
    (fun q => div_nonneg (mul_self_nonneg q) (by norm_num)) M B ok,
    x, y, ⟨st, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [D, M, B, x, y, instrument, inPath, phase, oscillation, spring, kinetic]

/-- The path parameter has no imposed orientation. Reversing its sign
negates the rate without changing the state at a corresponding point. -/
def reversePath (s : Path V) : Path V where
  q := fun u => s.q (-u)
  p := fun u => s.p (-u)
  rate := fun u => -s.rate (-u)
  potential := fun u => s.potential (-u)
  position := by
    intro u
    convert (s.position (-u)).comp u (hasDerivAt_id' u).neg using 1
    · rfl
    · ring
  momentum := by
    intro u
    convert (s.momentum (-u)).comp u (hasDerivAt_id' u).neg using 1
    · rfl
    · ring

theorem reversible_step {x y : Active V} (h : step x y) : step y x := by
  obtain ⟨s,a,b,ab,ha,hb⟩ := h
  refine ⟨reversePath s,-b,-a,neg_le_neg ab,?_,?_⟩
  · simpa only [phase,reversePath,neg_neg] using hb
  · simpa only [phase,reversePath,neg_neg] using ha

/-- A nonnegative additive interval on all admitted steps must vanish.
A clock reading which increases somewhere cannot be such a duration.
An oriented class of paths or more record data would be needed. -/
theorem no_global_elapsed {D : ℝ → ℝ → ℝ} (h : Composes D) (G : Active V → ℝ)
    (positive : ∀ x y, step x y → 0 ≤ D (G x) (G y)) {x y : Active V}
    (st : step x y) : D (G x) (G y) = 0 := by
  linarith [positive x y st, positive y x (reversible_step st),
    h (G x) (G y) (G x), h (G x) (G x) (G x)]

/-- Start with a continuous force of position on a line. No potential or
conserved function occurs in the data. The constant c sets the offset. -/
def potentialFrom (f : ℝ → ℝ) (c x : ℝ) := c - ∫ y in (0:ℝ)..x, f y

theorem potential_deriv {f : ℝ → ℝ} (hf : Continuous f) (c x : ℝ) :
    HasDerivAt (potentialFrom f c) (-f x) x :=
  (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).const_sub c

/-- The numerical path parameter may stop or run at a variable rate.
Neither an energy nor an energy balance appears among the assumptions. -/
theorem energy_from_force {f : ℝ → ℝ} (hf : Continuous f) (q p r : ℝ → ℝ)
    (move : ∀ u, HasDerivAt q (r u * p u) u)
    (force : ∀ u, HasDerivAt p (r u * f (q u)) u) (a b : ℝ) :
    p a * p a / 2 - (∫ y in (0:ℝ)..q a, f y) =
      p b * p b / 2 - (∫ y in (0:ℝ)..q b, f y) := by
  let s : Path (potentialFrom f 0) :=
    { q := q, p := p, rate := r, position := move
      potential := fun u => (potential_deriv hf 0 (q u)).differentiableAt
      momentum := fun u => by rw [(potential_deriv hf 0 (q u)).deriv, neg_mul_neg]; exact force u }
  simpa only [s,energy,kinetic,phase,potentialFrom,zero_sub,sub_eq_add_neg,zero_add]
    using first_integral s a b

/-- In the ansatz p²/2 + V(q), stationarity of the directional derivative at
each phase is a testable restriction on the proposed force. -/
def balanced (force : ℝ → ℝ → ℝ) (U : ℝ → ℝ) : Prop :=
  Differentiable ℝ U ∧ ∀ q p, p * force q p + deriv U q * p = 0

open Filter

/-- For a force continuous in velocity at zero and continuous in position
there, a potential passes this test exactly when the force is independent
of velocity. The condition quantifies over all initial states. -/
theorem balance_iff (force : ℝ → ℝ → ℝ) (hq : Continuous (fun x => force x 0))
    (hp : ∀ x, ContinuousAt (force x) 0) :
    (∃ U, balanced force U) ↔ ∀ x v, force x v = force x 0 := by
  constructor
  · rintro ⟨U, _, ok⟩ x
    have away (v : ℝ) (h : v ≠ 0) : force x v = -deriv U x := by
      apply mul_left_cancel₀ h
      linarith [ok x v]
    have atZero : force x 0 = -deriv U x := by
      have ha := hp x
      by_contra hb
      have ev : ∀ᶠ v in nhds (0:ℝ), force x v ≠ -deriv U x :=
        ha.eventually_ne hb
      obtain ⟨v, hv, hn⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and
        (show ∀ᶠ v in nhdsWithin (0:ℝ) ({0}ᶜ : Set ℝ), v ≠ 0 from
          self_mem_nhdsWithin)).exists
      exact hv (away v hn)
    intro v
    by_cases h : v = 0
    · rw [h]
    · exact (away v h).trans atZero.symm
  · intro h
    refine ⟨potentialFrom (fun x => force x 0) 0,
      fun x => (potential_deriv hq 0 x).differentiableAt, fun x v => ?_⟩
    rw [h x v, (potential_deriv hq 0 x).deriv]
    ring

/-- Linear drag has no conserved quantity of this particular form
on the two-variable phase space. A surrounding bath is not modelled. -/
theorem drag_obstruction :
    ¬ ∃ U, balanced (fun _ v => -v) U := by
  rw [balance_iff _ (by fun_prop) (by intro x; fun_prop)]
  intro h
  have := h 0 1
  norm_num at this

end Dynamics

section Extension
variable {X : Type*}

/-- Append an inaccessible register, leaving the observer and all energy
shares untouched. The extra coordinate has no influence on the old variables. -/
def augment (a : Account X) (r : ℝ) : Account (X × ℝ) where
  step x y := a.step x.1 y.1 ∧ y.2 = x.2 + r
  energy x := a.energy x.1
  source x := a.source x.1
  observer x := a.observer x.1
  memory x := a.memory x.1
  detected x y := a.detected x.1 y.1 ∧ y.2 = x.2 + r
  tick x y := a.tick x.1 y.1 ∧ y.2 = x.2 + r

theorem same_laws {a : Account X} (laws : Laws a) (r : ℝ) : Laws (augment a r) := by
  constructor
  · intro x y h
    have e := laws.identification x.1 y.1 h.1
    exact ⟨⟨e.1,h.2⟩, e.2⟩
  · exact fun x => laws.positive x.1
  · exact fun x => laws.shares x.1
  · exact fun x y h => laws.conservation _ _ h.1
  · exact fun x y h => ⟨laws.relational _ _ h.1, h.2⟩

theorem tick_lifts {a : Account X} {x y : X} (h : a.tick x y) (r t : ℝ) :
    (augment a r).tick (x,t) (y,t+r) := ⟨h, rfl⟩

end Extension
end
end FoundationStudy
