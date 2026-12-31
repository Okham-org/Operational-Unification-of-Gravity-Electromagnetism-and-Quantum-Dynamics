import Modelos
import Foundations
import Principios.Representation

/-!
A faithful presentation of the operational account from version 0.7
must preserve and reflect each relation for each pair of representatives.
Existential reachability between two classes would give a weaker condition.
The target contains exactly the records that the physical system can emit.
-/

namespace RelationalBridge
open DimensionModels

variable {X Y M : Type*}

/-- Read every quantity and every relation through the same map. -/
def pullback (f : X → Y) (b : Account Y) : Account X where
  step x y := b.step (f x) (f y)
  energy x := b.energy (f x)
  source x := b.source (f x)
  observer x := b.observer (f x)
  memory x := b.memory (f x)
  detected x y := b.detected (f x) (f y)
  tick x y := b.tick (f x) (f y)

/-- No information about unattained labels is required. -/
def Presents (G : X → M) (a : Account X) (b : Account (Set.range G)) : Prop :=
  pullback (Set.rangeFactorization G) b = a

def ConstantOnPairs (G : X → M) (R : X → X → Prop) : Prop :=
  ∀ x x' y y', G x = G x' → G y = G y' → (R x y ↔ R x' y')

structure Compatible (G : X → M) (a : Account X) : Prop where
  energy : ∀ x y, G x = G y → a.energy x = a.energy y
  source : ∀ x y, G x = G y → a.source x = a.source y
  observer : ∀ x y, G x = G y → a.observer x = a.observer y
  memory : ∀ x y, G x = G y → a.memory x = a.memory y
  step : ConstantOnPairs G a.step
  detected : ConstantOnPairs G a.detected
  tick : ConstantOnPairs G a.tick

theorem pullback_laws (f : X → Y) (b : Account Y) (h : Laws b) :
    Laws (pullback f b) :=
  ⟨fun x y => h.identification (f x) (f y), fun x => h.positive (f x),
   fun x => h.shares (f x), fun x y => h.conservation (f x) (f y),
   fun x y => h.relational (f x) (f y)⟩

theorem pullback_section (f : X → Y) (hf : Function.Surjective f) (b : Account Y) :
    pullback (Function.surjInv hf) (pullback f b) = b := by
  change pullback (f ∘ Function.surjInv hf) b = b
  rw [(Function.rightInverse_surjInv hf).comp_eq_id]
  rfl

variable {G : X → M} {a : Account X} {b : Account (Set.range G)}

/-- All five clauses of the original Laws transfer in both directions. -/
theorem Presents.laws_iff (h : Presents G a b) : Laws a ↔ Laws b := by
  unfold Presents at h
  rw [← h]
  constructor
  · intro l
    have lift := pullback_laws (Function.surjInv
      (Set.rangeFactorization_surjective (f := G))) _ l
    rwa [pullback_section] at lift
  · exact pullback_laws _ _

theorem Presents.unique {c : Account (Set.range G)} (hb : Presents G a b)
    (hc : Presents G a c) : b = c := by
  have p := congrArg (pullback (Function.surjInv (Set.rangeFactorization_surjective (f := G))))
    (show pullback (Set.rangeFactorization G) b = pullback (Set.rangeFactorization G) c
      from Eq.trans hb (Eq.symm hc))
  rwa [pullback_section, pullback_section] at p

theorem Presents.compatible (h : Presents G a b) : Compatible G a := by
  unfold Presents at h
  rw [← h]
  have lift {x y : X} (e : G x = G y) :
      Set.rangeFactorization G x = Set.rangeFactorization G y := Subtype.ext e
  constructor
  · exact fun _ _ e => congrArg b.energy (lift e)
  · exact fun _ _ e => congrArg b.source (lift e)
  · exact fun _ _ e => congrArg b.observer (lift e)
  · exact fun _ _ e => congrArg b.memory (lift e)
  · exact fun _ _ _ _ e d => Iff.of_eq (congrArg₂ b.step (lift e) (lift d))
  · exact fun _ _ _ _ e d => Iff.of_eq (congrArg₂ b.detected (lift e) (lift d))
  · exact fun _ _ _ _ e d => Iff.of_eq (congrArg₂ b.tick (lift e) (lift d))

/-- The selected representative affects none of the seven fields. -/
theorem Compatible.present (h : Compatible G a) :
    ∃ b : Account (Set.range G), Presents G a b := by
  let r := Function.surjInv (Set.rangeFactorization_surjective (f := G))
  let s := r ∘ Set.rangeFactorization G
  have e (x : X) : G (s x) = G x :=
    congrArg Subtype.val (Function.surjInv_eq Set.rangeFactorization_surjective
      (Set.rangeFactorization G x))
  refine ⟨pullback r a, ?_⟩
  change Account.mk (fun x y => a.step (s x) (s y)) (fun x => a.energy (s x))
    (fun x => a.source (s x)) (fun x => a.observer (s x)) (fun x => a.memory (s x))
    (fun x y => a.detected (s x) (s y)) (fun x y => a.tick (s x) (s y)) =
    Account.mk a.step a.energy a.source a.observer a.memory a.detected a.tick
  exact Account.mk.injEq .. |>.mpr
    ⟨funext fun x => funext fun y => propext (h.step _ _ _ _ (e x) (e y)),
     funext fun x => h.energy _ _ (e x), funext fun x => h.source _ _ (e x),
     funext fun x => h.observer _ _ (e x), funext fun x => h.memory _ _ (e x),
     funext fun x => funext fun y => propext (h.detected _ _ _ _ (e x) (e y)),
     funext fun x => funext fun y => propext (h.tick _ _ _ _ (e x) (e y))⟩

theorem presentation_iff (G : X → M) (a : Account X) :
    (∃! b : Account (Set.range G), Presents G a b) ↔ Compatible G a := by
  constructor
  · rintro ⟨b, hb, _⟩
    exact hb.compatible
  · intro h
    obtain ⟨b, hb⟩ := h.present
    exact ⟨b, hb, fun _ hc => Presents.unique hc hb⟩

/-- A faithful record has to distinguish both endpoints of every tick. -/
theorem tick_separates (h : Laws a) (ok : Compatible G a) {x y : X}
    (t : a.tick x y) : G x ≠ G y :=
  fun e => (h.identification x y (h.relational x y t)).2.2 (ok.memory x y e)

/-- In the spring model the very anchor conserved at the tick fails as a
record of the whole account. The observer share changes from 0 to 1/2. -/
theorem spring_energy_fails :
    ∃ a : Account (FoundationStudy.Active FoundationStudy.spring), Laws a ∧
      (∃ x y, a.tick x y ∧ a.observer x = 0 ∧ a.observer y = 1/2) ∧
      ¬ ∃ b, Presents a.energy a b := by
  obtain ⟨a, h, x, y, t, hx, hy, _⟩ := FoundationStudy.spring_witness
  refine ⟨a, h, ⟨x, y, t, hx, hy⟩, ?_⟩
  rintro ⟨b, hb⟩
  exact tick_separates h hb.compatible t (h.identification x y (h.relational x y t)).2.1

/-- In the paper's hidden-register extension, the four quantities are
exactly readable by projection and the original laws still hold. Even so,
the projection loses whether a particular pair is a permitted step. -/
theorem hidden_register_fails (h : Laws a) {x y : X} (t : a.tick x y) (r : ℝ) :
    let c := FoundationStudy.augment a r
    Laws c ∧ c.energy = a.energy ∘ Prod.fst ∧ c.source = a.source ∘ Prod.fst ∧
      c.observer = a.observer ∘ Prod.fst ∧ c.memory = a.memory ∘ Prod.fst ∧
      ¬ ∃ b, Presents Prod.fst c b := by
  refine ⟨FoundationStudy.same_laws h r, rfl, rfl, rfl, rfl, ?_⟩
  rintro ⟨b, hb⟩
  have st := (h.identification x y (h.relational x y t)).1
  have bad := (hb.compatible.step (x, 0) (x, 0) (y, 0+r) (y, 0+r+1) rfl rfl).mp
    ⟨st, rfl⟩
  have e : (0 : ℝ)+r+1 = 0+r := bad.2
  linarith

section Exchange
variable [NormedAddCommGroup X]

abbrev BallState (X : Type*) [NormedAddCommGroup X] := {x : X // ‖x‖ ≤ 1}

noncomputable def radius (x : BallState X) : ℝ := ‖x.val‖

noncomputable def inside (X : Type*) [NormedAddCommGroup X] : Account (BallState X) :=
  pullback Subtype.val (exchange X)

/-- Inside the unit ball all pairs are admissible. Radius therefore suffices
even for the relations. Outside the ball, self-transitions would matter. -/
theorem radius_compatible : Compatible radius (inside X) := by
  constructor
  · intro x y e
    change ‖x.val‖ = ‖y.val‖ at e
    simp only [inside, pullback, exchange, budget, e]
  · intro x y e
    change ‖x.val‖ = ‖y.val‖ at e
    simp only [inside, pullback, exchange, budget, e]
  · exact fun _ _ e => e
  · exact fun _ _ e => e
  · intro x x' y y' _ _
    exact iff_of_true (.inr ⟨x.property, y.property⟩) (.inr ⟨x'.property, y'.property⟩)
  · intro x x' y y' e f
    change ‖x.val‖ = ‖x'.val‖ at e
    change ‖y.val‖ = ‖y'.val‖ at f
    simp [inside, pullback, exchange, allowed, x'.property, y'.property, e, f]
  · intro x x' y y' e f
    change ‖x.val‖ = ‖x'.val‖ at e
    change ‖y.val‖ = ‖y'.val‖ at f
    simp [inside, pullback, exchange, allowed, x'.property, y'.property, e, f]

/-- A genuine quotient retaining a tick. The two opposite unit vectors
share a record while the origin has a different one. -/
theorem radius_witness :
    (¬ Function.Injective (radius (X := ℝ))) ∧
    ∃! b : Account (Set.range (radius (X := ℝ))),
      Presents radius (inside ℝ) b ∧ Laws b ∧ ∃ x y, b.tick x y := by
  let u : BallState ℝ := ⟨1, by simp⟩
  let v : BallState ℝ := ⟨-1, by simp⟩
  let o : BallState ℝ := ⟨0, by simp⟩
  constructor
  · intro inj
    have e : u = v := inj (by simp [u, v, radius])
    have : (1 : ℝ) = -1 := congrArg Subtype.val e
    norm_num at this
  obtain ⟨b, hb⟩ := (radius_compatible (X := ℝ)).present
  have l := pullback_laws Subtype.val (exchange ℝ) (exchange_laws ℝ)
    (X := BallState ℝ)
  refine ⟨b, ⟨hb, hb.laws_iff.mp l, ?_⟩, fun _ hc => Presents.unique hc.1 hb⟩
  have t : (inside ℝ).tick o u := by
    exact ⟨.inr ⟨o.property, u.property⟩, by simp [o, u]⟩
  unfold Presents at hb
  rw [← hb] at t
  exact ⟨Set.rangeFactorization radius o, Set.rangeFactorization radius u, t⟩

/-- Opening the boundary changes the answer for the very same sensor.
The step from 2 to itself exists, and the step from 2 to -2 does not. -/
theorem radius_global_fails :
    ¬ ∃ b, Presents (fun x : ℝ => ‖x‖) (exchange ℝ) b := by
  rintro ⟨b, hb⟩
  have bad : allowed (2 : ℝ) (-2) :=
    (hb.compatible.step 2 2 2 (-2) rfl (norm_neg _).symm).mp (.inl rfl)
  norm_num [allowed, Real.norm_eq_abs] at bad

end Exchange

#print axioms presentation_iff
#print axioms Presents.laws_iff
#print axioms spring_energy_fails
#print axioms hidden_register_fails
#print axioms radius_witness
#print axioms radius_global_fails

end RelationalBridge
