import Mathlib.Logic.Relation

/-! Exact revision from one new observed transition. No probabilities,
coordinates, payoffs or preferred outcomes are supplied. A path here means
composability in the observed relation, not evidence that it actually ran. -/
namespace ExchangeRevision
open Relation
variable {X Y : Type} {R : X → X → Prop} {a b x y : X}

def insertEdge (R : X → X → Prop) (a b x y : X) := R x y ∨ (x = a ∧ y = b)
def conserved (R : X → X → Prop) (f : X → Y) := ∀ u v, R u v → f u = f v
def persistent (R : X → X → Prop) (p : X → Prop) := ∀ u v, R u v → p u → p v

theorem follows (path : ReflTransGen R x y) (p : X → Prop) (hp : persistent R p) :
    p x → p y := by
  induction path with
  | refl => exact id
  | tail _ edge ih => exact fun hx => hp _ _ edge (ih hx)

theorem forced (R : X → X → Prop) (x y : X) :
    (∀ p : X → Prop, persistent R p → p x → p y) ↔ ReflTransGen R x y := by
  refine ⟨fun h => h (ReflTransGen R x) ?_ .refl, fun path => follows path⟩
  exact fun _ _ e w => w.tail e

theorem constant_on (path : EqvGen R x y) (f : X → Y) (hf : conserved R f) :
    f x = f y := by
  induction path with
  | rel u v e => exact hf u v e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ l r => exact l.trans r

theorem forced_equal (R : X → X → Prop) (x y : X) :
    (∀ f : X → Prop, conserved R f → f x = f y) ↔ EqvGen R x y := by
  constructor
  · intro h
    have hc : conserved R (EqvGen R x) := by
      intro u v e
      have edge := EqvGen.rel u v e
      exact propext ⟨fun p => .trans _ _ _ p edge,
        fun p => .trans _ _ _ p (.symm _ _ edge)⟩
    exact (h _ hc).mp (.refl x)
  · intro path f
    exact constant_on path f

theorem update_conserved (f : X → Y) :
    conserved (insertEdge R a b) f ↔ conserved R f ∧ f a = f b := by
  constructor
  · intro h
    exact ⟨fun u v e => h u v (.inl e), h a b (.inr ⟨rfl,rfl⟩)⟩
  · rintro ⟨h,hab⟩ u v (edge | ⟨rfl,rfl⟩)
    · exact h u v edge
    · exact hab

theorem update_persistent (p : X → Prop) :
    persistent (insertEdge R a b) p ↔ persistent R p ∧ (p a → p b) := by
  constructor
  · intro h
    exact ⟨fun u v e => h u v (.inl e), h a b (.inr ⟨rfl,rfl⟩)⟩
  · rintro ⟨h,hab⟩ u v (edge | ⟨rfl,rfl⟩)
    · exact h u v edge
    · exact hab

theorem no_revision_conserved (R : X → X → Prop) (a b : X) :
    (∀ f : X → Prop, conserved R f → conserved (insertEdge R a b) f) ↔ EqvGen R a b := by
  rw [← forced_equal]
  exact ⟨fun h f hf => ((update_conserved f).mp (h f hf)).2,
    fun h f hf => (update_conserved f).mpr ⟨hf, h f hf⟩⟩

theorem no_revision_persistent (R : X → X → Prop) (a b : X) :
    (∀ p : X → Prop, persistent R p → persistent (insertEdge R a b) p) ↔
      ReflTransGen R a b := by
  rw [← forced]
  exact ⟨fun h p hp => ((update_persistent p).mp (h p hp)).2,
    fun h p hp => (update_persistent p).mpr ⟨hp, h p hp⟩⟩

theorem old_path (a b : X) (path : ReflTransGen R x y) :
    ReflTransGen (insertEdge R a b) x y := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih => exact ih.tail (.inl edge)

/-- All new compositions can be witnessed using the new fact just once. -/
theorem one_update :
    ReflTransGen (insertEdge R a b) x y ↔
      ReflTransGen R x y ∨ (ReflTransGen R x a ∧ ReflTransGen R b y) := by
  constructor
  · intro path
    induction path with
    | refl => exact .inl .refl
    | tail _ edge ih =>
      rcases edge with edge | ⟨rfl,rfl⟩
      · rcases ih with prev | ⟨l,r⟩
        · exact .inl (prev.tail edge)
        · exact .inr ⟨l, r.tail edge⟩
      · exact .inr ⟨ih.elim id And.left, .refl⟩
  · rintro (old | ⟨l,r⟩)
    · exact old_path a b old
    · exact ((old_path a b l).tail (.inr ⟨rfl,rfl⟩)).trans (old_path a b r)

#print axioms follows
#print axioms forced
#print axioms constant_on
#print axioms forced_equal
#print axioms update_conserved
#print axioms update_persistent
#print axioms no_revision_conserved
#print axioms no_revision_persistent
#print axioms old_path
#print axioms one_update
end ExchangeRevision
