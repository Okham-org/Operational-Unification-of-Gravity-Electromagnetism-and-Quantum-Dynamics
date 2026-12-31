import Universal

/-!
Prescribing an energy share changes the universality question. A closed
realization can use a total fixed by the visible state, or let different
hidden preparations above that state carry different energy budgets.
-/
namespace Reservoir
open DimensionModels Universal Relation

variable {X : Type*} {R : X → X → Prop} {e : X → ℝ}

/-- The displayed energy is the observer share. Every edge is registered.
The hidden source share is the remaining total. -/
def data (R : X → X → Prop) (e C : X → ℝ) : Data X := ⟨R,R,R,C,e⟩

def Closed (R : X → X → Prop) (e : X → ℝ) : Prop :=
  ∃ (C : X → ℝ) (a : Account (X × Bool)),
    Laws a ∧ Covers (data R e C) a Prod.fst

def BoundedAlong (S : X → X → Prop) (e : X → ℝ) : Prop :=
  ∀ x, ∃ k : ℝ, ∀ y, S x y → e y ≤ k

def levels (R : X → X → Prop) (e : X → ℝ) (x : X) : Set ℝ :=
  {z | ∃ y, EqvGen R x y ∧ e y = z}

noncomputable def budget (R : X → X → Prop) (e : X → ℝ) (x : X) : ℝ :=
  sSup (levels R e x) + 1

theorem fixed {C : X → ℝ} (h : ∀ x y, R x y → C x = C y) {x y : X}
    (p : EqvGen R x y) : C x = C y := by
  induction p with
  | rel x y r => exact h x y r
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j

/-- This direction permits arbitrarily large hidden fibres, provided the
total C is a function of the visible state, as required by Covers. -/
theorem required {Y : Type*} {C : X → ℝ} {a : Account Y} {p : Y → X}
    (h : Laws a) (c : Covers (data R e C) a p) :
    (∀ x, 0 ≤ e x) ∧ BoundedAlong (EqvGen R) e := by
  have g : Good (data R e C) := necessary h c (fun _ _ d => d.elim id id)
  refine ⟨fun x => (g.1 x).2.1, fun x => ⟨C x,fun y r => ?_⟩⟩
  rw [fixed (C := C) g.2.1 r]
  exact (g.1 y).2.2

theorem budget_good (hn : ∀ x, 0 ≤ e x) (hb : BoundedAlong (EqvGen R) e) :
    Good (data R e (budget R e)) := by
  refine ⟨?_,?_,fun _ _ d => d,fun _ _ d => d⟩
  · intro x
    obtain ⟨k,hk⟩ := hb x
    have bd : BddAbove (levels R e x) := by
      refine ⟨k,?_⟩
      rintro _ ⟨y,h,rfl⟩
      exact hk y h
    have hi : e x ≤ sSup (levels R e x) :=
      le_csSup bd ⟨x,EqvGen.refl x,rfl⟩
    change 0 < sSup (levels R e x) + 1 ∧ 0 ≤ e x ∧ e x ≤ sSup (levels R e x) + 1
    exact ⟨by linarith [hn x], hn x, by linarith⟩
  · intro x y r
    have p : EqvGen R x y := .rel x y r
    have eq : levels R e x = levels R e y := by
      ext z
      constructor
      · rintro ⟨w,h,v⟩
        exact ⟨w,.trans y x w (.symm x y p) h,v⟩
      · rintro ⟨w,h,v⟩
        exact ⟨w,.trans x y w p h,v⟩
    change budget R e x = budget R e y
    simp only [budget,eq]

theorem closed_iff : Closed R e ↔ (∀ x, 0 ≤ e x) ∧ BoundedAlong (EqvGen R) e := by
  constructor
  · rintro ⟨_,_,h,c⟩
    exact required h c
  · rintro ⟨hn,hb⟩
    exact ⟨budget R e,cover _,lawful (budget_good hn hb),covered _⟩

/-- No fibrewise restriction on the total. Every requested edge must lift
from *each* hidden state and every lifted edge must be a tick. -/
def Projects {Y : Type*} (R : X → X → Prop) (e : X → ℝ) (a : Account Y) (p : Y → X) : Prop :=
  Function.Surjective p ∧ (∀ s, a.observer s = e (p s)) ∧
  (∀ s t, a.step s t → R (p s) (p t) ∧ a.tick s t) ∧
  ∀ s y, R (p s) y → ∃ t, a.step s t ∧ p t = y

theorem future_bound {Y : Type*} {a : Account Y} {p : Y → X}
    (h : Laws a) (c : Projects R e a p) :
    (∀ x, 0 ≤ e x) ∧ BoundedAlong (ReflTransGen R) e := by
  obtain ⟨onto,read,_,lift⟩ := c
  constructor
  · intro x
    obtain ⟨s,rfl⟩ := onto x
    rw [← read s]
    exact (h.shares s).2.1
  · intro x
    obtain ⟨s,rfl⟩ := onto x
    refine ⟨a.energy s,fun y r => ?_⟩
    have reach : ∃ t, p t = y ∧ a.energy s = a.energy t := by
      induction r with
      | refl => exact ⟨s,rfl,rfl⟩
      | tail _ edge ih =>
        obtain ⟨u,rfl,hu⟩ := ih
        obtain ⟨t,ht,eq⟩ := lift u _ edge
        exact ⟨t,eq,hu.trans (h.conservation _ _ ht)⟩
    obtain ⟨t,rfl,ht⟩ := reach
    rw [← read t,ht]
    obtain ⟨hn,_,sum⟩ := h.shares t
    linarith

/-- A hidden copy of the initial state indexes its entire reachable future. -/
def reachable (R : X → X → Prop) := {w : X × X // ReflTransGen R w.1 w.2}

def paths (R : X → X → Prop) : reachable R → reachable R → Prop :=
  fun p q => p.val.1 = q.val.1 ∧ R p.val.2 q.val.2

universe u

def Flexible {Z : Type u} (r : Z → Z → Prop) (v : Z → ℝ) : Prop :=
  ∃ (Y : Type u) (a : Account Y) (p : Y → Z), Laws a ∧ Projects r v a p

theorem flexible_iff :
    Flexible R e ↔ (∀ x, 0 ≤ e x) ∧ BoundedAlong (ReflTransGen R) e := by
  constructor
  · rintro ⟨_,_,_,h,c⟩
    exact future_bound h c
  · rintro ⟨hn,hb⟩
    choose k hk using hb
    let d := data (paths R) (fun w => e w.val.2) (fun w => k w.val.1 + 1)
    have g : Good d := by
      refine ⟨?_,?_,fun _ _ h => h,fun _ _ h => h⟩
      · intro w
        have h := hk _ _ w.property
        change 0 < k w.val.1 + 1 ∧ 0 ≤ e w.val.2 ∧ e w.val.2 ≤ k w.val.1 + 1
        exact ⟨by linarith [hn w.val.2],hn _,by linarith⟩
      · exact fun _ _ h => congrArg (fun z => k z + 1) h.1
    refine ⟨reachable R × Bool, cover d, fun p => p.1.val.2, lawful g, ?_⟩
    refine ⟨fun x => ⟨(⟨(x,x),.refl⟩,false),rfl⟩,fun _ => rfl,
      fun _ _ h => ⟨h.1.2,h⟩,?_⟩
    intro s y r
    exact ⟨(⟨(s.1.val.1,y),.tail s.1.property r⟩,!s.2),⟨⟨rfl,r⟩,rfl⟩,rfl⟩

/-- No finite initial total can cover all unit increases. -/
theorem unbounded_growth :
    ¬ Flexible (fun n m : ℕ => m = n + 1) (fun n => (n : ℝ)) := by
  intro h
  obtain ⟨k,hk⟩ := (flexible_iff.mp h).2 0
  obtain ⟨n,hn⟩ := exists_nat_gt k
  apply (not_le_of_gt hn)
  apply hk n
  clear hn
  induction n with
  | zero => exact .refl
  | succ _ ih => exact .tail ih rfl

/-- Energy can be arbitrarily large across different isolated components. -/
theorem separate_levels :
    Closed (Eq : ℕ → ℕ → Prop) (fun n => (n : ℝ)) ∧
    ¬ ∃ k : ℝ, ∀ n : ℕ, (n : ℝ) ≤ k := by
  constructor
  · apply closed_iff.mpr
    refine ⟨fun n => Nat.cast_nonneg n,fun x => ⟨x,fun y r => ?_⟩⟩
    exact le_of_eq (fixed (C := fun n : ℕ => (n : ℝ))
      (fun _ _ h => congrArg Nat.cast h) r).symm
  · rintro ⟨k,h⟩
    obtain ⟨n,hn⟩ := exists_nat_gt k
    exact (not_le_of_gt hn) (h n)

/-- Every state may dump its whole quota into the reservoir. All futures
are bounded, yet all states meet at zero in one unbounded component. -/
theorem reset_separates :
    Flexible (fun _ m : ℕ => m = 0) (fun n => (n : ℝ)) ∧
    ¬ Closed (fun _ m : ℕ => m = 0) (fun n => (n : ℝ)) := by
  constructor
  · apply flexible_iff.mpr
    refine ⟨fun n => Nat.cast_nonneg n,fun x => ⟨x,fun y r => ?_⟩⟩
    induction r with
    | refl => exact le_rfl
    | tail _ h _ => rw [h]; simp
  · intro h
    obtain ⟨k,hk⟩ := (closed_iff.mp h).2 0
    obtain ⟨n,hn⟩ := exists_nat_gt k
    exact (not_le_of_gt hn) (hk n (.symm n 0 (.rel n 0 rfl)))

end Reservoir
