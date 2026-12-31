import Principios.Records
import Modelos
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Finset.Card

/- A test is a predicate on the complete shared interface. The catalogue need
   not include complements. All tests are evaluated on a single candidate. -/
namespace CommonAnchor
open Set
variable {X I R : Type*}

def Fits (A P : X → Prop) := ∃ x, A x ∧ P x
def Together (A : X → Prop) (P : I → X → Prop) := ∃ x, A x ∧ ∀ i, P i x
def Reliable (A : X → Prop) (C : (X → Prop) → Prop) :=
  ∀ sub : (X → Prop) → Prop, (∀ p, sub p → C p ∧ Fits A p) →
    ∃ x, A x ∧ ∀ p, sub p → p x

-- Exact for arbitrary catalogues, including one-sided tests.
theorem greatest_profile (A : X → Prop) (C : (X → Prop) → Prop) :
    Reliable A C ↔ ∃ x, A x ∧ ∀ p, C p → Fits A p → p x := by
  constructor
  · intro h
    obtain ⟨x,ax,hx⟩ := h (fun p => C p ∧ Fits A p) (fun _ z => z)
    exact ⟨x,ax,fun p a b => hx p ⟨a,b⟩⟩
  · rintro ⟨x,ax,hx⟩ sub hs
    exact ⟨x,ax,fun p hp => hx p (hs p hp).1 (hs p hp).2⟩

theorem assemble {A : X → Prop} {C : (X → Prop) → Prop} (h : Reliable A C)
    (P : I → X → Prop) (hc : ∀ i, C (P i)) (hp : ∀ i, Fits A (P i)) :
    Together A P := by
  obtain ⟨x,ax,hx⟩ := (greatest_profile A C).mp h
  exact ⟨x,ax,fun i => hx _ (hc i) (hp i)⟩

def Stable (A : X → Prop) (C : (X → Prop) → Prop) :=
  ∀ x y, A x → A y → ∀ p, C p → (p x ↔ p y)

theorem signed_iff (A : X → Prop) (C : (X → Prop) → Prop)
    (neg : ∀ p, C p → C (fun x => ¬ p x)) :
    Reliable A C ↔ (∃ x, A x) ∧ Stable A C := by
  rw [greatest_profile]
  constructor
  · rintro ⟨x,ax,h⟩
    refine ⟨⟨x,ax⟩,?_⟩
    intro u v au av p cp
    constructor
    · intro pu
      by_contra nv
      exact h _ (neg p cp) ⟨v,av,nv⟩ (h p cp ⟨u,au,pu⟩)
    · intro pv
      by_contra nu
      exact h _ (neg p cp) ⟨u,au,nu⟩ (h p cp ⟨v,av,pv⟩)
  · rintro ⟨⟨x,ax⟩,h⟩
    refine ⟨x,ax,?_⟩
    rintro p cp ⟨y,ay,py⟩
    exact (h y x ay ax p cp).mp py

theorem all_tests_iff (A : X → Prop) :
    Reliable A (fun _ => True) ↔ ∃! x, A x := by
  rw [greatest_profile]
  constructor
  · rintro ⟨x,ax,h⟩
    exact ⟨x,ax,fun y ay => h (fun t => y=t) trivial ⟨y,ay,rfl⟩⟩
  · rintro ⟨x,ax,h⟩
    refine ⟨x,ax,?_⟩
    rintro p _ ⟨y,ay,py⟩
    exact h y ay ▸ py

-- Using the earlier range-readout theorem rather than assuming a decoder.
theorem record_iff (r : X → R) (C : (X → Prop) → Prop)
    (neg : ∀ p, C p → C (fun x => ¬ p x)) :
    (∀ a : Set.range r, Reliable (fun x => r x = a.val) C) ↔
    (∀ p, C p → ∃! L : Set.range r → Prop, ∀ h, p h = L (Set.rangeFactorization r h)) := by
  constructor
  · intro ha p cp
    apply (Principios.rangeReadout_iff r p).mpr
    intro x y he
    have H := ((signed_iff _ _ neg).mp (ha ⟨r y,y,rfl⟩)).2
    exact propext (H x y he rfl p cp)
  · intro h a
    refine (signed_iff _ _ neg).mpr ⟨a.property,?_⟩
    intro x y hx hy p cp
    exact Iff.of_eq ((Principios.rangeReadout_iff r p).mp (h p cp) x y (hx.trans hy.symm))

theorem one_sided :
    Reliable (fun _ : Bool => True) (fun p => p false → p true) ∧
    ¬ Stable (fun _ : Bool => True) (fun p => p false → p true) := by
  constructor
  · apply (greatest_profile _ _).mpr
    refine ⟨true,trivial,?_⟩
    rintro p h ⟨b,_,pb⟩
    cases b
    · exact h pb
    · exact pb
  · intro h
    exact Bool.false_ne_true ((h false true trivial trivial (fun t => t=true)
      (fun _ => rfl)).mpr rfl)

-- The previous three operational laws do not make a conserved value sufficient.
theorem tick_obstruction {a : DimensionModels.Account X} (laws : DimensionModels.Laws a)
    {x y : X} (tick : a.tick x y) (C : (X → Prop) → Prop)
    (test : C (fun t => a.memory t = a.memory x))
    (neg : ∀ p, C p → C (fun t => ¬ p t)) :
    ¬ Reliable (fun t => a.energy t = a.energy x) C := by
  obtain ⟨_,he,hm⟩ := laws.identification x y (laws.relational x y tick)
  intro h
  have H := ((signed_iff _ _ neg).mp h).2
  exact hm ((H x y rfl he.symm _ test).mp rfl).symm

-- From full histories to interfaces. This condition is necessary when local
-- predicates can prescribe arbitrary components, including exact equality.
def Complete {D : Type*} (A : X → Prop) (obs : I → X → D) :=
  ∀ v : I → D, (∀ i, ∃ x, A x ∧ obs i x = v i) →
    ∃ x, A x ∧ ∀ i, obs i x = v i

theorem independent_lifts_iff {D : Type*} (A : X → Prop) (obs : I → X → D) :
    Complete A obs ↔ ∀ P : I → D → Prop, (∀ i, Fits A (fun x => P i (obs i x))) →
      Together A (fun i x => P i (obs i x)) := by
  classical
  constructor
  · intro h P hp
    choose w hw using hp
    obtain ⟨x,ax,hx⟩ := h (fun i => obs i (w i)) (fun i => ⟨w i,(hw i).1,rfl⟩)
    refine ⟨x,ax,fun i => ?_⟩
    change P i (obs i x)
    rw [hx i]
    exact (hw i).2
  · intro h v hv
    exact h (fun i z => z=v i) hv

-- At most n trial conditions are needed after n complete candidates survive.
theorem finite_test (c : Finset X) (A : X → Prop) (P : I → X → Prop)
    (cover : ∀ x, A x → x ∈ c) :
    Together A P ↔ ∀ s : Finset I, s.card ≤ c.card →
      ∃ x, A x ∧ ∀ i ∈ s, P i x := by
  classical
  constructor
  · rintro ⟨x,ax,h⟩ s _
    exact ⟨x,ax,fun i _ => h i⟩
  · intro hs
    by_contra h
    obtain ⟨x0,h0,_⟩ := hs ∅ (by simp)
    have bad : ∀ x, A x → ∃ i, ¬ P i x := by
      intro x hx
      by_contra! hi
      exact h ⟨x,hx,hi⟩
    obtain ⟨i0,_⟩ := bad x0 h0
    have aux : ∀ x, ∃ i, A x → ¬ P i x := by
      intro x
      by_cases hx : A x
      · obtain ⟨i,hi⟩ := bad x hx
        exact ⟨i,fun _ => hi⟩
      · exact ⟨i0,fun h' => (hx h').elim⟩
    choose f hf using aux
    obtain ⟨x,hx,hh⟩ := hs (c.image f) Finset.card_image_le
    exact hf x hx (hh _ (Finset.mem_image_of_mem f (cover x hx)))

theorem sharp (s : Finset X) :
    (¬ Together (fun x => x ∈ s) (fun i : s => fun x => x ≠ i.val)) ∧
    (∀ u : Finset s, u.card < s.card → ∃ x ∈ s, ∀ i ∈ u, x ≠ i.val) := by
  classical
  constructor
  · rintro ⟨x,hx,H⟩
    exact H ⟨x,hx⟩ rfl
  · intro u hu
    obtain ⟨x,hx,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt (Finset.card_image_le (s:=u) (f:=Subtype.val)) hu)
    exact ⟨x,hx,fun i hi h => hn (h ▸ Finset.mem_image_of_mem Subtype.val hi)⟩

theorem compact_test [TopologicalSpace X] (a : Set X) (P : I → Set X)
    (ha : IsCompact a) (hc : ∀ i, IsClosed (P i)) :
    Together (· ∈ a) (fun i x => x ∈ P i) ↔
      ∀ s : Finset I, ∃ x ∈ a, ∀ i ∈ s, x ∈ P i := by
  constructor
  · rintro ⟨x,hx,H⟩ s
    exact ⟨x,hx,fun i _ => H i⟩
  · intro h
    obtain ⟨x,hx,hh⟩ := ha.inter_iInter_nonempty P hc (by simpa only
      [Set.Nonempty,mem_inter_iff,mem_iInter] using h)
    exact ⟨x,hx,Set.mem_iInter.mp hh⟩

theorem escaping :
    (∀ s : Finset ℕ, ∃ x : ℕ, ∀ i ∈ s, i ≤ x) ∧
      ¬ Together (fun _ : ℕ => True) (fun i x => i ≤ x) := by
  constructor
  · exact fun s => ⟨s.sup id,fun i hi => Finset.le_sup (f:=id) hi⟩
  · rintro ⟨x,_,h⟩
    exact Nat.not_succ_le_self x (h (x+1))

end CommonAnchor
