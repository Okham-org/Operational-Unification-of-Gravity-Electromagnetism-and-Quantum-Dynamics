import Universal

/-!
A common observation language for branching models. The carrier may
already contain entire trajectories, boundary data or past records.
No determinism, finiteness, topology, or variational structure is assumed.
Tests are mathematical predicates and can contain infinitary conjunctions.
-/
namespace CommonRecord

structure Model (X A O : Type) where
  read : X → O
  step : A → X → X → Prop

variable {X Y A O : Type}

def Match (C : Model X A O) (R : X → X → Prop) : Prop :=
  ∀ x y, R x y → ∀ a z, C.step a x z → ∃ w, C.step a y w ∧ R z w

def Stable (C : Model X A O) (q : X → Y) : Prop :=
  (∀ x y, q x = q y → C.read x = C.read y) ∧ Match C (fun x y => q x = q y)

/-- One test language for all models on the same carrier. Every test
    has a well-founded syntax tree. The conjunction index X is large
    enough to exclude every competing successor simultaneously. -/
inductive Test (X A O : Type) where
  | see : O → Test X A O
  | neg : Test X A O → Test X A O
  | allOf : (X → Test X A O) → Test X A O
  | may : A → Test X A O → Test X A O

variable (C : Model X A O)
def holds : Test X A O → X → Prop
  | .see o, x => C.read x = o
  | .neg t, x => ¬ holds t x
  | .allOf f, x => ∀ i, holds (f i) x
  | .may a t, x => ∃ z, C.step a x z ∧ holds t z

def profile (x : X) (p : Test X A O) := holds C p x

theorem invariant {q : X → Y} (ok : Stable C q) (t : Test X A O) :
    ∀ x y, q x = q y → (holds C t x ↔ holds C t y) := by
  induction t with
  | see o =>
    intro x y e
    simp only [holds,ok.1 x y e]
  | neg t ih => exact fun x y e => not_congr (ih x y e)
  | allOf f ih => exact fun x y e => forall_congr' (fun i => ih i x y e)
  | may a t ih =>
    have go (x y : X) (e : q x = q y) : holds C (.may a t) x → holds C (.may a t) y := by
      rintro ⟨z,h,hz⟩
      obtain ⟨w,k,eq⟩ := ok.2 x y e a z h
      exact ⟨w,k,(ih z w eq).mp hz⟩
    exact fun x y e => ⟨go x y e,go y x e.symm⟩

theorem same {x y : X} (e : profile C x = profile C y) (t : Test X A O) :
    holds C t x ↔ holds C t y := (congrFun e t).to_iff

theorem distinguish {x y : X} (ne : profile C x ≠ profile C y) :
    ∃ t, holds C t x ∧ ¬ holds C t y := by
  by_contra no
  apply ne
  funext t
  apply propext
  constructor
  · intro hx; by_contra hy; exact no ⟨t,hx,hy⟩
  · intro hy; by_contra hx; exact no ⟨.neg t,hx,fun h => h hy⟩

theorem complete : Stable C (profile C) := by
  constructor
  · intro x y e
    exact (same C e (.see (C.read y))).mpr rfl
  · intro x y e a z h
    by_contra no
    have sep (w : X) : ∃ t, holds C t z ∧ (C.step a y w → ¬ holds C t w) := by
      by_cases hw : C.step a y w
      · obtain ⟨t,p,k⟩ := distinguish C (x := z) (y := w) (fun u => no ⟨w,hw,u⟩)
        exact ⟨t,p,fun _ => k⟩
      · exact ⟨.see (C.read z),rfl,fun u => (hw u).elim⟩
    choose f hf using sep
    have hit : holds C (.may a (.allOf f)) x := ⟨z,h,fun i => (hf i).1⟩
    obtain ⟨w,k,g⟩ := (same C e _).mp hit
    exact (hf w).2 k (g w)

/-- Every sufficient code admits a unique decoder of the common profile
    on its image. The profile is itself sufficient. -/
theorem minimal {q : X → Y} (ok : Stable C q) :
    ∃! L : Set.range q → (Test X A O → Prop),
      ∀ x, profile C x = L (Set.rangeFactorization q x) := by
  rw [Principios.rangeReadout_iff]
  intro x y e
  exact funext fun t => propext (invariant C ok t x y e)

structure Exact (D : Model Y A O) (q : X → Y) : Prop where
  read : ∀ x, D.read (q x) = C.read x
  lift : ∀ a x w, D.step a (q x) w ↔ ∃ z, C.step a x z ∧ q z = w

theorem realizes_iff (q : X → Y) :
    (∃ D : Model (Set.range q) A O, Exact C D (Set.rangeFactorization q)) ↔ Stable C q := by
  constructor
  · rintro ⟨D,s⟩
    have eq {x y} (e : q x = q y) : Set.rangeFactorization q x = Set.rangeFactorization q y :=
      Subtype.ext e
    constructor
    · intro x y e; rw [← s.read,← s.read y,eq e]
    · intro x y e a z h
      have u := (s.lift a x _).mpr ⟨z,h,rfl⟩
      rw [eq e] at u
      obtain ⟨w,k,f⟩ := (s.lift a y _).mp u
      exact ⟨w,k,congrArg Subtype.val f.symm⟩
  · intro ok
    obtain ⟨L,hL,_⟩ := (Principios.rangeReadout_iff q C.read).mpr ok.1
    let D : Model (Set.range q) A O :=
      ⟨L,fun a r s => ∃ u v, q u = r.val ∧ C.step a u v ∧ q v = s.val⟩
    refine ⟨D,fun x => (hL x).symm,?_⟩
    intro a x w
    constructor
    · rintro ⟨u,v,e,h,f⟩
      obtain ⟨z,k,t⟩ := ok.2 u x e a v h
      exact ⟨z,k,Subtype.ext (t.symm.trans f)⟩
    · rintro ⟨z,h,f⟩
      exact ⟨x,z,rfl,h,congrArg Subtype.val f⟩

/- A common carrier with different private state types. The model
    index remains fixed along each step but is absent from the output. -/
variable {I : Type} {S : I → Type}
def family (F : ∀ i, Model (S i) A O) : Model (Σ i, S i) A O where
  read x := (F x.1).read x.2
  step a x y := ∃ z, (F x.1).step a x.2 z ∧ Sigma.mk x.1 z = y

theorem joint (F : ∀ i, Model (S i) A O) :
    ∃ D : Model (Set.range (profile (family F))) A O,
      ∀ i, Exact (F i) D (fun x => Set.rangeFactorization (profile (family F)) ⟨i,x⟩) := by
  obtain ⟨D,d⟩ := (realizes_iff _ _).mpr (complete (family F))
  refine ⟨D,fun i => ⟨fun x => d.read ⟨i,x⟩,?_⟩⟩
  intro a x w
  rw [d.lift]
  constructor
  · rintro ⟨y,⟨z,h,rfl⟩,e⟩
    exact ⟨z,h,e⟩
  · rintro ⟨z,h,e⟩
    exact ⟨⟨i,z⟩,⟨z,h,rfl⟩,e⟩

/-- All compatible exact codes mediate the same observation profile,
    including states with isomorphic behavior from different models. -/
theorem pooled_readout (F : ∀ i, Model (S i) A O)
    {Y : Type} (q : ∀ i, S i → Y) :
    Stable (family F) (fun x => q x.1 x.2) ↔
      (∀ i j x y, q i x = q j y → (F i).read x = (F j).read y) ∧
      (∀ i j x y, q i x = q j y → ∀ a z, (F i).step a x z →
        ∃ w, (F j).step a y w ∧ q i z = q j w) := by
  constructor
  · intro h
    refine ⟨fun i j x y => h.1 ⟨i,x⟩ ⟨j,y⟩,?_⟩
    intro i j x y e a z g
    obtain ⟨w,⟨u,k,rfl⟩,t⟩ := h.2 ⟨i,x⟩ ⟨j,y⟩ e a ⟨i,z⟩ ⟨z,g,rfl⟩
    exact ⟨u,k,t⟩
  · rintro ⟨l,r⟩
    refine ⟨fun x y => l _ _ _ _,?_⟩
    intro x y e a z h
    obtain ⟨w,g,rfl⟩ := h
    obtain ⟨v,k,f⟩ := r x.1 y.1 x.2 y.2 e a w g
    exact ⟨⟨y.1,v⟩,⟨v,k,rfl⟩,f⟩

/-- Exact reduction to the deterministic theorem of the paper. -/
def graph (F : RelationalComposition.Contract X A O) : Model X A O :=
  ⟨F.output,fun a x y => F.step a x = y⟩

theorem old_iff (F : RelationalComposition.Contract X A O) (x y : X) :
    profile (graph F) x = profile (graph F) y ↔ Universal.behavior F x = Universal.behavior F y := by
  constructor
  · intro e
    funext w
    induction w generalizing x y with
    | nil => exact (complete (graph F)).1 _ _ e
    | cons a w ih =>
      have h := complete (graph F)
      obtain ⟨z,s,t⟩ := h.2 x y e a (F.step a x) rfl
      exact ih _ _ (t.trans (congrArg _ s.symm))
  · intro e
    have ok : Stable (graph F) (Universal.behavior F) := by
      constructor
      · exact fun _ _ h => congrFun h []
      · intro u v h a z hz
        refine ⟨F.step a v,rfl,?_⟩
        rw [← show F.step a u = z from hz]
        exact funext fun w => congrFun h (a::w)
    exact funext fun t => propext (invariant _ ok t x y e)

end CommonRecord
