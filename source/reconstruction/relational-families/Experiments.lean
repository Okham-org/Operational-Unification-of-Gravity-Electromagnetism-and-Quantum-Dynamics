import CommonRecord

/-!
The request is a clock reading, not a time coordinate. An answer can
be absent, unique or multivalued. Each trial starts afresh. Multiple
questions on the same history require a richer protocol.
-/
namespace Experiments
open CommonRecord

variable {I A O : Type} {T : I → Type}
structure Experiment (X A O : Type) where
  allowed : X → Prop
  clock : X → A
  value : X → O

def protocol {X : Type} (e : Experiment X A O) : Model (Option X) A (Option O) where
  read := Option.map e.value
  step a s u := s = none ∧ ∃ x, e.allowed x ∧ e.clock x = a ∧ u = some x

def answers {X : Type} (e : Experiment X A O) (a : A) (o : O) :=
  ∃ x, e.allowed x ∧ e.clock x = a ∧ e.value x = o

variable (F : ∀ i, Experiment (T i) A O)
def atlas := family (fun i => protocol (F i))

def code (i : I) : Option (T i) → Sum (A → O → Prop) O
  | none => .inl (answers (F i))
  | some t => .inr ((F i).value t)

theorem faithful : Stable (atlas F) (fun x => code F x.1 x.2) := by
  apply (pooled_readout _ (code F)).mpr
  constructor
  · intro i j x y e
    cases x <;> cases y <;> simp_all only [code,protocol,Option.map_none,Option.map_some,
      Sum.inr.injEq,reduceCtorEq]
  · rintro i j _ y h a z ⟨rfl,t,ht,hc,rfl⟩
    cases y with
    | some u => cases h
    | none =>
      have k : answers (F j) a ((F i).value t) := by
        rw [← show answers (F i) = answers (F j) from Sum.inl.inj h]
        exact ⟨t,ht,hc,rfl⟩
      obtain ⟨v,hv,f,g⟩ := k
      exact ⟨some v,⟨rfl,v,hv,f,rfl⟩,congrArg Sum.inr g.symm⟩

theorem probe (i : I) (a : A) (o : O) :
    holds (atlas F) (.may a (.see (some o))) ⟨i,none⟩ ↔ answers (F i) a o := by
  constructor
  · rintro ⟨_,⟨_,⟨_,t,h,c,rfl⟩,rfl⟩,e⟩
    exact ⟨t,h,c,Option.some.inj e⟩
  · rintro ⟨t,h,c,rfl⟩
    exact ⟨⟨i,some t⟩,⟨some t,⟨rfl,t,h,c,rfl⟩,rfl⟩,rfl⟩

/-- Two private laws may even use different parameter types. -/
theorem same_iff (i j : I) :
    profile (atlas F) ⟨i,none⟩ = profile (atlas F) ⟨j,none⟩ ↔
      answers (F i) = answers (F j) := by
  constructor
  · intro e
    funext a o
    rw [propext (probe F i a o).symm,propext (probe F j a o).symm]
    exact congrFun e _
  · intro e
    exact funext fun t => propext (invariant _ (faithful F) t _ _ (congrArg Sum.inl e))

theorem common : ∃ D : Model (Set.range (profile (atlas F))) A (Option O),
    ∀ i, Exact (protocol (F i)) D
        (fun x => Set.rangeFactorization (profile (atlas F)) ⟨i,x⟩) :=
  joint (fun i => protocol (F i))

end Experiments
