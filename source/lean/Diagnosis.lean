import Criterion

/-!
Repairing an existing language without losing its old distinctions.

A record is compared by the equality it induces on preparations. The initial
observation includes the old record. Every future observation therefore tests
both the old code and the answers of the contract and the account. The cost
measured here is the number of attained codes, not execution time or bytes.
-/
namespace BoundaryAudit.Diagnosis
open RelationalBridge RelationalComposition DimensionModels AgentLanguage
open AgentLanguage.Refinement

variable {X I O M N V : Type*}

def Retains (H : X → N) (G : X → M) : Prop :=
  ∀ x z, H x = H z → G x = G z

/-- State observations include the original name and every required answer. -/
def tagged (a : Account X) (C : Contract X I O) (G : X → M) :=
  Contract.mk C.step (fun x => (G x, answers a C x))

/-- The canonical extension is defined even for infinite state or action types. -/
def repair (a : Account X) (C : Contract X I O) (G : X → M) (x : X) (w : List I) :=
  (tagged a C G).output (runWord C.step w x)

theorem repair_projects (a : Account X) (C : Contract X I O) (G : X → M) :
    ∃! p : Set.range (repair a C G) → Set.range G, Function.Surjective p ∧
      ∀ x, p (Set.rangeFactorization (repair a C G) x) = Set.rangeFactorization G x := by
  have keep : Retains (repair a C G) G :=
    fun _ _ e => congrArg Prod.fst (congrFun e [])
  obtain ⟨p,hp,e⟩ := projection keep
  refine ⟨p, ⟨hp,e⟩, ?_⟩
  rintro q ⟨_,hq⟩
  funext y
  obtain ⟨x,rfl⟩ := Set.rangeFactorization_surjective y
  exact (hq x).trans (e x).symm

theorem repair_exact (a : Account X) (C : Contract X I O) (G : X → M) :
    Exact a C (repair a C G) ∧ Retains (repair a C G) G := by
  constructor
  · apply (joint_iff _ _ _).mpr
    intro x z h
    exact ⟨congrArg Prod.snd (congrFun h []), fun i => funext fun w => congrFun h (i :: w)⟩
  · exact fun _ _ h => congrArg Prod.fst (congrFun h [])

theorem repair_minimal {a : Account X} {C : Contract X I O} {G : X → M} {H : X → N}
    (exactH : Exact a C H) (keep : Retains H G) :
    Retains H (repair a C G) := by
  intro x z h
  funext w
  induction w generalizing x z with
  | nil => exact Prod.ext (keep x z h) (((joint_iff _ _ _).mp exactH x z h).1)
  | cons i w ih => exact ih _ _ (((joint_iff _ _ _).mp exactH x z h).2 i)

theorem repair_le [Fintype X] {a : Account X} {C : Contract X I O} {G : X → M} {H : X → N}
    (exactH : Exact a C H) (keep : Retains H G) :
    size (repair a C G) ≤ size H := by
  obtain ⟨p,onto,_⟩ := projection (repair_minimal exactH keep)
  exact size_mono p onto

/-- An exact code is unchanged up to renaming. Conversely, if no old class
is split, the original code already realizes the whole specification. -/
theorem unchanged_iff (a : Account X) (C : Contract X I O) (G : X → M) :
    Retains G (repair a C G) ↔ Exact a C G := by
  refine ⟨?_, fun h => repair_minimal h (fun _ _ e => e)⟩
  intro h
  apply (joint_iff _ _ _).mpr
  intro x z e
  have same := h x z e
  exact ⟨congrArg Prod.snd (congrFun same []),
    fun i => congrArg Prod.fst (congrFun same [i])⟩

/-- The witness may expose a changed old code even if the physical answers
agree. Discarding that possibility would solve a different problem. -/
def Witness (a : Account X) (C : Contract X I O) (G : X → M) (x z : X) (w : List I) : Prop :=
  G x = G z ∧ repair a C G x w ≠ repair a C G z w

theorem witness_iff (a : Account X) (C : Contract X I O) (G : X → M) (x z : X) (w : List I) :
    Witness a C G x z w ↔ G x = G z ∧
      (G (runWord C.step w x) ≠ G (runWord C.step w z) ∨
       answers a C (runWord C.step w x) ≠ answers a C (runWord C.step w z)) := by
  simp only [Witness, repair, tagged, ne_eq, Prod.mk.injEq, not_and_or]

theorem split_iff (a : Account X) (C : Contract X I O) (G : X → M) (x z : X) :
    G x = G z ∧ repair a C G x ≠ repair a C G z ↔ ∃ w, Witness a C G x z w := by
  constructor
  · rintro ⟨e,ne⟩
    by_contra no
    apply ne
    funext w
    by_contra h
    exact no ⟨w,e,h⟩
  · rintro ⟨w,e,h⟩
    exact ⟨e,fun same => h (congrFun same w)⟩

/-- Initial labels include both the old name and all required present answers. -/
noncomputable def bound [Fintype X] (a : Account X) (C : Contract X I O) (G : X → M) :=
  Fintype.card X - size (rounds (tagged a C G) 0)

theorem bounded_split [Fintype X] (a : Account X) (C : Contract X I O) (G : X → M)
    (x z : X) :
    G x = G z ∧ repair a C G x ≠ repair a C G z ↔
      ∃ w, w.length ≤ bound a C G ∧ Witness a C G x z w := by
  constructor
  · rintro ⟨e,ne⟩
    obtain ⟨n,le,stop⟩ := terminates (tagged a C G)
    by_contra no
    apply ne
    apply funext
    apply (fixed _ _ stop x z).mp
    apply (horizon _ _ _ _).mpr
    intro w hw
    by_contra h
    exact no ⟨w, hw.trans le, e, h⟩
  · rintro ⟨w,_,h⟩
    exact (split_iff _ _ _ _ _).mpr ⟨w,h⟩

/-- Exactness and admissibility are separate. A perfect repair cannot make
an illegal transition legitimate by hiding it in a name. -/
theorem repaired_legal_iff (a : Account X) (C : Contract X I O) (G : X → M) :
    let H := repair a C G
    (∃ (b : Account (Set.range H)) (D : Contract (Set.range H) I O),
      Presents H a b ∧ Realizes C D (Set.rangeFactorization H) ∧ Legal b D) ↔ Legal a C := by
  constructor
  · rintro ⟨_,_,p,h,ok⟩
    exact (legal_iff p h).mpr ok
  · intro ok
    obtain ⟨⟨b,p,_⟩,D,h⟩ := (repair_exact a C G).1
    exact ⟨b,D,p,h,(legal_iff p h).mp ok⟩

theorem illegal_example :
    ∃ (a : Account Bool) (C : Contract Bool Unit Unit),
      Laws a ∧ Exact a C id ∧ ¬ Legal a C := by
  let C : Contract Bool Unit Unit := ⟨fun _ x => !x, fun _ => ()⟩
  refine ⟨silent Bool,C,silent_laws Bool,(joint_iff _ _ _).mpr ?_,?_⟩
  · intro x z eq
    change x = z at eq
    subst z
    exact ⟨rfl,fun _ => rfl⟩
  · intro legal
    have impossible : false = true := legal () false
    cases impossible

/-- A global sufficiency test only needs empty or one-letter challenges.
Longer words matter when diagnosing every particular pair that must split. -/
theorem one_step_failure (a : Account X) (C : Contract X I O) (G : X → M) :
    ¬ Exact a C G ↔ ∃ x z w, w.length ≤ 1 ∧ Witness a C G x z w := by
  constructor
  · intro fail
    by_contra no
    apply fail
    apply (joint_iff _ _ _).mpr
    intro x z same
    constructor
    · by_contra h
      exact no ⟨x, z, [], by simp, (witness_iff _ _ _ _ _ _).mpr ⟨same,Or.inr h⟩⟩
    · intro i
      by_contra h
      exact no ⟨x, z, [i], by simp, (witness_iff _ _ _ _ _ _).mpr ⟨same,Or.inl h⟩⟩
  · rintro ⟨x,z,w,_,e,h⟩ ok
    exact h (congrFun ((unchanged_iff _ _ _).mpr ok x z e) w)

/-! Executable diagnosis via the existing finite refinement learner.
The caller supplies a finite encoding of the answers. Its faithfulness is
an explicit premise, never inferred from successful finite search. -/

def Faithful (a : Account X) (C : Contract X I O) (R : X → V) : Prop :=
  ∀ x z, R x = R z ↔ answers a C x = answers a C z

def reading (G : X → M) (R : X → V) (x : X) (_ : Unit) := (G x, R x)

theorem encoded_word {a : Account X} {C : Contract X I O} {R : X → V}
    (faithful : Faithful a C R) (G : X → M) (x z : X) (w : List I) :
    signature C.step (reading G R) x w () = signature C.step (reading G R) z w () ↔
      repair a C G x w = repair a C G z w := by
  simp only [signature, reading, repair, tagged, Prod.mk.injEq, faithful _ _]

section Executable

variable [Fintype X] [DecidableEq I] [DecidableEq M] [DecidableEq V]

/-- A finite family of distinguishing words. Reuse it for all pairs. -/
def basis (F : I → X → X) (G : X → M) (R : X → V) (actions : List I) :=
  learn F (reading G R) actions (Fintype.card X) [[]]

theorem basis_complete {a : Account X} {C : Contract X I O} {R : X → V}
    (faithful : Faithful a C R) (G : X → M) {actions : List I}
    (all : ∀ i, i ∈ actions) (x z : X) :
    Same C.step (reading G R) (basis C.step G R actions) x z ↔
      repair a C G x = repair a C G z := by
  have complete := (learn_correct C.step (reading G R) all (Fintype.card X) [[]]
    (by simp) (Nat.le_add_left _ _)).2 x z
  rw [basis, complete]
  exact ⟨fun h => funext fun w => (encoded_word faithful G x z w).mp (congrFun (congrFun h w) ()),
    fun h => funext fun w => funext fun _ =>
      (encoded_word faithful G x z w).mpr (congrFun h w)⟩

/-- Only consider a missing distinction in the same old class. A returned
empty word is a genuine diagnostic, distinct from returning none. -/
def diagnose (F : I → X → X) (G : X → M) (R : X → V) (tests : List (List I))
    (x z : X) : Option (List I) :=
  if G x = G z then
    tests.find? (fun w => decide (signature F (reading G R) x w () ≠
      signature F (reading G R) z w ()))
  else none

omit [Fintype X] [DecidableEq I] in
/-- A positive answer is sound even for an incomplete list of tests. -/
theorem diagnose_sound {a : Account X} {C : Contract X I O} {R : X → V}
    (faithful : Faithful a C R) {G : X → M} {tests : List (List I)}
    {x z : X} {w : List I} (found : diagnose C.step G R tests x z = some w) :
    w ∈ tests ∧ Witness a C G x z w := by
  unfold diagnose at found
  split at found
  · rename_i old
    refine ⟨List.mem_of_find?_eq_some found, old, ?_⟩
    intro same
    have diff := List.find?_some found
    exact (of_decide_eq_true diff) ((encoded_word faithful G x z w).mpr same)
  · contradiction

/-- Exhaustive action coverage makes the pair diagnostic complete. -/
theorem diagnose_complete {a : Account X} {C : Contract X I O} {R : X → V}
    (faithful : Faithful a C R) (G : X → M) {actions : List I}
    (all : ∀ i, i ∈ actions) (x z : X) :
    (diagnose C.step G R (basis C.step G R actions) x z).isSome = true ↔
      G x = G z ∧ repair a C G x ≠ repair a C G z := by
  constructor
  · intro h
    obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp h
    exact (split_iff _ _ _ _ _).mpr ⟨w,(diagnose_sound faithful hw).2⟩
  · rintro ⟨e,ne⟩
    rw [diagnose, ite_eq_left e, List.find?_isSome]
    by_contra no
    apply ne
    apply (basis_complete faithful G all x z).mp
    intro w hw y
    by_contra diff
    exact no ⟨w,hw,decide_eq_true diff⟩

/-- A global executable check that does not require the learner. -/
def sufficient (F : I → X → X) (G : X → M) (R : X → V) (states : List X)
    (actions : List I) : Bool :=
  states.all fun x => states.all fun z =>
    decide (G x = G z → R x = R z ∧ ∀ i ∈ actions, G (F i x) = G (F i z))

omit [Fintype X] [DecidableEq I] in
theorem sufficient_iff {a : Account X} {C : Contract X I O} {R : X → V}
    (faithful : Faithful a C R) (G : X → M) {states : List X} {actions : List I}
    (completeX : ∀ x, x ∈ states) (completeI : ∀ i, i ∈ actions) :
    sufficient C.step G R states actions = true ↔ Exact a C G := by
  simp only [sufficient, List.all_eq_true, decide_eq_true_eq, faithful _ _, joint_iff]
  constructor
  · intro h x z same
    obtain ⟨eq,next⟩ := h x (completeX x) z (completeX z) same
    exact ⟨eq,fun i => next i (completeI i)⟩
  · intro h x _ z _ same
    exact ⟨(h x z same).1,fun i _ => (h x z same).2 i⟩

end Executable

/-- Admissibility uses its own edge oracle. It does not depend on the names. -/
def admissible (F : I → X → X) (edge : X → X → Bool) (states : List X)
    (actions : List I) : Bool :=
  states.all fun x => actions.all fun i => edge x (F i x)

theorem admissible_iff {a : Account X} {C : Contract X I O} {edge : X → X → Bool}
    (correct : ∀ x y, edge x y = true ↔ a.step x y) {states : List X} {actions : List I}
    (completeX : ∀ x, x ∈ states) (completeI : ∀ i, i ∈ actions) :
    admissible C.step edge states actions = true ↔ Legal a C := by
  simp only [admissible, List.all_eq_true, correct, Legal]
  exact ⟨fun h i x => h x (completeX x) i (completeI i),fun h x _ i _ => h i x⟩

namespace Example

/-- All physical answers agree. The old language distinguishes only state 3.
The deterministic operation is not assumed to be the entire step relation. -/
def uniform : Account (Fin 4) where
  step := fun _ _ => True
  energy := fun _ => 1
  source := fun _ => 1
  observer := fun _ => 0
  memory := fun _ => 0
  detected := fun _ _ => False
  tick := fun _ _ => False

def machine : Contract (Fin 4) Unit Unit :=
  ⟨fun _ i => ![1,2,3,3] i, fun _ => ()⟩
def old (i : Fin 4) : Bool := decide (i = 3)
def constant (_ : Fin 4) : Unit := ()

/-- Forgetting the old vocabulary is strictly easier than preserving it. -/
theorem forgetting :
    Laws uniform ∧ Legal uniform machine ∧ Exact uniform machine constant ∧
      ¬ Exact uniform machine old := by
  refine ⟨?_,fun _ _ => trivial,(joint_iff _ _ _).mpr ?_,?_⟩
  · constructor <;> simp [uniform]
  · exact fun _ _ _ => ⟨rfl,fun _ => rfl⟩
  · intro h
    have impossible := ((joint_iff _ _ _).mp h 1 2 (by decide +kernel)).2 ()
    exact (by decide +kernel : old (machine.step () 1) ≠ old (machine.step () 2)) impossible

/-- States 0 and 1 need two operations to expose the distinction, even though
some pair (1 and 2) already shows a global failure with one operation. -/
theorem two_steps :
    Faithful uniform machine constant ∧
    (∀ w : List Unit, w.length ≤ 1 → ¬ Witness uniform machine old 0 1 w) ∧
    diagnose machine.step old constant (basis machine.step old constant [()]) 0 1 =
      some [(),()] ∧
    Witness uniform machine old 0 1 [(),()] := by
  refine ⟨fun _ _ => iff_of_true rfl rfl,?_,by decide +kernel,?_⟩
  · intro w hw
    rcases w with _ | ⟨⟨⟩, _ | ⟨_,_⟩⟩
    · exact fun h => h.2 rfl
    · exact fun h => h.2 rfl
    · simp at hw
  · exact (witness_iff _ _ _ _ _ _).mpr ⟨by decide +kernel,Or.inl (by decide +kernel)⟩

end Example

#print axioms repair_projects
#print axioms repair_exact
#print axioms repair_minimal
#print axioms repair_le
#print axioms unchanged_iff
#print axioms witness_iff
#print axioms split_iff
#print axioms bounded_split
#print axioms repaired_legal_iff
#print axioms illegal_example
#print axioms one_step_failure
#print axioms encoded_word
#print axioms basis_complete
#print axioms diagnose_sound
#print axioms diagnose_complete
#print axioms sufficient_iff
#print axioms admissible_iff
#print axioms Example.forgetting
#print axioms Example.two_steps

end BoundaryAudit.Diagnosis
