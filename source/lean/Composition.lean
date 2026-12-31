import Language

/-!
# Contracts under synchronous composition

A contract specifies a transformation for each admissible input and a
readable output. The types need no coordinates, metric, clock or agent ID.
The output type may itself be a family of answers indexed by queries.
All components sample the *old* outputs before any component updates.
-/
namespace RelationalComposition

open AgentLanguage

variable {X Y M N R I J O P E : Type*}

structure Contract (X I O : Type*) where
  step : I → X → X
  output : X → O

/-- Local obligations. The record translates physical steps into steps on
records, and the reader recovers the visible output on every reached code. -/
structure Realizes (C : Contract X I O) (D : Contract M I O) (G : X → M) : Prop where
  step : ∀ i x, G (C.step i x) = D.step i (G x)
  read : ∀ x, C.output x = D.output (G x)

/-- Section 6 applied to a family of transformations. An update and reader
need only be defined on attained records. No choice of a hidden state is
required at the receiving end after the tables have been fixed. -/
theorem realizable_iff (C : Contract X I O) (G : X → M) :
    (∃ D : Contract (Set.range G) I O, Realizes C D (Set.rangeFactorization G)) ↔
      ∀ x z, G x = G z →
        C.output x = C.output z ∧ ∀ i, G (C.step i x) = G (C.step i z) := by
  constructor
  · rintro ⟨D,h⟩ x z eq
    have same : Set.rangeFactorization G x = Set.rangeFactorization G z :=
      Subtype.ext eq
    refine ⟨by rw [h.read x, h.read z, same], ?_⟩
    intro i
    exact congrArg Subtype.val
      ((h.step i x).trans ((congrArg (D.step i) same).trans (h.step i z).symm))
  · intro h
    obtain ⟨L,hL,_⟩ := (Principios.rangeReadout_iff G C.output).mpr
      (fun x z e => (h x z e).1)
    have updates (i : I) := (Principios.representedStep_iff G (C.step i)).mpr
      (fun x z e => (h x z e).2 i)
    let U := fun i => Classical.choose (updates i).exists
    exact ⟨⟨U,L⟩,fun i => Classical.choose_spec (updates i).exists,hL⟩

variable {C : Contract X I O} {D : Contract M I O} {G : X → M}

/-- The record after any finite run is the result of the run on records. -/
theorem Realizes.run (h : Realizes C D G) (w : List I) (x : X) :
    G (runWord C.step w x) = runWord D.step w (G x) := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => rw [runWord, runWord, ih, h.step]

/-- Apply also to each prefix to recover every intermediate reading. -/
theorem Realizes.observe (h : Realizes C D G) (w : List I) (x : X) :
    C.output (runWord C.step w x) = D.output (runWord D.step w (G x)) := by
  rw [h.read, h.run]

/-- Successive layers of representation compose by function composition. -/
theorem Realizes.trans {K : Contract R I O} {H : M → R}
    (h : Realizes C D G) (k : Realizes D K H) :
    Realizes C K (H ∘ G) where
  step i x := (congrArg H (h.step i x)).trans (k.step i (G x))
  read x := (h.read x).trans (k.read (G x))

/-- An internal controller can use a current reading and a shared input.
An autonomous feedback loop is the special case E = Unit. -/
def Contract.feedback (C : Contract X I O) (control : E → O → I) : Contract X E O where
  step e x := C.step (control e (C.output x)) x
  output := C.output

theorem Realizes.feedback (h : Realizes C D G) (control : E → O → I) :
    Realizes (C.feedback control) (D.feedback control) G where
  step e x := (h.step (control e (C.output x)) x).trans
    (congrArg (fun o => D.step (control e o) (G x)) (h.read x))
  read := h.read

/-- A synchronous connection may route either visible output to either
component. All inputs are chosen before either state changes. -/
def Contract.link (C : Contract X I O) (B : Contract Y J P)
    (wire : E → O → P → I × J) : Contract (X × Y) E (O × P) where
  step e s :=
    let inputs := wire e (C.output s.1) (B.output s.2)
    (C.step inputs.1 s.1, B.step inputs.2 s.2)
  output s := (C.output s.1, B.output s.2)

variable {B : Contract Y J P} {K : Contract N J P} {H : Y → N}

/-- The product record suffices for arbitrary readable coupling, including
two-way feedback. The resulting object can be linked again. -/
theorem Realizes.link (h : Realizes C D G) (k : Realizes B K H)
    (wire : E → O → P → I × J) :
    Realizes (C.link B wire) (D.link K wire) (Prod.map G H) where
  step e s := by
    let inputs := wire e (C.output s.1) (B.output s.2)
    have same : inputs = wire e (D.output (G s.1)) (K.output (H s.2)) :=
      congr (congrArg (wire e) (h.read s.1)) (k.read s.2)
    have localSteps := congr (congrArg Prod.mk (h.step inputs.1 s.1)) (k.step inputs.2 s.2)
    exact localSteps.trans (congrArg
      (fun p : I × J => (D.step p.1 (G s.1), K.step p.2 (H s.2))) same)
  read s := congr (congrArg Prod.mk (h.read s.1)) (k.read s.2)

/-- One-way cascade. The downstream input depends on the shared command
and the upstream reading before this step. -/
def Contract.cascade (C : Contract X I O) (B : Contract Y J P)
    (route : I → O → J) : Contract (X × Y) I (O × P) :=
  C.link B (fun i o _ => (i,route i o))

theorem Realizes.cascade (h : Realizes C D G) (k : Realizes B K H)
    (route : I → O → J) :
    Realizes (C.cascade B route) (D.cascade K route) (Prod.map G H) :=
  h.link k (fun i o _ => (i,route i o))

/-- The observable consequence, with no bound on the number of rounds. -/
theorem Realizes.link_observe (h : Realizes C D G) (k : Realizes B K H)
    (wire : E → O → P → I × J) (w : List E) (s : X × Y) :
    (C.link B wire).output (runWord (C.link B wire).step w s) =
      (D.link K wire).output
        (runWord (D.link K wire).step w (Prod.map G H s)) :=
  (h.link k wire).observe w s

namespace Hidden

/-- The left component keeps a private bit and exposes a constant.
The right component displays the last bit it was sent. -/
def source : Contract Bool Unit Unit := ⟨fun _ x => x, fun _ => ()⟩
def erased : Contract Unit Unit Unit := ⟨fun _ x => x, id⟩
def display : Contract Bool Bool Bool := ⟨fun i _ => i, id⟩

theorem locals :
    Realizes source erased (fun _ => ()) ∧ Realizes display display id :=
  ⟨⟨fun _ _ => rfl, fun _ => rfl⟩, ⟨fun _ _ => rfl, fun _ => rfl⟩⟩

/-- This connection bypasses the advertised output of the left component.
The private bit becomes the input of the right component. -/
def leak : Contract (Bool × Bool) Unit (Unit × Bool) where
  step i s := (source.step i s.1, display.step s.1 s.2)
  output s := (source.output s.1, display.output s.2)

def record : Bool × Bool → Unit × Bool := Prod.map (fun _ => ()) id

/-- Both local records are exact in isolation, yet no function of their
pair predicts even the first output of the hidden connection. -/
theorem no_next_reader :
    ¬ ∃ L : Unit × Bool → Unit × Bool,
        ∀ s, leak.output (runWord leak.step [()] s) = L (record s) := by
  rintro ⟨L,ok⟩
  have f : ((),false) = L ((),false) := ok (false,false)
  have t : ((),true) = L ((),false) := ok (true,false)
  exact Bool.false_ne_true (congrArg Prod.snd (f.trans t.symm))

theorem no_realization :
    ¬ ∃ D : Contract (Unit × Bool) Unit (Unit × Bool), Realizes leak D record := by
  rintro ⟨D,h⟩
  exact no_next_reader ⟨fun r => D.output (runWord D.step [()] r),h.observe [()]⟩

end Hidden

#print axioms realizable_iff
#print axioms Realizes.run
#print axioms Realizes.observe
#print axioms Realizes.trans
#print axioms Realizes.feedback
#print axioms Realizes.link
#print axioms Realizes.cascade
#print axioms Realizes.link_observe
#print axioms Hidden.locals
#print axioms Hidden.no_next_reader
#print axioms Hidden.no_realization
end RelationalComposition
