import Composition

/-!
# Exact synchronous coupling with private inputs

Both components receive commands sampled from the old pair of states.
A controller may inspect those states in full. Its commands need only agree
up to their effect on the pair of retained records. Inputs, state spaces
and output types need not be finite. This file concerns deterministic
observation. Physical admissibility of each update is a separate premise.
-/
namespace ObservableJoin

open RelationalComposition AgentLanguage

variable {X Y M N I J O P E : Type*}

def effect (C : Contract X I O) (B : Contract Y J P) (s : X × Y) (u : I × J) : X × Y :=
  (C.step u.1 s.1, B.step u.2 s.2)

def coupled (C : Contract X I O) (B : Contract Y J P)
    (wire : E → X × Y → I × J) : Contract (X × Y) E (O × P) where
  step e s := effect C B s (wire e s)
  output s := (C.output s.1, B.output s.2)

def Stable (D : Contract M I O) (K : Contract N J P)
    (r : X × Y → M × N) (wire : E → X × Y → I × J) : Prop :=
  ∀ s t, r s = r t → ∀ e, effect D K (r s) (wire e s) = effect D K (r s) (wire e t)

variable {C : Contract X I O} {B : Contract Y J P}
  {D : Contract M I O} {K : Contract N J P} {G : X → M} {H : Y → N}

theorem transport (h : Realizes C D G) (k : Realizes B K H) (s : X × Y) (u : I × J) :
    Prod.map G H (effect C B s u) = effect D K (Prod.map G H s) u :=
  Prod.ext (h.step u.1 s.1) (k.step u.2 s.2)

theorem read_pair (h : Realizes C D G) (k : Realizes B K H)
    (wire : E → X × Y → I × J) (s : X × Y) :
    (coupled C B wire).output s = (D.output (G s.1), K.output (H s.2)) :=
  Prod.ext (h.read s.1) (k.read s.2)

/-- A reduced contract on attained joint records exists precisely when
the commands selected within each fibre induce equal reduced successors. -/
theorem exact_iff (h : Realizes C D G) (k : Realizes B K H)
    (wire : E → X × Y → I × J) :
    (∃ L, Realizes (coupled C B wire) L (Set.rangeFactorization (Prod.map G H))) ↔
      Stable D K (Prod.map G H) wire := by
  rw [realizable_iff]
  constructor
  · intro ok s t eq e
    have same := (ok s t eq).2 e
    change Prod.map G H (effect C B s (wire e s)) =
      Prod.map G H (effect C B t (wire e t)) at same
    rw [transport h k, transport h k, ← eq] at same
    exact same
  · intro ok s t eq
    constructor
    · rw [read_pair h k, read_pair h k]
      exact congrArg (fun r : M × N => (D.output r.1,K.output r.2)) eq
    · intro e
      change Prod.map G H (effect C B s (wire e s)) =
        Prod.map G H (effect C B t (wire e t))
      rw [transport h k, transport h k, ← eq]
      exact ok s t eq e

/-- A representative of each attained record lets the controller itself
be reduced, preserving the original component implementations D and K.
For surjective records every pair is attained. -/
theorem controller_iff (h : Realizes C D G) (k : Realizes B K H)
    (g : Function.Surjective G) (f : Function.Surjective H)
    (wire : E → X × Y → I × J) :
    (∃ route : E → M × N → I × J,
      Realizes (coupled C B wire) (coupled D K route) (Prod.map G H)) ↔
      Stable D K (Prod.map G H) wire := by
  constructor
  · rintro ⟨route,ok⟩ s t eq e
    have same := (ok.step e s).trans
      ((congrArg ((coupled D K route).step e) eq).trans (ok.step e t).symm)
    change Prod.map G H (effect C B s (wire e s)) =
      Prod.map G H (effect C B t (wire e t)) at same
    rw [transport h k, transport h k, ← eq] at same
    exact same
  · intro ok
    let pick : M × N → X × Y :=
      fun r => (Classical.choose (g r.1), Classical.choose (f r.2))
    have section_eq (r : M × N) : Prod.map G H (pick r) = r :=
      Prod.ext (Classical.choose_spec (g r.1)) (Classical.choose_spec (f r.2))
    refine ⟨fun e r => wire e (pick r), ⟨?_,read_pair h k wire⟩⟩
    intro e s
    exact (transport h k s (wire e s)).trans
      (ok s (pick (Prod.map G H s)) (section_eq _).symm e)

/-- When the two retained receivers together separate their inputs, the
controller must choose the very same commands on equal records. -/
theorem separating_iff (D : Contract M I O) (K : Contract N J P)
    (r : X × Y → M × N) (wire : E → X × Y → I × J)
    (sep : ∀ s, Function.Injective (effect D K (r s))) :
    Stable D K r wire ↔ ∀ s t, r s = r t → ∀ e, wire e s = wire e t := by
  constructor
  · exact fun ok s t eq e => sep s (ok s t eq e)
  · intro ok s t eq e
    exact congrArg (effect D K (r s)) (ok s t eq e)

/-- The visible-output controller from the base article always passes.
It can use both current outputs, including under two-way feedback. -/
theorem visible (h : Realizes C D G) (k : Realizes B K H)
    (wire : E → O → P → I × J) :
    Stable D K (Prod.map G H) (fun e s => wire e (C.output s.1) (B.output s.2)) := by
  intro s t eq e
  apply congrArg (effect D K (Prod.map G H s))
  dsimp only
  rw [h.read, h.read, k.read, k.read]
  exact congrArg (fun r : M × N => wire e (D.output r.1) (K.output r.2)) eq

/-- A one-step test characterizes preservation of both records at every
finite horizon. Requiring only displayed outputs could be weaker. -/
theorem words_iff (h : Realizes C D G) (k : Realizes B K H)
    (wire : E → X × Y → I × J) :
    (∀ s t, Prod.map G H s = Prod.map G H t → ∀ w : List E,
       Prod.map G H (runWord (coupled C B wire).step w s) =
         Prod.map G H (runWord (coupled C B wire).step w t)) ↔
      Stable D K (Prod.map G H) wire := by
  constructor
  · intro words s t eq e
    have same := words s t eq [e]
    change Prod.map G H (effect C B s (wire e s)) =
      Prod.map G H (effect C B t (wire e t)) at same
    rw [transport h k, transport h k, ← eq] at same
    exact same
  · intro ok s t eq w
    obtain ⟨L,exactL⟩ := (exact_iff h k wire).mpr ok
    have same : Set.rangeFactorization (Prod.map G H) s =
        Set.rangeFactorization (Prod.map G H) t := Subtype.ext eq
    exact congrArg Subtype.val ((exactL.run w s).trans
      ((congrArg (runWord L.step w) same).trans (exactL.run w t).symm))

/-- The left private bit is sent twice, once modified by a public bit.
A right receiver reading parity uses both wires. A receiver copying the
first command instead exposes the hidden bit after just one round. -/
def parity : Contract Bool (Bool × Bool) Bool :=
  ⟨fun i _ => Bool.xor i.1 i.2, id⟩

def firstBit : Contract Bool (Bool × Bool) Bool := ⟨fun i _ => i.1, id⟩

def privateWire (e : Bool) (s : Bool × Bool) : Unit × (Bool × Bool) :=
  ((), s.1, Bool.xor s.1 e)

open RelationalComposition.Hidden

theorem private_distinct :
    record (false,false) = record (true,false) ∧
    privateWire true (false,false) ≠ privateWire true (true,false) := by
  exact ⟨rfl, fun eq => Bool.false_ne_true (congrArg (fun x => x.2.1) eq)⟩

theorem parity_stable : Stable erased parity record privateWire := by
  intro s t _ e
  rcases s with ⟨x,a⟩
  rcases t with ⟨y,b⟩
  cases x <;> cases y <;> cases e <;> rfl

theorem parity_exact :
    ∃ L, Realizes (coupled source parity privateWire) L (Set.rangeFactorization record) :=
  (exact_iff locals.1 (show Realizes parity parity id from ⟨fun _ _ => rfl, fun _ => rfl⟩)
    privateWire).mpr parity_stable

theorem first_fails :
    ¬ ∃ L, Realizes (coupled source firstBit privateWire) L (Set.rangeFactorization record) := by
  intro exactL
  have bad := (exact_iff locals.1
    (show Realizes firstBit firstBit id from ⟨fun _ _ => rfl, fun _ => rfl⟩)
    privateWire).mp exactL (false,false) (true,false) private_distinct.1 true
  exact Bool.false_ne_true (congrArg Prod.snd bad)

end ObservableJoin
