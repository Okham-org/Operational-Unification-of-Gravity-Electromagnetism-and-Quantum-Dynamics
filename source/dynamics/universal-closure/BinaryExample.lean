import Universal
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/-!
The unary binary interpreter used by the finite diagnostic. Numbering
the two states by false and true turns each transition or readout table
into a pair of bits. The proof concerns every finite input word.
-/
namespace BinaryExample
open RelationalComposition Universal

abbrev Table := Bool × Bool
abbrev Program := Table × Table
abbrev State := Program × Bool
abbrev Triple := Bool × Bool × Bool

def get (t : Table) (s : Bool) : Bool := if s then t.2 else t.1

def machine : Contract State Unit Bool where
  step _ s := (s.1, get s.1.1 s.2)
  output s := get s.1.2 s.2

def prefix3 (s : State) : Triple :=
  (behavior machine s [], behavior machine s [()], behavior machine s [(),()])

def shift : Contract Triple Unit Bool where
  step _ t := (t.2.1, t.2.2, t.2.1)
  output t := t.1

theorem counts : Fintype.card Program = 16 ∧ Fintype.card State = 32 := by
  simp [Program, State, Table]

theorem third_step (t : Table) (s : Bool) :
    get t (get t (get t s)) = get t s := by
  rcases t with ⟨a,b⟩
  cases a <;> cases b <;> cases s <;> rfl

theorem reduction : Realizes machine shift prefix3 := by
  constructor
  · intro _ s
    exact Prod.ext rfl (Prod.ext rfl (congrArg (get s.1.2) (third_step s.1.1 s.2)))
  · intro _
    rfl

theorem all_words_iff (s t : State) :
    behavior machine s = behavior machine t ↔ prefix3 s = prefix3 t := by
  constructor
  · intro h
    unfold prefix3
    rw [h]
  · intro h
    funext w
    exact (reduction.observe w s).trans
      ((congrArg (behavior shift · w) h).trans (reduction.observe w t).symm)

theorem short_counts :
    (Finset.univ.image machine.output).card = 2 ∧
    (Finset.univ.image (fun s => (machine.output s, behavior machine s [()]))).card = 4 := by
  decide

theorem two_fail :
    ∃ s t : State, behavior machine s [] = behavior machine t [] ∧
      behavior machine s [()] = behavior machine t [()] ∧
      behavior machine s [(),()] ≠ behavior machine t [(),()] := by
  exact ⟨(((true,true),(false,true)),false), (((true,false),(false,true)),false),
    rfl, rfl, by decide⟩

def six : Finset Triple :=
  {(false,false,false), (true,true,true), (false,true,true),
   (true,false,false), (false,true,false), (true,false,true)}

theorem exact_six : Finset.univ.image prefix3 = six := by decide

theorem six_size : six.card = 6 := by decide

theorem classes : (Finset.univ.image prefix3).card = 6 := by
  rw [exact_six, six_size]

/-- Eliminate both unreachable triples, retaining a genuine receiver
whose entire state type consists of precisely the six attainable codes. -/
theorem six_suffice :
    ∃ D, Realizes machine D (Set.rangeFactorization prefix3) := by
  apply (realizable_iff machine prefix3).mpr
  intro x y e
  constructor
  · exact congrArg Prod.fst e
  · intro i
    rw [reduction.step i x, reduction.step i y, e]

/-- Any exact deterministic receiver must use at least six attained
codes. This bounds the image size, including for infinite code types. -/
theorem six_needed {M : Type*} [DecidableEq M] {D : Contract M Unit Bool}
    {G : State → M} (h : Realizes machine D G) :
    6 ≤ (Finset.univ.image G).card := by
  let read3 (m : M) : Triple :=
    (behavior D m [], behavior D m [()], behavior D m [(),()])
  have factors : prefix3 = read3 ∘ G := by
    funext s
    exact Prod.ext (h.observe [] s) (Prod.ext (h.observe [()] s) (h.observe [(),()] s))
  rw [← classes, factors, ← Finset.image_image]
  exact Finset.card_image_le

end BinaryExample
