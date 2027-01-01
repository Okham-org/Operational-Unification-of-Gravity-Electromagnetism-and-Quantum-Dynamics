import Revision
import ArmEcho

/-! What the second observation changes for the actual pendulum feedback map. -/
namespace ArmRevision
open ExchangeRevision ArmProjection ArmFeedback Real

variable {X : Type}
def once (x y u v : X) := u = x ∧ v = y
def both (x y : X) := insertEdge (once x y) y x

theorem cycle_revision {x y : X} (ne : x ≠ y) :
    (∀ f : X → Prop, conserved (once x y) f → conserved (both x y) f) ∧
    (∃ p : X → Prop, persistent (once x y) p ∧ ¬ persistent (both x y) p) ∧
    (∀ p : X → Prop, persistent (both x y) p ↔ (p x ↔ p y)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f inv
    exact (update_conserved f).mpr ⟨inv, (inv _ _ ⟨rfl,rfl⟩).symm⟩
  · refine ⟨fun z => z = y, ?_, ?_⟩
    · rintro u v ⟨rfl,rfl⟩ h
      rfl
    · intro h
      exact ne (h _ _ (.inr ⟨rfl,rfl⟩) rfl)
  · intro p
    rw [both, update_persistent]
    constructor
    · exact fun h => ⟨h.1 _ _ ⟨rfl,rfl⟩, h.2⟩
    · intro h
      refine ⟨?_, h.mpr⟩
      rintro u v ⟨rfl,rfl⟩
      exact h.mp

theorem all_later {f : X → X} {x y : X} (step : f x = y) (back : f y = x) (n : ℕ) :
    both x y (f^[n] x) (f^[n+1] x) := by
  induction n with
  | zero => exact .inl ⟨rfl, step⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply' f (n+1)]
    rcases ih with ⟨_, e⟩ | ⟨_, e⟩
    · exact .inr ⟨e, by rw [e, back]⟩
    · exact .inl ⟨e, by rw [e, step]⟩

theorem arm_return (σ : ℝ) :
    let T := selfStep (radius σ)
    let x := record σ (π/6)
    let y := T x
    T y = x ∧
    (∀ f : Pair → Prop, conserved (once x y) f → conserved (both x y) f) ∧
    (∃ p : Pair → Prop, persistent (once x y) p ∧ ¬ persistent (both x y) p) ∧
    (∀ p : Pair → Prop, persistent (both x y) p ↔ (p x ↔ p y)) ∧
    (∀ n : ℕ, both x y (T^[n] x) (T^[n+1] x)) := by
  dsimp only
  obtain ⟨ne, step, back⟩ := ArmEcho.two_cycle σ
  rw [step]
  obtain ⟨a,b,c⟩ := cycle_revision ne
  exact ⟨back, a, b, c, all_later step back⟩

#print axioms cycle_revision
#print axioms all_later
#print axioms arm_return
end ArmRevision
