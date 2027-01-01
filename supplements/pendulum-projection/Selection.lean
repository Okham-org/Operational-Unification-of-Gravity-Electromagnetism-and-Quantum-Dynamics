import Mathlib

/-! Policy selection from observed transitions. The selector only sees
the surviving candidates. A run uses the actual successor as its next
observation. The true index is a witness in the proof, never a selector input. -/
namespace ArmSelection

structure Library (H X A : Type) where
  model : H → X → A → X
  policy : H → X → A
  select : Finset H → H
  valid : ∀ s, s.Nonempty → select s ∈ s

namespace Library
variable {H X A : Type} [DecidableEq X] (L : Library H X A)

def action (p : Finset H × X) := L.policy (L.select p.1) p.2

def step (actual : X → A → X) (p : Finset H × X) : Finset H × X :=
  let a := L.action p
  let y := actual p.2 a
  (p.1.filter fun h => L.model h p.2 a = y, y)

variable (actual : X → A → X) (goal : X → X → Prop) [DecidableRel goal]

def failures (p : Finset H × X) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (if goal p.2 (L.step actual p).2 then 0 else 1) +
      failures (L.step actual p) n

theorem retained {h : H} (exactModel : L.model h = actual)
    {p : Finset H × X} (alive : h ∈ p.1) : h ∈ (L.step actual p).1 := by
  exact Finset.mem_filter.mpr ⟨alive, by rw [exactModel]⟩

omit [DecidableRel goal] in
/-- If the selected policy meets the goal under its own model, an
observed goal failure strictly reduces the candidate set. -/
theorem progress (p : Finset H × X) (h : p.1.Nonempty)
    (works : ∀ i ∈ p.1, ∀ x, goal x (L.model i x (L.policy i x)))
    (bad : ¬ goal p.2 (L.step actual p).2) :
    (L.step actual p).1.card < p.1.card := by
  have sel := L.valid p.1 h
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, fun back => bad ?_⟩
  have e := (Finset.mem_filter.mp (back sel)).2
  have g := works _ sel p.2
  change goal p.2 (L.model (L.select p.1) p.2 (L.action p)) at g
  rw [e] at g
  exact g

/-- For every horizon, at most m - 1 failed transitions from m models.
The statement does not require identification of a unique survivor. -/
theorem mistake_bound (truth : H) (exactModel : L.model truth = actual)
    (n : ℕ) (p : Finset H × X) (alive : truth ∈ p.1)
    (works : ∀ i ∈ p.1, ∀ x, goal x (L.model i x (L.policy i x))) :
    L.failures actual goal p n + 1 ≤ p.1.card := by
  induction n generalizing p with
  | zero => exact Finset.card_pos.mpr ⟨truth, alive⟩
  | succ n ih =>
    have sub : (L.step actual p).1 ⊆ p.1 := Finset.filter_subset _ _
    have tail := ih (L.step actual p) (L.retained actual exactModel alive)
      (fun i hi => works i (sub hi))
    rw [failures]
    split
    · have h := Finset.card_le_card sub
      omega
    · rename_i bad
      have h := L.progress actual goal p ⟨truth,alive⟩ works bad
      omega

end Library

/-- Identical initial observations can hide two incompatible first actions.
A trial reveals whether the action matched the hidden Boolean. -/
theorem no_safe_first : ¬ ∃ a : Bool, ∀ h : Bool, (a == h) = true := by
  decide

#print axioms Library.retained
#print axioms Library.progress
#print axioms Library.mistake_bound
#print axioms no_safe_first
end ArmSelection
