import Mathlib

/-! What a deterministic rule can extract from an exchange under relabelling.
Equivariance means that exchanging the names of the systems also exchanges
the names in the answer. No preference for an absolute label is supplied. -/
namespace ExchangeSymmetry

variable {X E A : Type}

/-- X may include the entire interaction history and the current rule. -/
def evolve (step : X → E → X) (x : X) (events : ℕ → E) : ℕ → X
  | 0 => x
  | n+1 => step (evolve step x events n) (events n)

theorem symmetric_run (swapX : X → X) (swapE : E → E)
    (step : X → E → X) (x : X) (events : ℕ → E)
    (start : swapX x = x) (inputs : ∀ i, swapE (events i) = events i)
    (commute : ∀ y e, swapX (step y e) = step (swapX y) (swapE e))
    (n : ℕ) : swapX (evolve step x events n) = evolve step x events n := by
  induction n with
  | zero => exact start
  | succ n ih => rw [evolve, commute, ih, inputs]

/-- At a symmetric state, a legal output has to be fixed too.
In particular there is no deterministic choice between swapped alternatives
unless some other information breaks the symmetry. -/
theorem fixed_answer (swapX : X → X) (swapA : A → A) (answer : X → A)
    (equiv : ∀ x, answer (swapX x) = swapA (answer x))
    {x : X} (hx : swapX x = x) : swapA (answer x) = answer x := by
  rw [← equiv, hx]

theorem no_binary_choice (swapX : X → X) (swapE : E → E)
    (step : X → E → X) (x : X) (events : ℕ → E)
    (start : swapX x = x) (inputs : ∀ i, swapE (events i) = events i)
    (commute : ∀ y e, swapX (step y e) = step (swapX y) (swapE e))
    (n : ℕ) (answer : X → Option Bool)
    (equiv : ∀ y, answer (swapX y) = (answer y).map Bool.not) :
    answer (evolve step x events n) = none := by
  have h := fixed_answer swapX (Option.map Bool.not) answer equiv
    (symmetric_run swapX swapE step x events start inputs commute n)
  cases hv : answer (evolve step x events n) with
  | none => rfl
  | some a => rw [hv] at h; cases a <;> contradiction

/-- Two amounts arrive. An action retains one transmission. True denotes
the first one. The same transition law supports either objective below. -/
abbrev Amounts := ℕ × ℕ
def retained (p : Amounts) (a : Bool) : ℕ := if a then p.1 else p.2
def larger (p : Amounts) : Option Bool :=
  if p.1 = p.2 then none else some (decide (p.2 < p.1))
def smaller (p : Amounts) := larger p.swap

theorem retained_equivariant (p : Amounts) (a : Bool) :
    retained p.swap (!a) = retained p a := by
  cases a <;> rfl

theorem larger_equivariant (p : Amounts) :
    larger p.swap = (larger p).map Bool.not := by
  rcases p with ⟨x,y⟩
  rcases lt_trichotomy x y with h|h|h
  · simp [larger, h, h.ne, h.ne', not_lt.mpr h.le]
  · simp [larger, h]
  · simp [larger, h, h.ne, h.ne', not_lt.mpr h.le]

theorem smaller_equivariant (p : Amounts) :
    smaller p.swap = (smaller p).map Bool.not :=
  larger_equivariant p.swap

/-- A disparity permits a strict choice. Equivariance does not determine
whether to maximise retained quantity or minimise occupied capacity. -/
theorem opposite_criteria (p : Amounts) (h : p.1 ≠ p.2) :
    ∃ a : Bool, larger p = some a ∧ smaller p = some (!a) ∧
      retained p a = max p.1 p.2 ∧ retained p (!a) = min p.1 p.2 ∧
      retained p (!a) < retained p a := by
  rw [smaller, larger_equivariant]
  rcases lt_or_gt_of_ne h with lt|gt
  · exact ⟨false, by simp [larger, h, not_lt.mpr lt.le, retained,
      max_eq_right lt.le, min_eq_left lt.le, lt]⟩
  · exact ⟨true, by simp [larger, h, gt, retained,
      max_eq_left gt.le, min_eq_right gt.le]⟩

#print axioms symmetric_run
#print axioms fixed_answer
#print axioms no_binary_choice
#print axioms retained_equivariant
#print axioms larger_equivariant
#print axioms smaller_equivariant
#print axioms opposite_criteria
end ExchangeSymmetry
