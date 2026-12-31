import Principios.Minimalidad

/-! Exact tests on attainable parameters. The arithmetic comparison in the
paper supplies the separation and evaluation premises from external theorems.
No geometric or arithmetic correspondence is assumed globally in this file. -/
namespace ObservableTests

variable {X Y I V T : Type*} (p : X → Y) (F : X → X) (U : Y → Y)
    (Q : X → I → V) (L : Y → I → V)

theorem evolution (step : ∀ x, p (F x) = U (p x))
    (read : ∀ x i, Q x i = L (p x) i) (x : X) (n : ℕ) (i : I) :
    Q (F^[n] x) i = L (U^[n] (p x)) i := by
  rw [read, (Function.Semiconj.iterate_right (show Function.Semiconj p F U from step) n) x]

/-- Equality for every test recovers the parameter precisely when the
test family separates its attainable values. -/
theorem separates_iff (read : ∀ x i, Q x i = L (p x) i) :
    (∀ y ∈ Set.range p, ∀ z ∈ Set.range p, (∀ i, L y i = L z i) → y = z) ↔
    (∀ x w, (∀ i, Q x i = Q w i) ↔ p x = p w) := by
  constructor
  · intro sep x w
    constructor
    · intro h
      apply sep _ ⟨x, rfl⟩ _ ⟨w, rfl⟩
      intro i
      rw [← read, ← read, h i]
    · intro h i
      rw [read, read, h]
  · rintro h _ ⟨x, rfl⟩ _ ⟨w, rfl⟩ eq
    apply (h x w).mp
    intro i
    rw [read, read, eq i]

theorem least_record (read : ∀ x i, Q x i = L (p x) i)
    (sep : ∀ y ∈ Set.range p, ∀ z ∈ Set.range p, (∀ i, L y i = L z i) → y = z)
    (R : X → T) (suff : ∀ x w, R x = R w → ∀ i, Q x i = Q w i) :
    ∃! h : Set.range R → Y, ∀ x, p x = h (Set.rangeFactorization R x) := by
  apply (Principios.rangeReadout_iff _ _).mpr
  intro x w he
  exact ((separates_iff p Q L read).mp sep x w).mp (suff x w he)

end ObservableTests
