import Principios.Representation

/-!
Signals relative to a question and to a family of permitted interventions.
Only codes actually emitted by the sender have a prescribed interpretation.
The action label and the receiver context are shared, independent inputs.
-/
namespace AgentLanguage
open Principios

variable {X Y V M A : Type*}

def runWord (F : A → X → X) : List A → X → X
  | [], x => x
  | a :: w, x => runWord F w (F a x)

def signature (F : A → X → X) (Q : X → Y → V) (x : X) (w : List A) : Y → V :=
  Q (runWord F w x)

theorem exactMessage (G : X → M) (Q : X → Y → V) :
    (∃! D : Set.range G → Y → V, ∀ x, Q x = D (Set.rangeFactorization G x)) ↔
      (∀ x z, G x = G z → ∀ y, Q x y = Q z y) := by
  rw [rangeReadout_iff]
  exact ⟨fun h x z e => congrFun (h x z e), fun h x z e => funext (h x z e)⟩

theorem stableMessage (G : X → M) (F : A → X → X) (Q : X → Y → V) :
    ((∃! D : Set.range G → Y → V, ∀ x, Q x = D (Set.rangeFactorization G x)) ∧
     (∀ a, ∃! U : Set.range G → Set.range G, ∀ x,
        Set.rangeFactorization G (F a x) = U (Set.rangeFactorization G x))) ↔
    (∀ x z, G x = G z → Q x = Q z ∧ ∀ a, G (F a x) = G (F a z)) := by
  constructor
  · rintro ⟨reader, step⟩ x z e
    exact ⟨(rangeReadout_iff G Q).mp reader x z e,
      fun a => (representedStep_iff G (F a)).mp (step a) x z e⟩
  · intro h
    exact ⟨(rangeReadout_iff G Q).mpr (fun x z e => (h x z e).1),
      fun a => (representedStep_iff G (F a)).mpr (fun x z e => (h x z e).2 a)⟩

theorem signatureClosed (F : A → X → X) (Q : X → Y → V) (x z : X)
    (e : signature F Q x = signature F Q z) :
    Q x = Q z ∧ ∀ a, signature F Q (F a x) = signature F Q (F a z) := by
  constructor
  · exact congrFun e []
  · intro a
    funext w
    exact congrFun e (a :: w)

theorem signatureMinimal (G : X → M) (F : A → X → X) (Q : X → Y → V)
    (h : ∀ x z, G x = G z → Q x = Q z ∧ ∀ a, G (F a x) = G (F a z)) :
    ∃! P : Set.range G → List A → Y → V,
      ∀ x, signature F Q x = P (Set.rangeFactorization G x) := by
  apply (rangeReadout_iff G (signature F Q)).mpr
  intro x z eq
  funext w
  induction w generalizing x z with
  | nil => exact (h x z eq).1
  | cons a w ih => exact ih (F a x) (F a z) ((h x z eq).2 a)

-- Both preparations have moment index 12. Reflecting their notches
-- puts their moments on opposite sides of the very same right arm.
theorem sameMomentInsufficient :
    ¬ ∃ D : ℕ → Ordering, ∀ m d : ℕ, 1 ≤ m → m ≤ 8 → 1 ≤ d → d ≤ 8 →
      D (m*d) = compare (m*(9-d)) 12 := by
  rintro ⟨D, h⟩
  have l : D 12 = .lt := h 2 6 (by decide) (by decide) (by decide) (by decide)
  have r : D 12 = .gt := h 3 4 (by decide) (by decide) (by decide) (by decide)
  exact absurd (l.symm.trans r) (by decide)

#print axioms exactMessage
#print axioms stableMessage
#print axioms signatureClosed
#print axioms signatureMinimal
#print axioms sameMomentInsufficient
end AgentLanguage
