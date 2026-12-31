import Modelos

/-!
Finite heterogeneous extension of BalanceJoin. Each interaction label
contributes one signed potential on the entire joint state. The total
potential belongs to the source share. Global transitions need not
project to isolated steps. No site or potential is required to exist.
-/
noncomputable section
namespace Colony
open DimensionModels

variable {I H : Type*} {S : I → Type*}
abbrev State (S : I → Type*) := ∀ i, S i

def record (A : ∀ i, Account (S i)) (m : (I → ℝ) → ℝ) (x : State S) :=
  m (fun i => (A i).memory (x i))

def marked (A : ∀ i, Account (S i)) (pulse : State S → State S → Prop) (x y : State S) :=
  (∃ i, (A i).detected (x i) (y i)) ∨ pulse x y

variable [Fintype I] [Fintype H]

def join (A : ∀ i, Account (S i)) (R : State S → State S → Prop)
    (U : H → State S → ℝ) (m : (I → ℝ) → ℝ) (pulse : State S → State S → Prop) :
    Account (State S) where
  step := R
  energy x := (∑ i, (A i).energy (x i)) + ∑ h, U h x
  source x := (∑ i, (A i).source (x i)) + ∑ h, U h x
  observer x := ∑ i, (A i).observer (x i)
  memory := record A m
  detected x y := R x y ∧ marked A pulse x y
  tick x y := R x y ∧ ((∃ i, (A i).tick (x i) (y i)) ∨ pulse x y)

def funded (A : ∀ i, Account (S i)) (U : H → State S → ℝ) : Prop :=
  ∀ x : State S, 0 < (∑ i, (A i).energy (x i)) + ∑ h, U h x ∧
    0 ≤ (∑ i, (A i).source (x i)) + ∑ h, U h x

def balanced (A : ∀ i, Account (S i)) (U : H → State S → ℝ) (x y : State S) : Prop :=
  (∑ i, ((A i).energy (y i) - (A i).energy (x i))) + (∑ h, (U h y - U h x)) = 0

def allowed (A : ∀ i, Account (S i)) (U : H → State S → ℝ) (m : (I → ℝ) → ℝ)
    (pulse : State S → State S → Prop) (x y : State S) : Prop :=
  balanced A U x y ∧ (marked A pulse x y → record A m x ≠ record A m y)

variable {A : ∀ i, Account (S i)} {R pulse : State S → State S → Prop}
    {U : H → State S → ℝ} {m : (I → ℝ) → ℝ}

theorem balance_iff (x y : State S) :
    (join A R U m pulse).energy x = (join A R U m pulse).energy y ↔ balanced A U x y := by
  simp only [join, balanced, Finset.sum_sub_distrib]
  constructor <;> intro h <;> linarith

theorem join_iff (laws : ∀ i, Laws (A i)) :
    Laws (join A R U m pulse) ↔
      funded A U ∧ ∀ x y, R x y → allowed A U m pulse x y := by
  constructor
  · intro h
    exact ⟨fun x => ⟨h.positive x, (h.shares x).1⟩,
      fun x y r => ⟨(balance_iff x y).mp (h.conservation x y r),
        fun d => (h.identification x y ⟨r,d⟩).2.2⟩⟩
  · rintro ⟨hf,hs⟩
    have hc : ∀ x y, R x y →
        (join A R U m pulse).energy x = (join A R U m pulse).energy y :=
      fun x y r => (balance_iff x y).mpr (hs x y r).1
    constructor
    · exact fun x y h => ⟨h.1, hc x y h.1, (hs x y h.1).2 h.2⟩
    · exact fun x => (hf x).1
    · intro x
      refine ⟨(hf x).2, Finset.sum_nonneg (fun i _ => ((laws i).shares (x i)).2.1), ?_⟩
      simp only [join]
      rw [add_right_comm, ← Finset.sum_add_distrib]
      exact congrArg (· + ∑ h, U h x)
        (Finset.sum_congr rfl fun i _ => ((laws i).shares (x i)).2.2)
    · exact hc
    · rintro x y ⟨r,t⟩
      refine ⟨r,?_⟩
      rcases t with ⟨i,d⟩ | b
      · exact Or.inl ⟨i,(laws i).relational _ _ d⟩
      · exact Or.inr b

/-- All admissible relations are subrelations of this one. -/
theorem maximal (laws : ∀ i, Laws (A i)) (hf : funded A U)
    (m : (I → ℝ) → ℝ) (pulse : State S → State S → Prop) :
    Laws (join A (allowed A U m pulse) U m pulse) ∧
    ∀ R, Laws (join A R U m pulse) → ∀ x y, R x y → allowed A U m pulse x y :=
  ⟨(join_iff laws).mpr ⟨hf,fun _ _ h => h⟩,
    fun _ h => ((join_iff laws).mp h).2⟩

end Colony
