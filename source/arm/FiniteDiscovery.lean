import Continuations

/-! A finite observation horizon for a known finite state space.
The argument counts distinct truncated continuation languages.
Testing all words up to the bound is a finite operation when the alphabet
is finite and the states can be prepared and probed repeatedly. -/
namespace ArmContinuations
namespace Discovery

variable {X A : Type} (T : System X A)

def record (n : ℕ) (x : X) (w : List A) : Prop :=
  w.length ≤ n ∧ language T x w

def Stable (n : ℕ) : Prop :=
  ∀ x y, record T n x = record T n y → record T (n+1) x = record T (n+1) y

theorem agree (n : ℕ) (x y : X) :
    record T n x = record T n y ↔
      ∀ w : List A, w.length ≤ n → (language T x w ↔ language T y w) := by
  constructor
  · intro h w hw
    simpa [record, hw] using Iff.of_eq (congrFun h w)
  · intro h
    funext w
    exact propext ⟨fun p => ⟨p.1, (h w p.1).mp p.2⟩,
      fun p => ⟨p.1, (h w p.1).mpr p.2⟩⟩

/-- A single unchanged refinement certifies agreement at every future depth. -/
theorem stabilized {n : ℕ} (h : Stable T n) (x y : X)
    (e : record T n x = record T n y) : language T x = language T y := by
  funext w
  induction w generalizing x y with
  | nil => simp [language]
  | cons a w ih =>
    have p := (agree T (n+1) x y).mp (h x y e)
    have one := p [a] (by simp)
    cases hx : T x a <;> cases hy : T y a <;>
      simp [language, hx, hy] at one ⊢
    rename_i x' y'
    apply Iff.of_eq
    apply ih
    rw [agree]
    intro tail ht
    simpa [language,hx,hy] using p (a::tail) (by simpa using ht)

noncomputable section
variable [Fintype X]

local instance recordsFinite (n : ℕ) : Fintype (Set.range (record T n)) :=
  Fintype.ofFinite _

def classes (n : ℕ) := Fintype.card (Set.range (record T n))

theorem growth (n : ℕ) (h : ¬ Stable T n) : classes T n < classes T (n+1) := by
  let down : Set.range (record T (n+1)) → Set.range (record T n) :=
    fun z => Set.rangeFactorization (record T n) (Classical.choose z.property)
  have project (x : X) :
      down (Set.rangeFactorization (record T (n+1)) x) =
        Set.rangeFactorization (record T n) x := by
    let z := Set.rangeFactorization (record T (n+1)) x
    have e : record T (n+1) (Classical.choose z.property) = record T (n+1) x :=
      Classical.choose_spec z.property
    apply Subtype.ext
    apply (agree T n _ _).mpr
    exact fun w hw => (agree T (n+1) _ _).mp e w (Nat.le.step hw)
  apply Fintype.card_lt_of_surjective_not_injective down
  · rintro ⟨_,x,rfl⟩
    exact ⟨_, project x⟩
  · intro inj
    apply h
    intro x y he
    have e : Set.rangeFactorization (record T (n+1)) x =
        Set.rangeFactorization (record T (n+1)) y := by
      apply inj
      rw [project, project]
      exact Subtype.ext he
    exact congrArg Subtype.val e

/-- N−1 rounds always suffice. The state count is a bound, not a required
feedback signal. The stopping test above can succeed earlier. -/
theorem horizon_bound (x y : X) :
    record T (Fintype.card X - 1) x = record T (Fintype.card X - 1) y ↔
    language T x = language T y := by
  constructor
  · intro e
    by_contra h
    have strict (n : ℕ) (hn : n ≤ Fintype.card X - 1) : classes T n < classes T (n+1) := by
      apply growth
      intro done
      apply h
      apply stabilized T done x y
      rw [agree]
      exact fun w hw => (agree T _ _ _).mp e w (hw.trans hn)
    have large (n : ℕ) (hn : n ≤ Fintype.card X) : n < classes T n := by
      induction n with
      | zero =>
        let _ : Nonempty (Set.range (record T 0)) := ⟨Set.rangeFactorization _ x⟩
        exact Fintype.card_pos
      | succ n ih =>
        have a := ih (by omega)
        have b := strict n (by omega)
        omega
    exact (not_lt.mpr (Fintype.card_range_le (record T (Fintype.card X))))
      (large (Fintype.card X) le_rfl)
  · intro h
    funext w
    simp [record, h]

end

/-- A finite chain with exactly one exchange label. -/
def chain (m : ℕ) : System (Fin m) Unit :=
  fun i _ => if i.val = 0 then none else some ⟨i.val-1, by omega⟩

theorem chain_iff {m : ℕ} (i : Fin m) (w : List Unit) :
    language (chain m) i w ↔ w.length ≤ i.val := by
  induction w generalizing i with
  | nil => simp [language]
  | cons a w ih =>
    by_cases hz : i.val = 0
    · simp [language, chain, hz]
    · simp [language, chain, hz, ih]
      omega

/-- For every n a system of n+2 states hides a distinction through n rounds.
The first separating word has length n+1, so the bound is sharp. -/
theorem sharp (n : ℕ) :
    ∃ x y : Fin (n+2), record (chain (n+2)) n x = record (chain (n+2)) n y ∧
      language (chain (n+2)) x ≠ language (chain (n+2)) y := by
  refine ⟨⟨n, by omega⟩, ⟨n+1, by omega⟩, ?_, ?_⟩
  · rw [agree]
    intro w h
    simp only [chain_iff]
    omega
  · intro h
    have e := Iff.of_eq (congrFun h (List.replicate (n+1) ()))
    simp only [chain_iff, List.length_replicate] at e
    omega

#print axioms chain_iff
#print axioms sharp
#print axioms agree
#print axioms stabilized
#print axioms growth
#print axioms horizon_bound

end Discovery
end ArmContinuations
