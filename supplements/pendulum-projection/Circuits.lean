import Mathlib

/-! Functional completeness for a two-input gate satisfying the NAND table.
The induction recursively splits a truth table on its first input. Circuits
are finite trees, with no bound here on size or physical implementation. -/
namespace ArmCircuit

inductive Circuit (n : ℕ) where
  | input : Fin n → Circuit n
  | one : Circuit n
  | gate : Circuit n → Circuit n → Circuit n

namespace Circuit
variable {n : ℕ}

def eval (g : Bool → Bool → Bool) (v : Fin n → Bool) : Circuit n → Bool
  | input i => v i
  | one => true
  | gate a b => g (eval g v a) (eval g v b)

/-- Leave the first input free for the selector. -/
def shift : Circuit n → Circuit (n+1)
  | input i => input i.succ
  | one => one
  | gate a b => gate (shift a) (shift b)

theorem eval_shift (c : Circuit n) (g : Bool → Bool → Bool) (v : Fin (n+1) → Bool) :
    c.shift.eval g v = c.eval g (fun i => v i.succ) := by
  induction c with
  | input => rfl
  | one => rfl
  | gate _ _ ha hb => simp only [shift, eval, ha, hb]

/-- If the selector is true use the first branch, otherwise the second. -/
def select (s a b : Circuit n) : Circuit n :=
  gate (gate s a) (gate (gate s s) b)

theorem eval_select (s a b : Circuit n) (g : Bool → Bool → Bool)
    (hg : ∀ x y, g x y = !(x && y)) (v : Fin n → Bool) :
    (select s a b).eval g v = if s.eval g v then a.eval g v else b.eval g v := by
  simp only [select, eval, hg]
  cases s.eval g v <;> simp

end Circuit

theorem universal {n : ℕ} (g : Bool → Bool → Bool) (hg : ∀ x y, g x y = !(x && y))
    (f : (Fin n → Bool) → Bool) : ∃ c : Circuit n, ∀ v, c.eval g v = f v := by
  induction n with
  | zero =>
    let v₀ : Fin 0 → Bool := Fin.elim0
    have unique (v : Fin 0 → Bool) : v = v₀ := by
      funext i
      exact Fin.elim0 i
    cases h : f v₀ with
    | false =>
      refine ⟨.gate .one .one, fun v => ?_⟩
      rw [unique v, h]
      simp only [Circuit.eval, hg]
      rfl
    | true =>
      refine ⟨.one, fun v => ?_⟩
      rw [unique v, h]
      rfl
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih (fun w => f (Fin.cons true w))
    obtain ⟨b, hb⟩ := ih (fun w => f (Fin.cons false w))
    refine ⟨.select (.input 0) a.shift b.shift, fun v => ?_⟩
    rw [Circuit.eval_select _ _ _ g hg, Circuit.eval, Circuit.eval_shift,
      Circuit.eval_shift, ha, hb]
    have recover (t : Bool) (ht : v 0 = t) :
        Fin.cons t (fun i : Fin n => v i.succ) = v := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ht.symm
      · simp
    cases h : v 0 <;> simp [recover _ h]

#print axioms Circuit.eval_shift
#print axioms Circuit.eval_select
#print axioms universal

end ArmCircuit
