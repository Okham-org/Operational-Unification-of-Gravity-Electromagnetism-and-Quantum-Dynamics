import Mathlib

/-! Independent Lean statements for the integer identities accepted by OKHAM.
The last three results are further deductions checked directly here. -/
namespace ExchangeInteger
variable (x y z a b d : ℤ)

theorem duplicate : max (max x y) (max y x) = max x y := by omega
theorem regroup : max (max x y) z = max x (max y z) := by omega
theorem translate_down : max (x-a) (y-a) = max x y - a := by omega

theorem outgoing : x-a+b = x-(a-b) := by omega
theorem incoming : y-b+a = y+(a-b) := by omega
theorem absorb : max (max x y) (max x y) = max x y := by omega
theorem flipped_sum : max x y + max y x = max x y + max x y := by omega

theorem difference : x-d-y = x-(y+d) := by omega
theorem net : x-(a-b)-y = x-(y+(a-b)) := by omega
theorem reciprocal : x-a+b-y = x-(y-b+a) := by omega
theorem reassociate : x-d+(y+d) = x-d+y+d := by omega
theorem cross : max (max x y) (max a b) = max (max x a) (max y b) := by omega
theorem translate_up : max (x+a) (y+a) = max x y + a := by omega

theorem balance_iff (u v : ℤ) : u-y = x-v ↔ u+v = x+y := by omega
theorem balance : x-a+b+(y-b+a) = x+y :=
  (balance_iff x y (x-a+b) (y-b+a)).mp (reciprocal x y a b)

theorem maximum_criterion (F : ℤ → ℤ → ℤ) :
    (∀ p q, F (max p q) (max q p) = F p q) ↔
      ∃ g : ℤ → ℤ, ∀ p q, F p q = g (max p q) := by
  constructor
  · intro inv
    refine ⟨fun t => F t t, fun p q => ?_⟩
    exact (by simpa only [max_comm q p] using (inv p q).symm)
  · rintro ⟨g, hg⟩ p q
    rw [hg, hg p q, duplicate]

#print axioms duplicate
#print axioms regroup
#print axioms translate_down
#print axioms outgoing
#print axioms incoming
#print axioms absorb
#print axioms flipped_sum
#print axioms difference
#print axioms net
#print axioms reciprocal
#print axioms reassociate
#print axioms cross
#print axioms translate_up
#print axioms balance_iff
#print axioms balance
#print axioms maximum_criterion
end ExchangeInteger
