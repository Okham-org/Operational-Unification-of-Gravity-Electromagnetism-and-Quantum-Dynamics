import Mathlib

/-! Integer channel requests. Independent statements of the eight identities
checked in the OKHAM run, followed by the interpretation for natural bit depths. -/
namespace ArmPlan

theorem join1 (a b c : ℤ) : max (max a b) (max c b) = max (max a c) b := by omega
theorem join2 (a b c : ℤ) : max (max a b) (max b c) = max a (max b c) := by omega
theorem join3 (a b c : ℤ) : max (a+c) (b+c) = max a b + c := by omega
theorem join4 (a b : ℤ) : max (max a b) (max b a) = max a b := by omega
theorem join5 (a b c : ℤ) : max (max a b) c = max (max a c) b := by omega
theorem join6 (a b c : ℤ) : max (a-c) (b-c) = max a b - c := by omega
theorem join7 (a b c : ℤ) : max (a+c) (b-c) = max (b-c) (a+c) := by omega
theorem join8 (a b c : ℤ) : a - (b+c) = a-b-c := by omega

theorem common (a b k : ℕ) : a ≤ k ∧ b ≤ k ↔ max a b ≤ k := max_le_iff.symm

#print axioms join1
#print axioms join2
#print axioms join3
#print axioms join4
#print axioms join5
#print axioms join6
#print axioms join7
#print axioms join8
#print axioms common
end ArmPlan
