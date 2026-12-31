import ShaSide

/-! Finite point counts on y² + y = x³ + x² - 2x.
The analytic rank, leading coefficient and conjectural order of the
Tate--Shafarevich group are absent from this calculation. -/
namespace Ordinary389

/-- Move 2x to the left so that all computation is over naturals. -/
def point (p x y : ℕ) : ℕ :=
  if (y*y + y + 2*x) % p = (x*x*(x+1)) % p then 1 else 0

def count (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec 0 (fun i a => a + f i) n

theorem count_sum (f : ℕ → ℕ) (n : ℕ) :
    count f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

def affine (p : ℕ) : ℕ := count (fun x => count (point p x) p) p

theorem affine_sum (p : ℕ) :
    affine p = ∑ x ∈ Finset.range p, ∑ y ∈ Finset.range p,
      if (y*y + y + 2*x) % p = (x*x*(x+1)) % p then 1 else 0 := by
  simp only [affine, count_sum, point]

/-- Add one point at infinity. The subtraction must be signed. -/
def trace (p : ℕ) : ℤ := (p : ℤ) + 1 - ((affine p : ℤ) + 1)

theorem ordinary_test (p : ℕ) : (p : ℤ) ∣ trace p ↔ affine p % p = 0 := by
  rw [Nat.dvd_iff_mod_eq_zero.symm]
  unfold trace
  rw [show (p : ℤ) + 1 - ((affine p : ℤ) + 1) = p - (affine p : ℤ) by ring,
    dvd_sub_right (dvd_refl (p : ℤ))]
  exact_mod_cast Iff.rfl

set_option maxHeartbeats 4000000 in
theorem finite_test : ∀ p : Fin 107, p.val.Prime → p.val ≠ 2 →
    389 % p.val ≠ 0 ∧ affine p.val % p.val ≠ 0 := by decide +kernel

theorem ordinary_below (p : ℕ) (hp : p.Prime) (small : p < 107) (odd : p ≠ 2) :
    389 % p ≠ 0 ∧ ¬ (p : ℤ) ∣ trace p := by
  rw [ordinary_test]
  exact finite_test ⟨p,small⟩ hp odd

set_option maxHeartbeats 4000000 in
theorem trace107 : Nat.Prime 107 ∧ 389 % 107 ≠ 0 ∧ affine 107 = 107 ∧ trace 107 = 0 := by
  decide +kernel

/-- SW is precisely the restricted prime-by-prime external input for
    good ordinary odd primes below 107. A separate 2-descent can supply two. -/
theorem conditional_gap (G : Type*) [AddCommGroup G] [Fintype G]
    (squareCard : ∃ k : ℕ, Fintype.card G = k^2)
    (two : ShaSide.Clear G 2)
    (sw : ∀ p : ℕ, p.Prime → p < 107 → p ≠ 2 → 389 % p ≠ 0 →
      ¬ (p : ℤ) ∣ trace p → ShaSide.Clear G p) :
    Fintype.card G = 1 ∨ 107^2 ≤ Fintype.card G := by
  apply ShaSide.gap G squareCard
  intro p hp small
  by_cases e : p = 2
  · exact e.symm ▸ two
  obtain ⟨good,ord⟩ := ordinary_below p hp small e
  exact sw p hp small e good ord

end Ordinary389
