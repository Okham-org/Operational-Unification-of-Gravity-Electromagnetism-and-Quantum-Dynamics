import LocalGrid

/-!
A parity refinement for 389.a1, conditional on arithmetic inputs.

At each prime p, Kummer exactness identifies the range of the Selmer
boundary with G[p], and rank two with trivial rational torsion gives a
kernel of order p². A separate input is even Selmer dimension. For an
elliptic curve over Q of root number +1 and trivial rational torsion,
see Bhargava and Shankar, arXiv:1312.7859, Theorem 39, citing Dokchitser
and Dokchitser. The argument below proves the group and cardinal consequences.
It does not prove these inputs for a curve or assume finiteness of G.
-/

namespace Parity389
open ShaSide

variable {G S : Type*} [AddCommGroup G] [AddCommGroup S]
variable {p d : ℕ}

/-- The subgroup annihilated by p itself, rather than by p². -/
def killed (G : Type*) [AddCommGroup G] (p : ℕ) : AddSubgroup G where
  carrier := {x : G | p • x = 0}
  zero_mem' := smul_zero p
  add_mem' := fun {x y} hx hy => by
    change p • x = 0 at hx
    change p • y = 0 at hy
    change p • (x + y) = 0
    rw [smul_add, hx, hy, zero_add]
  neg_mem' := fun {x} hx => by
    change p • x = 0 at hx
    change p • (-x) = 0
    rw [smul_neg, hx, neg_zero]

theorem clear_iff_card : Clear G p ↔ Nat.card (killed G p) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · intro h
    refine ⟨⟨fun x y => ?_⟩, ⟨0⟩⟩
    exact Subtype.ext ((h x.val x.property).trans (h y.val y.property).symm)
  · rintro ⟨sub,_⟩ x hx
    exact congrArg Subtype.val (sub.elim (⟨x,hx⟩ : killed G p) 0)

/-- Quotient counting follows from the kernel size and the range alone. -/
theorem kummer_count (boundary : S →+ G)
    (ker : Nat.card boundary.ker = p^2) (image : boundary.range = killed G p) :
    Nat.card S = Nat.card (killed G p) * p^2 := by
  have eq := boundary.ker.card_eq_card_quotient_mul_card_addSubgroup
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange boundary).toEquiv,
    ker,image] at eq
  exact eq

/-- An even Selmer dimension and two known dimensions force the remaining
number of dimensions to be even. The positive order input excludes the
infinite-cardinal zero convention of Nat.card on S. -/
theorem even_size (hp : p.Prime) (boundary : S →+ G)
    (ker : Nat.card boundary.ker = p^2) (image : boundary.range = killed G p)
    (rank : Nat.card S = p^d) (parity : Even d) :
    ∃ k : ℕ, Nat.card (killed G p) = p^(2*k) := by
  have count := kummer_count boundary ker image
  rw [rank] at count
  have positive : 0 < Nat.card (killed G p) :=
    Nat.pos_of_mul_pos_right (count ▸ pow_pos hp.pos d : 0 < Nat.card (killed G p) * p^2)
  have lower : p^2 ≤ p^d := by
    rw [count]
    exact Nat.le_mul_of_pos_left _ positive
  have two : 2 ≤ d := by
    by_contra! h
    exact lower.not_gt (Nat.pow_lt_pow_right hp.one_lt h)
  obtain ⟨m,hm⟩ := parity
  refine ⟨m-1, Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) ?_⟩
  rw [← count, ← pow_add, show 2*(m-1)+2 = d by omega]

/-- Every nonzero p-torsion group here already has at least p² elements
annihilated by p. This uses parity, not a radical condition. -/
theorem gap (hp : p.Prime) (boundary : S →+ G)
    (ker : Nat.card boundary.ker = p^2) (image : boundary.range = killed G p)
    (rank : Nat.card S = p^d) (parity : Even d) (bad : ¬ Clear G p) :
    p^2 ≤ Nat.card (killed G p) := by
  obtain ⟨k,hk⟩ := even_size hp boundary ker image rank parity
  have ne : k ≠ 0 := by
    intro e
    exact bad (clear_iff_card.mpr (by simpa [e] using hk))
  rw [hk]
  exact Nat.pow_le_pow_right hp.pos (by omega)

theorem local_criterion (hp : p.Prime) (boundary : S →+ G)
    (ker : Nat.card boundary.ker = p^2) (image : boundary.range = killed G p)
    (rank : Nat.card S = p^d) (parity : Even d) :
    Clear G p ↔ Nat.card S < p^4 := by
  rw [kummer_count boundary ker image]
  constructor
  · intro h
    rw [clear_iff_card.mp h, one_mul]
    exact Nat.pow_lt_pow_right hp.one_lt (by decide)
  · intro h
    by_contra bad
    have le := Nat.mul_le_mul_right (p^2) (gap hp boundary ker image rank parity bad)
    rw [← pow_add] at le
    exact h.not_ge le

/-- For 389.a1 the low-prime arithmetic results are supplied independently.
At larger primes the Selmer bound remains a condition to prove. -/
theorem global_criterion (tor : LocalGrid.Torsion G)
    (two : Clear G 2)
    (sw : ∀ l : ℕ, l.Prime → l < 107 → l ≠ 2 → 389 % l ≠ 0 →
      ¬ (l : ℤ) ∣ Ordinary389.trace l → Clear G l)
    (Sel : ℕ → Type*) [∀ l, AddCommGroup (Sel l)]
    (boundary : ∀ l, Sel l →+ G) (dim : ℕ → ℕ)
    (kummer : ∀ l : ℕ, l.Prime → 107 ≤ l →
      Nat.card (boundary l).ker = l^2 ∧ (boundary l).range = killed G l)
    (rank : ∀ l : ℕ, l.Prime → 107 ≤ l → Nat.card (Sel l) = l^(dim l))
    (parity : ∀ l : ℕ, l.Prime → 107 ≤ l → Even (dim l)) :
    (∀ x : G, x = 0) ↔ ∀ l : ℕ, l.Prime → 107 ≤ l → Nat.card (Sel l) < l^4 := by
  have high (l : ℕ) (hp : l.Prime) (large : 107 ≤ l) :
      Clear G l ↔ Nat.card (Sel l) < l^4 := by
    obtain ⟨ker,image⟩ := kummer l hp large
    exact local_criterion hp (boundary l) ker image (rank l hp large) (parity l hp large)
  constructor
  · intro all l hp large
    exact (high l hp large).mp fun x _ => all x
  · intro bounds
    apply (odd_criterion tor two).mpr
    intro l hp odd
    by_cases small : l < 107
    · obtain ⟨good,ord⟩ := Ordinary389.ordinary_below l hp small odd
      exact sw l hp small odd good ord
    exact (high l hp (le_of_not_gt small)).mpr (bounds l hp (le_of_not_gt small))

end Parity389
