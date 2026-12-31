import Mathlib.Tactic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
Prime-by-prime vanishing tests for an abstract abelian torsion group.
The Selmer dimension bound, arithmetic interpretation of Kummer classes,
exactness and restriction maps are external hypotheses. No finiteness
of the target is needed before the explicit finite-order test.
-/
namespace ShaSide

/-- In the integral basis 1, t, t² with t³ = -2t² + 8t - 2,
    t⁴ = 4 - 18t + 12t². These are the coefficients of a square. -/
def square (a b c : ZMod 4) : ZMod 4 × ZMod 4 × ZMod 4 :=
  (a^2 - 4*b*c + 4*c^2, 2*a*b + 16*b*c - 18*c^2, b^2 + 2*a*c - 4*b*c + 12*c^2)

/-- Direct residue obstruction for e₂ = 709 - 218t - 96t². -/
theorem nonsquare :
    ∀ a b c : ZMod 4, square a b c ≠ (709, -218, -96) := by
  decide

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- At p the kernel of multiplication by p is trivial. -/
def Clear (G : Type*) [AddCommGroup G] (p : ℕ) : Prop :=
  ∀ x : G, p • x = 0 → x = 0

theorem doubles_add (x y : G) : (x + y) + (x + y) = (x + x) + (y + y) := by
  abel

/-- Only right exactness and the zero composite are needed once the
    Kummer map has as many distinct images as the Selmer group has elements. -/
theorem selmer {R S : Type*} [Fintype R] [Fintype S] (p : ℕ)
    (kummer : R → S) (boundary : S → G)
    (inj : Function.Injective kummer) (card : Fintype.card R = Fintype.card S)
    (zero : ∀ a, boundary (kummer a) = 0)
    (lift : ∀ x, p • x = 0 → ∃ s, boundary s = x) : Clear G p := by
  have onto := ((Fintype.bijective_iff_injective_and_card kummer).mpr ⟨inj, card⟩).2
  intro x hx
  obtain ⟨s, rfl⟩ := lift x hx
  obtain ⟨a, rfl⟩ := onto s
  exact zero a

theorem primary {p : ℕ} (clear : Clear G p) (n : ℕ) (x : G) (hx : p^n • x = 0) :
    x = 0 := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', mul_smul] at hx
    exact ih (clear _ hx)

/-- Four distinct rational images and a Selmer group of order four
    suffice to remove all 2-primary classes. -/
theorem descent_two {S : Type*} [Fintype S] (kummer : Fin 4 → S) (boundary : S → G)
    (inj : Function.Injective kummer) (card : Fintype.card S = 4)
    (zero : ∀ a, boundary (kummer a) = 0)
    (lift : ∀ x, (2 : ℕ) • x = 0 → ∃ s, boundary s = x) :
    ∀ n : ℕ, ∀ x : G, (2 : ℕ)^n • x = 0 → x = 0 := by
  exact primary (selmer 2 kummer boundary inj (by simp [card]) zero lift)

/-- The two Kummer images are distinguished by a sign coordinate and
    the nonzero class of Q. A local interpretation of the residue test is
    needed to supply the latter. An upper bound of four then suffices. -/
theorem descent_sign {S : Type*} [AddCommGroup S] [Fintype S] (P Q : S)
    (sign : S →+ ZMod 2) (sp : sign P ≠ 0) (sq : sign Q = 0) (nq : Q ≠ 0)
    (upper : Fintype.card S ≤ 4) (boundary : S →+ G)
    (bp : boundary P = 0) (bq : boundary Q = 0)
    (lift : ∀ x, (2 : ℕ) • x = 0 → ∃ s, boundary s = x) :
    ∀ n : ℕ, ∀ x : G, (2 : ℕ)^n • x = 0 → x = 0 := by
  let f : Fin 4 → S := ![0, P, Q, P + Q]
  have np : P ≠ 0 := by intro e; exact sp (by rw [e, map_zero])
  have ne : P ≠ Q := by intro e; exact sp (by rw [e, sq])
  have ns : P + Q ≠ 0 := by
    intro e
    have a := congrArg sign e
    rw [map_add, sq, add_zero, map_zero] at a
    exact sp a
  have inj : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f, np, nq, ne, ns, Ne.symm np, Ne.symm nq, Ne.symm ne, Ne.symm ns]
  have lower := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin] at lower
  apply descent_two f boundary inj (le_antisymm upper lower) _ lift
  intro i
  fin_cases i <;> simp [f, bp, bq]

/-- No global finiteness assumption enters the argument. Each nonzero
    torsion class would supply a nonzero class of prime order. -/
theorem prime_witness (x : G) (hx : x ≠ 0) (ht : ∃ n : ℕ, 0 < n ∧ n • x = 0) :
    ∃ p : ℕ, p.Prime ∧ ¬ Clear G p := by
  obtain ⟨n, hn, hnz⟩ := ht
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hnz
  have pos := Nat.pos_of_dvd_of_pos hd hn
  obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd (show addOrderOf x ≠ 1 from
    fun h => hx (AddMonoid.addOrderOf_eq_one_iff.mp h))
  refine ⟨p,hp,fun clear => ?_⟩
  have pk : (p * k) • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq hk)
  rw [mul_smul] at pk
  have le := Nat.le_of_dvd (show 0 < k by by_contra! h; simp [hk, Nat.eq_zero_of_le_zero h] at pos)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (clear _ pk))
  rw [hk] at le pos
  have kp : 0 < k := Nat.pos_of_mul_pos_left pos
  have hlt := Nat.mul_lt_mul_of_pos_right hp.one_lt kp
  omega

theorem odd_criterion (torsion : ∀ x : G, ∃ n : ℕ, 0 < n ∧ n • x = 0)
    (two : Clear G 2) :
    (∀ x : G, x = 0) ↔ ∀ p : ℕ, p.Prime → p ≠ 2 → Clear G p := by
  constructor
  · intro h _ _ _ x _
    exact h x
  · intro odd x
    by_contra hx
    obtain ⟨p,hp,bad⟩ := prime_witness x hx (torsion x)
    by_cases h : p = 2
    · exact bad (h.symm ▸ two)
    · exact bad (odd p hp h)

theorem coprime_zero {p d : ℕ} (cop : p.Coprime d) (x : G)
    (a : p • x = 0) (b : d • x = 0) : x = 0 := by
  have dvd := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr a)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr b)
  rw [cop.gcd_eq_one] at dvd
  exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp dvd)

/-- The target must belong to the same curve after extension of scalars.
    Vanishing on a different quadratic twist does not supply this premise. -/
theorem transfer {p d : ℕ} (cop : p.Coprime d) (res : G →+ H) (cor : H →+ G)
    (norm : ∀ x, cor (res x) = d • x) (target : Clear H p) : Clear G p := by
  intro x hx
  refine coprime_zero cop x hx ?_
  have h := target (res x) (by rw [← map_nsmul, hx, map_zero])
  rw [← norm, h, map_zero]

/-- For example, independent killing restrictions of degrees 2 and 97
    would suffice, without even the torsion hypothesis. -/
theorem two_norms {K : Type*} [AddCommGroup K]
    (r : G →+ H) (c : H →+ G) (s : G →+ K) (d : K →+ G)
    (degree2 : ∀ x, c (r x) = (2 : ℕ) • x)
    (degree97 : ∀ x, d (s x) = (97 : ℕ) • x)
    (hr : ∀ x, r x = 0) (hs : ∀ x, s x = 0) (x : G) : x = 0 := by
  exact coprime_zero (p := 2) (d := 97) (by decide) x
    (by rw [← degree2, hr, map_zero]) (by rw [← degree97, hs, map_zero])

/-- Conditional finite-order gap. Square order and the exclusion of
    all small primes are separate arithmetic inputs. -/
theorem gap (G : Type*) [AddCommGroup G] [Fintype G]
    (squareCard : ∃ k : ℕ, Fintype.card G = k^2)
    (small : ∀ p : ℕ, p.Prime → p < 107 → Clear G p) :
    Fintype.card G = 1 ∨ 107^2 ≤ Fintype.card G := by
  obtain ⟨k,hk⟩ := squareCard
  by_cases h : k = 1
  · left; simp [hk,h]
  right
  have pos := Fintype.card_pos (α := G)
  have kp : k ≠ 0 := by intro e; simp [hk,e] at pos
  obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd h
  have : Fact p.Prime := ⟨hp⟩
  have dv : p ∣ Fintype.card G := by rw [hk, pow_two]; exact dvd_mul_of_dvd_left hdiv _
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card p dv
  have pl : 107 ≤ p := by
    by_contra! lt
    have e := small p hp lt x (addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq hx))
    exact hp.ne_one (hx.symm.trans (AddMonoid.addOrderOf_eq_one_iff.mpr e))
  rw [hk]
  exact Nat.pow_le_pow_left (pl.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero kp) hdiv)) 2

/-- A sharp abstract countermodel to concluding from these exclusions.
    It is not asserted to occur as an arithmetic group. -/
theorem residual_example :
    let T := ZMod 107 × ZMod 107
    Fintype.card T = 107^2 ∧
    (∀ p : ℕ, p.Prime → p ≠ 107 → Clear T p) ∧ ¬ Clear T 107 := by
  dsimp
  have killed : ∀ x : ZMod 107 × ZMod 107, (107 : ℕ) • x = 0 := by
    intro x
    have z : (107 : ZMod 107) = 0 := by decide
    ext <;> simp [nsmul_eq_mul, z]
  refine ⟨by rw [Fintype.card_prod, ZMod.card], ?_, ?_⟩
  · intro p hp ne x hx
    exact coprime_zero ((Nat.coprime_primes hp (by decide : Nat.Prime 107)).mpr ne) x hx (killed x)
  · intro clear
    have e := clear (1,0) (killed _)
    have h : (1 : ZMod 107) = 0 := congrArg Prod.fst e
    exact (by decide : (1 : ZMod 107) ≠ 0) h

end ShaSide
