import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Terminals are numbered in the proposed order of elimination.
A test compares the two off-diagonal entries for a given unordered pair.
It suffices for the test relation to list the pair in increasing order. -/
namespace CycleAudit

variable {n : ℕ}

def balanced (L : Fin n → Fin n → ℝ) : Prop :=
  ∀ i, (∑ j, L i j) = 0 ∧ (∑ j, L j i) = 0

def tested (P : Fin n → Fin n → Prop) (L : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j, P i j → L i j = L j i

def leaves (P : Fin n → Fin n → Prop) : Prop :=
  ∀ i j k, i < j → i < k → ¬ P i j → ¬ P i k → j = k

/-- After eliminating earlier terminals, at most one antisymmetric
coefficient in a row is unknown. Its row sum forces that coefficient. -/
theorem audit (P : Fin n → Fin n → Prop) (L : Fin n → Fin n → ℝ)
    (hb : balanced L) (hp : tested P L) (ho : leaves P) :
    ∀ i j, L i j = L j i := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro j
    by_cases hij : i < j
    · by_cases htest : P i j
      · exact hp i j htest
      have hsum : (∑ k, (L i k - L k i)) = 0 := by
        rw [Finset.sum_sub_distrib, (hb i).1, (hb i).2, sub_zero]
      rw [Finset.sum_eq_single j] at hsum
      · exact sub_eq_zero.mp hsum
      · intro k _ hne
        apply sub_eq_zero.mpr
        rcases lt_trichotomy k i with hki | hki | hki
        · exact (ih k hki i).symm
        · rw [hki]
        · by_cases htk : P i k
          · exact hp i k htk
          · exact (hne (ho i k j hki hij htk htest)).elim
      · simp
    · rcases (le_of_not_gt hij).eq_or_lt with h | h
      · rw [h]
      · exact (ih j h i).symm

/-- A directed cycle, or several disjoint cycles. A fixed point is isolated. -/
def directed (σ : Equiv.Perm (Fin n)) (i j : Fin n) : ℝ :=
  (if i = j then 1 else 0) - (if σ i = j then 1 else 0)

def untested (P : Fin n → Fin n → Prop) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j, P i j → i ≠ j → σ i ≠ j ∧ σ j ≠ i

theorem directed_balance (σ : Equiv.Perm (Fin n)) : balanced (directed σ) := by
  intro i
  constructor
  · simp [directed,Finset.sum_sub_distrib]
  · simp [directed,Finset.sum_sub_distrib,← Equiv.eq_symm_apply]

theorem directed_response (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    (∑ j, directed σ i j * x j) = x i - x (σ i) := by
  simp [directed,sub_mul,ite_mul,Finset.sum_sub_distrib]

theorem directed_supply (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    2 * (∑ i, x i * ∑ j, directed σ i j * x j) = ∑ i, (x i - x (σ i))^2 := by
  simp_rw [directed_response]
  have hs : (∑ i, (x (σ i))^2) = ∑ i, (x i)^2 := Equiv.sum_comp σ (fun i => (x i)^2)
  calc
    _ = ∑ i, ((x i - x (σ i))^2 + (x i)^2 - (x (σ i))^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,hs,add_sub_cancel_right]

/-- Every cycle of at least three untested edges admits a balanced
counterexample. Choose the permutation around it, fixing the other vertices. -/
theorem hidden_cycle (P : Fin n → Fin n → Prop) (σ : Equiv.Perm (Fin n))
    (hu : untested P σ) (v : Fin n) (hv : σ (σ v) ≠ v) :
    balanced (directed σ) ∧ tested P (directed σ) ∧
    directed σ v (σ v) ≠ directed σ (σ v) v := by
  refine ⟨directed_balance σ,?_,?_⟩
  · intro i j h
    by_cases hij : i = j
    · rw [hij]
    obtain ⟨u,w⟩ := hu i j h hij
    simp [directed,hij,Ne.symm hij,u,w]
  · have h : σ v ≠ v := by
      intro e
      exact hv (by rw [e,e])
    simp [directed,hv,h,h.symm]

theorem directed_hottest (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ)
    (i : Fin n) (h : ∀ j, x j ≤ x i) :
    0 ≤ ∑ j, directed σ i j * x j := by
  rw [directed_response]
  exact sub_nonneg.mpr (h (σ i))

theorem directed_passive (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    0 ≤ ∑ i, x i * ∑ j, directed σ i j * x j := by
  have h : 0 ≤ ∑ i, (x i - x (σ i))^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith [directed_supply σ x]

/-- It is enough to compare every pair not involving a chosen reference. -/
theorem star_audit (r : Fin n) (L : Fin n → Fin n → ℝ) (hb : balanced L)
    (hp : ∀ i j, i ≠ r → j ≠ r → L i j = L j i) :
    ∀ i j, L i j = L j i := by
  intro i j
  have hu : ∀ k, k ≠ r → L k r = L r k := by
    intro k hk
    have hsum : (∑ l, (L k l - L l k)) = 0 := by
      rw [Finset.sum_sub_distrib,(hb k).1,(hb k).2,sub_zero]
    rw [Finset.sum_eq_single r] at hsum
    · exact sub_eq_zero.mp hsum
    · exact fun l _ hl => sub_eq_zero.mpr (hp k l hk hl)
    · simp
  by_cases hi : i = r <;> by_cases hj : j = r
  · rw [hi,hj]
  · rw [hi]
    exact (hu j hj).symm
  · rw [hj]
    exact hu i hi
  · exact hp i j hi hj

/-- For strictly positive absolute temperatures the reservoir entropy sum
also has the nonnegative sign, even for an oriented cycle. -/
theorem directed_entropy (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ)
    (hx : ∀ i, 0 < x i) :
    0 ≤ ∑ i, -(∑ j, directed σ i j * x j) / x i := by
  simp_rw [directed_response]
  calc
    0 = ∑ i, (Real.log (x (σ i)) - Real.log (x i)) := by
      rw [Finset.sum_sub_distrib,Equiv.sum_comp σ (fun i => Real.log (x i)), sub_self]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Real.log_div (hx (σ i)).ne' (hx i).ne', neg_sub, sub_div, div_self (hx i).ne']
      exact Real.log_le_sub_one_of_pos (div_pos (hx (σ i)) (hx i))

end CycleAudit
