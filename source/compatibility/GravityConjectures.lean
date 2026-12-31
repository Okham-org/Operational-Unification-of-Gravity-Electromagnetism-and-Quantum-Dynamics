import AnchorCore
import CouplingScales
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Interval.Finset.Nat

/- Conditional tests, not proofs of quantum gravity conjectures.
   Physical conventions and the external extremality input are given in the report.
   The spectrum countermodel below is a predicate on positive integers only. -/
noncomputable section
namespace GravityConjectures
open CommonAnchor CouplingScales

def zSquared (p : Parameters) : ℝ := 2 * (ratios p).1 / (ratios p).2.1

theorem unit_invariance (p : Parameters) (l t s : ℝ)
    (hl : 0 < l) (ht : 0 < t) (hs : 0 < s) :
    zSquared (change p l t s hl ht hs) = zSquared p := by
  unfold zSquared
  rw [unchanged]

theorem any_strength (z : ℝ) (hz : 0 < z) :
    ∃ p : Parameters, p.Λ = 0 ∧ zSquared p = z := by
  obtain ⟨p,h⟩ := arbitrary (z/2) 1 0 (by positivity) one_pos
  refine ⟨p,?_,?_⟩
  · have eq := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) h
    change p.Λ / p.m ^ 2 = 0 at eq
    exact (div_eq_zero_iff.mp eq).resolve_right (pow_ne_zero _ p.hm.ne')
  · unfold zSquared
    rw [h]
    dsimp
    ring

-- Orthogonal axes, one pair of opposite charge/mass vectors per factor.
-- A_i is the squared length in the normalized extremality metric.
variable {I : Type*} [Fintype I] [Nonempty I]
def directions (A : I → ℝ) := ∀ x : I → ℝ, ∃ i, (∑ j, (x j)^2) ≤ A i * (x i)^2

theorem directions_iff (A : I → ℝ) (ha : ∀ i, 0 < A i) :
    directions A ↔ (∑ i, 1 / A i) ≤ 1 := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := h (fun j => Real.sqrt (1/A j))
    have r : ∀ j, (Real.sqrt (1/A j))^2 = 1/A j := fun j =>
      Real.sq_sqrt (one_div_pos.mpr (ha j)).le
    simp only [r] at hi
    rwa [mul_one_div_cancel (ha i).ne'] at hi
  · intro h x
    by_contra! hbad
    let d := ∑ j, (x j)^2
    have nd : 0 ≤ d := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have bound : ∀ i, (x i)^2 < (1/A i)*d := by
      intro i
      rw [one_div, inv_mul_eq_div,lt_div_iff₀ (ha i),mul_comm]
      exact hbad i
    have bad : d < (∑ i, 1/A i)*d := by
      rw [Finset.sum_mul]
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => bound i)
    exact (not_lt_of_ge (mul_le_of_le_one_left nd h)) bad

theorem axis_only :
    (∀ i : Bool, 1 < (fun _ : Bool => (3:ℝ)/2) i) ∧
    ¬ directions (fun _ : Bool => (3:ℝ)/2) := by
  refine ⟨fun _ => by norm_num,?_⟩
  rw [directions_iff _ (fun _ => by norm_num)]
  norm_num [Fintype.sum_bool]

-- The association of all sectors with the same gravitational coefficient K
-- is a physical premise. The finite spectrum here is a specified test set.
theorem shared_bound (K : ℝ) (hk : 0 < K) (e m : I → ℝ)
    (he : ∀ i, 0 < e i) (hm : ∀ i, 0 < m i) :
    directions (fun i => 2 * e i / (K * (m i)^2)) ↔
      K * (∑ i, (m i)^2 / (2 * e i)) ≤ 1 := by
  rw [directions_iff _ (fun i => div_pos (mul_pos (by norm_num) (he i))
       (mul_pos hk (sq_pos_of_pos (hm i)))),Finset.mul_sum]
  have eq : ∀ i, 1 / (2 * e i / (K * (m i)^2)) = K * ((m i)^2 / (2 * e i)) := by
    intro i
    rw [one_div, inv_div, mul_div_assoc]
  simp only [eq]

-- Quantifier order for one positive charge ray, with antiparticles implicit.
def Tower (S : ℕ → Prop) := ∀ k : ℕ, 0 < k → ∃ n : ℕ, 0 < n ∧ S (n*k)
def Uniform (S : ℕ → Prop) := ∃ n : ℕ, 0 < n ∧ ∀ k : ℕ, 0 < k → S (n*k)
def EveryBatch (S : ℕ → Prop) :=
  ∀ s : Finset ℕ, ∃ n : ℕ, 0 < n ∧ ∀ k ∈ s, 0 < k → S (n*k)

theorem implications (S : ℕ → Prop) :
    (Uniform S → EveryBatch S) ∧ (EveryBatch S → Tower S) := by
  constructor
  · rintro ⟨n,hn,h⟩ s
    exact ⟨n,hn,fun k _ => h k⟩
  · intro h k hk
    obtain ⟨n,hn,H⟩ := h {k}
    exact ⟨n,hn,H k (by simp) hk⟩

def skipped (k : ℕ) := ¬ ∃ m : ℕ, k = m^2

theorem batches_without_uniform : EveryBatch skipped ∧ ¬ Uniform skipped := by
  constructor
  · intro s
    obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (s.sup id + 1)
    refine ⟨p,prime.pos,?_⟩
    intro k hk hpos
    rintro ⟨m,he⟩
    have dvd : p ∣ m^2 := ⟨k,he.symm⟩
    obtain ⟨b,rfl⟩ := prime.dvd_of_dvd_pow dvd
    have eq : k = p*b^2 := Nat.mul_left_cancel prime.pos (he.trans (by ring))
    have kge := Nat.le_of_dvd hpos (show p ∣ k from ⟨b^2,eq⟩)
    have kle : k ≤ s.sup id := Finset.le_sup (f:=id) hk
    omega
  · rintro ⟨n,hn,h⟩
    exact h n hn ⟨n,by ring⟩

-- A bounded set of common indices turns this obstruction into a finite test.
theorem bounded_iff (S : ℕ → Prop) (B : ℕ) :
    (∃ n : ℕ, (0 < n ∧ n ≤ B) ∧ ∀ k : ℕ, 0 < k → S (n*k)) ↔
    ∀ s : Finset ℕ, s.card ≤ B → ∃ n : ℕ, (0 < n ∧ n ≤ B) ∧
      ∀ k ∈ s, 0 < k → S (n*k) := by
  have h := finite_test (Finset.Icc 1 B) (fun n : ℕ => 0 < n ∧ n ≤ B)
    (fun k n => 0 < k → S (n*k)) (fun _ hn => Finset.mem_Icc.mpr hn)
  simpa [Together,Nat.card_Icc] using h

-- A second abstract spectrum. Each requested charge k divides (k+3)!.
-- No two factorials starting from 3! are in the ratio 2.
def sparse (k : ℕ) := ∃ j : ℕ, 3 ≤ j ∧ k = j.factorial

theorem tower_without_batches : Tower sparse ∧ ¬ EveryBatch sparse := by
  constructor
  · intro k hk
    obtain ⟨n,h⟩ := Nat.dvd_factorial hk (show k ≤ k+3 by omega)
    have hn : n ≠ 0 := by
      intro ez
      rw [ez,mul_zero] at h
      exact Nat.factorial_ne_zero _ h
    exact ⟨n,Nat.pos_of_ne_zero hn,k+3,by omega,by rw [h,mul_comm]⟩
  · intro h
    obtain ⟨n,hn,hs⟩ := h {1,2}
    obtain ⟨a,ha,ea⟩ := hs 1 (by simp) (by decide)
    obtain ⟨b,_,eb⟩ := hs 2 (by simp) (by decide)
    have hab : a < b := by
      by_contra! hle
      have hh := Nat.factorial_le hle
      omega
    have hh := Nat.factorial_le hab
    rw [Nat.factorial_succ,← ea,← eb,mul_one,mul_comm n 2] at hh
    have := Nat.le_of_mul_le_mul_right hh hn
    omega

end GravityConjectures
