import Separation

/-!
The proposed trace meshes are numerical grids. No tower of number
fields or realization by heights is asserted. For the Green expansion,
X n denotes the partial sum of index 10 + 2 n divided by Ω Reg.
Only the tail estimate is used. It must be supplied separately.
-/
noncomputable section
namespace ExactArea
open Separation
set_option maxRecDepth 9000
set_option maxHeartbeats 1500000

/-- Each halving of four coordinates multiplies the denominator by sixteen. -/
def q (n : ℕ) : ℝ := 80^4 * 16^n

theorem mesh (n : ℕ) : q n = (80 * (2:ℝ)^n)^4 := by
  rw [q, mul_pow, ← pow_mul, mul_comm n, pow_mul]
  norm_num

theorem integer_mesh (n : ℕ) : ((80^4 * 16^n : ℤ) : ℝ) = q n := by
  norm_num [q]

theorem regroup (a b c : ℝ) : a - b + c = a + c - b := by ring

/-- A residue smaller than 1/17 cannot jump to a different integer on
multiplying the argument by 16, if the next residue is also small. -/
theorem one_step {t : ℝ} (h : |t| < 1 / 17) {z : ℤ}
    (j : |16 * t - z| < 1 / 17) : |16 * t| < 1 / 17 := by
  have B : |(z : ℝ)| < 1 := by
    have H := abs_add_le ((z:ℝ) - 16*t) (16*t)
    rw [regroup, add_sub_cancel_right, abs_sub_comm, abs_mul,
      abs_of_pos (show (0:ℝ) < 16 by norm_num)] at H
    linarith
  have E : |z| < 1 := by exact_mod_cast B
  have hz : z = 0 := by rw [abs_lt] at E; omega
  simpa [hz] using j

/-- Rigidity of all the mesh tests. A small initial interval and
arbitrarily growing denominators suffice, with no rationality assumption. -/
theorem rigid {d : ℝ} (initial : |q 0 * (d - 1)| < 1 / 17)
    (test : ∀ n : ℕ, ∃ z : ℤ, |q n * d - z| < 1 / 17) : d = 1 := by
  have H (n : ℕ) : |q n * (d - 1)| < 1 / 17 := by
    induction n with
    | zero => exact initial
    | succ n ih =>
      have step : q (n+1) = 16 * q n := by unfold q; rw [pow_succ]; ring
      obtain ⟨z, hz⟩ := test (n+1)
      rw [step, mul_assoc]
      apply one_step ih (z := z - 80^4 * 16^(n+1))
      rw [Int.cast_sub, integer_mesh]
      rw [show 16 * (q n * (d - 1)) - ((z:ℝ) - q (n+1)) = q (n+1) * d - z by
        rw [step]; ring]
      exact hz
  by_contra bad
  have p := abs_pos.mpr (sub_ne_zero.mpr bad)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / (80^4 * |d-1|))
    (show (1:ℝ) < 16 by norm_num)
  rw [div_lt_iff₀ (by positivity)] at hn
  have h := H n
  rw [abs_mul, abs_of_pos (show 0 < q n by unfold q; positivity), q] at h
  linarith

def GreenTail (d : ℝ) (X : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, |d - X n| ≤ 17/16 * (33/256)^(11 + 2*n) * d

def MeshTest (X : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∃ z : ℤ, |q n * X n - z| ≤ 1 / 32

/-- The uniform mesh has ample room for both the analytic truncation
and a separate rounding error in the proposed arithmetic approximation. -/
theorem scaled_tail {d : ℝ} {X : ℕ → ℝ} (hd : d ≤ 3 / 2)
    (tail : GreenTail d X) (n : ℕ) : |q n * d - q n * X n| < 1 / 64 := by
  rw [← mul_sub, abs_mul, abs_of_pos (show 0 < q n by unfold q; positivity)]
  have g : ((16:ℝ) * (33/256)^2)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc
    _ ≤ q n * (17/16 * (33/256)^(11 + 2*n) * (3/2)) :=
      mul_le_mul_of_nonneg_left ((tail n).trans (mul_le_mul_of_nonneg_left hd
        (by positivity))) (by unfold q; positivity)
    _ = (80^4 * (17/16) * (33/256)^11 * (3/2)) * (16 * (33/256)^2)^n := by
      rw [q, pow_add, pow_mul, mul_pow (16:ℝ)]
      ring
    _ < 1 / 64 := by linarith

/-- In the certified interval the all-level comparison is also necessary.
Its independent arithmetic proof remains the missing step. -/
theorem area_iff {a b : ℝ} {X : ℕ → ℝ} (ha : a ∈ Set.Icc Alo Ahi)
    (hb : b ∈ Set.Icc B0lo B0hi) (tail : GreenTail (a/b) X) :
    a = b ↔ MeshTest X := by
  obtain ⟨pb, bound⟩ := separation ha hb
  have h := abs_lt.mp bound
  have rem := scaled_tail (by linarith : a / b ≤ 3 / 2) tail
  constructor
  · intro eq n
    refine ⟨80^4 * 16^n, ?_⟩
    rw [integer_mesh, abs_sub_comm]
    have hn := rem n
    rw [eq, div_self pb.ne', mul_one] at hn
    linarith
  · intro tests
    apply (div_eq_one_iff_eq pb.ne').mp
    apply rigid
    · rw [q, pow_zero, mul_one, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 80^4)]
      linarith
    · intro n
      obtain ⟨z, hz⟩ := tests n
      exact ⟨z, lt_of_le_of_lt (abs_sub_le _ (q n * X n) _) (by linarith [rem n])⟩

/-- For a closed tolerance of 1/17 even the sharp all-level rigidity
test fails. Starting at distance 1/17, multiplication by 16 reflects the
residue at every step. -/
theorem alternating (k : ℕ) :
    ∃ z : ℤ, (16 : ℝ)^k / 17 - z = (-1 : ℝ)^k / 17 := by
  induction k with
  | zero => exact ⟨0, by norm_num⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨16 * z + (-1)^k, ?_⟩
    push_cast
    rw [pow_succ, pow_succ]
    linarith

theorem sharp (N : ℕ) : ∃ d : ℝ, 1 < d ∧ d - 1 < 3 / 10^132 ∧
    (∀ n ≤ N, ∃ z : ℤ, |q n * d - z| ≤ 1 / 32) ∧
    (∀ n : ℕ, ∃ z : ℤ, |q n * d - z| ≤ 1 / 17) := by
  let J := N + 132
  have pq (n : ℕ) : 0 < q n := by unfold q; positivity
  have far : 10^132 < q J := by
    have H := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16) (by unfold J; omega : 132 ≤ J)
    unfold q
    linarith
  let δ : ℝ := 1 / (17 * q J)
  have pd : 0 < δ := by unfold δ; have := pq J; positivity
  have unit : q J * δ = 1 / 17 := by
    have := pq J
    unfold δ
    field_simp
  have mono {n : ℕ} (h : n ≤ J) : q n ≤ q J := by
    unfold q
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (by norm_num)
  have rem (n : ℕ) :
      |q n * (1 + δ) - ((80^4 * 16^n : ℤ) : ℝ)| = q n * δ := by
    rw [integer_mesh, mul_add, mul_one, add_sub_cancel_left,
      abs_of_pos (mul_pos (pq n) pd)]
  refine ⟨1 + δ, by linarith, ?_, ?_, ?_⟩
  · rw [add_sub_cancel_left]
    exact (div_lt_iff₀ (mul_pos (by norm_num) (pq J))).mpr (by linarith)
  · intro n hn
    refine ⟨80^4 * 16^n, ?_⟩
    rw [rem]
    have hn' := mul_le_mul_of_nonneg_right (mono (n := n+1) (by unfold J; omega)) pd.le
    rw [show q (n+1) = 16 * q n by unfold q; rw [pow_succ]; ring] at hn'
    linarith
  · intro n
    by_cases h : n ≤ J
    · refine ⟨80^4 * 16^n, ?_⟩
      rw [rem]
      exact (mul_le_mul_of_nonneg_right (mono h) pd.le).trans_eq unit
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
    obtain ⟨z, hz⟩ := alternating k
    refine ⟨80^4 * 16^(J+k) + z, ?_⟩
    have step : q (J+k) * δ = 16^k / 17 := by
      rw [show q (J+k) = 16^k * q J by unfold q; rw [pow_add]; ring, mul_assoc, unit]
      ring
    rw [Int.cast_add, integer_mesh, mul_add, mul_one, add_sub_add_left_eq_sub,
      step, hz, abs_div, abs_pow]
    norm_num

/-- Tests through index 101 automatically follow from the previously
supplied endpoints and the Green bound. They are not new observations. -/
theorem automatic {a b : ℝ} {X : ℕ → ℝ} (ha : a ∈ Set.Icc Alo Ahi)
    (hb : b ∈ Set.Icc B0lo B0hi) (tail : GreenTail (a/b) X)
    (n : ℕ) (hn : n ≤ 101) : |q n * X n - q n| ≤ 1 / 32 := by
  have bound := (separation ha hb).2
  have h := abs_lt.mp bound
  have est := scaled_tail (by linarith : a / b ≤ 3 / 2) tail n
  have pq : 0 < q n := by unfold q; positivity
  have upper : q n ≤ q 101 := by
    unfold q
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hn) (by norm_num)
  have diff : |q n * (a / b) - q n| < 1 / 64 := by
    rw [← mul_sub_one, abs_mul, abs_of_pos pq]
    exact (mul_lt_mul_of_pos_left bound pq).trans_le
      ((mul_le_mul_of_nonneg_right upper (by norm_num : (0:ℝ) ≤ 3 / 10^132)).trans
        (by norm_num [q]))
  rw [abs_sub_comm] at est
  exact (abs_sub_le _ (q n * (a / b)) _).trans (by linarith)

theorem tail_iff {a b : ℝ} {X : ℕ → ℝ} (ha : a ∈ Set.Icc Alo Ahi)
    (hb : b ∈ Set.Icc B0lo B0hi) (tail : GreenTail (a/b) X) :
    a = b ↔ ∀ n : ℕ, 102 ≤ n → ∃ z : ℤ, |q n * X n - z| ≤ 1 / 32 := by
  rw [area_iff ha hb tail]
  constructor
  · exact fun H n _ => H n
  · intro H n
    by_cases h : 102 ≤ n
    · exact H n h
    · exact ⟨80^4 * 16^n, by rw [integer_mesh]; exact automatic ha hb tail n (by omega)⟩

end ExactArea
