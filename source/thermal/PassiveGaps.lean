import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! No population inversion for two selected configurations of any
number of independent copies. A restricted form of the virtual-temperature
argument of Skrzypczyk, Silva and Brunner. Equal-energy ties are unrestricted.
L,M are log ground-to-excited odds. The no-inversion condition is additional. -/
noncomputable section
namespace PassiveGaps

def ordered (E F L M : ℝ) (n m : ℕ) : Prop :=
  (n*E < m*F → n*L ≤ m*M) ∧ (m*F < n*E → m*M ≤ n*L)

def compatible (E F L M : ℝ) := ∀ n m, ordered E F L M n m

/-- Two products sharing the same ground baseline. -/
theorem probability_order {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (n m : ℕ) :
    (r^n)⁻¹ ≥ (s^m)⁻¹ ↔ (n:ℝ)*Real.log r ≤ m*Real.log s := by
  rw [ge_iff_le, inv_le_inv₀ (by positivity) (by positivity),
    ← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]

/-- A constructive finite witness for any first copy count above the given threshold. -/
theorem witness {E F L M : ℝ} {n : ℕ} (he : 0 < E) (hf : 0 < F) (hm : 0 < M)
    (hn : 1 < (n:ℝ)*(L/M-E/F)) :
    ∃ m : ℕ, n*E < m*F ∧ m*M < n*L := by
  have ha : 0 ≤ (n:ℝ)*E/F := by positivity
  let m := ⌊(n:ℝ)*E/F⌋₊+1
  have hlo : (n:ℝ)*E/F < (m:ℝ) := by
    simpa [m] using Nat.lt_floor_add_one ((n:ℝ)*E/F)
  have hhi : (m:ℝ) ≤ (n:ℝ)*E/F+1 := by
    simp only [m,Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.floor_le ha) _
  refine ⟨m,(div_lt_iff₀ hf).mp hlo, (lt_div_iff₀ hm).mp (hhi.trans_lt ?_)⟩
  rw [mul_sub, ← mul_div_assoc, ← mul_div_assoc] at hn
  linarith

theorem no_gap {E F L M : ℝ} (he : 0 < E) (hf : 0 < F) (hm : 0 < M)
    (h : compatible E F L M) : L/M ≤ E/F := by
  by_contra! hgt
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(L/M-E/F))
  obtain ⟨m,ha,hb⟩ := witness he hf hm ((div_lt_iff₀ (sub_pos.mpr hgt)).mp hn)
  exact (not_lt_of_ge ((h n m).1 ha)) hb

/-- The probability order across all such comparisons exactly identifies
a common positive log-odds slope. It does not choose its value. -/
theorem common_iff {E F L M : ℝ} (he : 0 < E) (hf : 0 < F)
    (hl : 0 < L) (hm : 0 < M) :
    compatible E F L M ↔ L/E = M/F := by
  constructor
  · intro h
    have h' : compatible F E M L := fun n m => ⟨(h m n).2,(h m n).1⟩
    have a := (div_le_div_iff₀ hm hf).mp (no_gap he hf hm h)
    have b := (div_le_div_iff₀ hl he).mp (no_gap hf he hl h')
    exact (div_eq_div_iff he.ne' hf.ne').mpr (by linarith)
  · intro h
    have k := div_pos hl he
    have a : L/E*E = L := div_mul_cancel₀ _ he.ne'
    have b : L/E*F = M := by rw [h, div_mul_cancel₀ _ hf.ne']
    intro n m
    constructor
    · intro p
      have q := mul_le_mul_of_nonneg_left p.le k.le
      rw [mul_left_comm, a, mul_left_comm (L/E), b] at q
      exact q
    · intro p
      have q := mul_le_mul_of_nonneg_left p.le k.le
      rw [mul_left_comm, b, mul_left_comm (L/E), a] at q
      exact q

theorem any_slope {E F k : ℝ} (he : 0 < E) (hf : 0 < F) (hk : 0 < k) :
    compatible E F (k*E) (k*F) := by
  apply (common_iff he hf (mul_pos hk he) (mul_pos hk hf)).mpr
  field_simp

/-- Every finite inspection depth can miss two different slopes. -/
theorem finite_limit (N : ℕ) (hN : 0 < N) :
    (∀ n m : ℕ, n ≤ N → m ≤ N → ordered 1 1 N ((N:ℝ)+1) n m) ∧
    ¬ compatible 1 1 N ((N:ℝ)+1) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  constructor
  · intro n m _ h
    unfold ordered
    simp only [mul_one]
    constructor
    · intro hlt
      nlinarith [mul_le_mul_of_nonneg_right hlt.le hn.le, (show (0:ℝ) ≤ m by positivity)]
    · intro hlt
      have hp : (m:ℝ)+1 ≤ n := by exact_mod_cast (show m+1 ≤ n from by exact_mod_cast hlt)
      have hm : (m:ℝ) ≤ N := by exact_mod_cast h
      nlinarith [mul_le_mul_of_nonneg_right hp hn.le]
  · rw [common_iff zero_lt_one zero_lt_one hn (by positivity)]
    simp

end PassiveGaps
