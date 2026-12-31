import Conductor389
import Mellin389
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Positivity

/-! Composition and the local determinant for conductor 389.
After calibrating the two twists, the target logarithm is log D.
We distinguish the actual local pullbacks from a candidate assignment of
local weights to the analytic and arithmetic comparison. -/
noncomputable section
namespace LocalAnchor
open OKHAM.Conductor389

/-- After calibration the single proposed transport is equivalent to the target. -/
theorem bridge_iff {D : ℝ} (hd : 0 < D) :
    HasSum shift (Real.log (D * 1 / 1^2)) ↔ D = 1 := by
  constructor
  · exact calibrated hd rfl rfl
  · rintro rfl
    simpa using sum_shift

/-- t is the relative logarithmic comparison for n copies with repetitions.
The preliminary identification of its sum is a separate arithmetic input. -/
def Represents (D : ℝ) (n : ℕ) (t : Place → ℝ) : Prop :=
  HasSum t ((n : ℝ) * Real.log D)

def defect (n : ℕ) (t : Place → ℝ) (v : Place) : ℝ := t v - n * shift v

theorem residual {D : ℝ} {n : ℕ} {t : Place → ℝ} (rep : Represents D n t) :
    HasSum (defect n t) ((n : ℝ)*Real.log D) := by
  unfold Represents at rep
  have h := rep.sub (sum_shift.mul_left (n : ℝ))
  rw [mul_zero,sub_zero] at h
  exact h

theorem estimate {D B : ℝ} {n : ℕ} {t b : Place → ℝ} (rep : Represents D n t)
    (bounds : HasSum b B) (localBound : ∀ v, |defect n t v| ≤ b v) :
    (n : ℝ)*|Real.log D| ≤ B := by
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul, abs_le]
  exact ⟨hasSum_le (fun v => (abs_le.mp (localBound v)).1) bounds.neg (residual rep),
         hasSum_le (fun v => (abs_le.mp (localBound v)).2) (residual rep) bounds⟩

/-- A common summable bound is not required. The envelope may depend on
the sample, and only a subsequence with arbitrarily small cost per copy
is needed. No exact local identity is required on any sample. -/
theorem sublinear {D : ℝ} (hd : 0 < D)
    (available : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (t b : Place → ℝ) (B : ℝ),
      0 < n ∧ Represents D n t ∧ HasSum b B ∧
      (∀ v, |defect n t v| ≤ b v) ∧ B < n * ε) :
    D = 1 := by
  by_contra hne
  have hlog : Real.log D ≠ 0 :=
    fun h => hne (Real.log_injOn_pos (show D ∈ Set.Ioi (0 : ℝ) from hd)
      (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) from (zero_lt_one : (0:ℝ) < 1)) (h.trans Real.log_one.symm))
  obtain ⟨_,_,_,_,_,rep,hb,hl,high⟩ := available _ (abs_pos.mpr hlog)
  exact (not_lt_of_ge (estimate rep hb hl)) high

/-- Linear growth is already enough to hide any positive scalar. This
assignment respects composition and changes only the real place. -/
def tilted (D : ℝ) (n : ℕ) (v : Place) : ℝ :=
  n * (shift v + if v = none then Real.log D else 0)

theorem freedom (D : ℝ) (n m : ℕ) :
    Represents D n (tilted D n) ∧
    tilted D (n+m) = tilted D n + tilted D m ∧
    (∀ p : Nat.Primes, defect n (tilted D n) (some p) = 0) ∧
    defect n (tilted D n) none = n * Real.log D := by
  refine ⟨?_,?_,?_,?_⟩
  · have h := (sum_shift.add (hasSum_ite_eq (none : Place) (Real.log D))).mul_left (n : ℝ)
    rw [zero_add] at h
    exact h
  · ext v
    simp [tilted, add_mul]
  · intro p
    simp [defect,tilted]
  · simp [defect,tilted,mul_add]

/-- A second possible input, independent of taking limits. Suppose a
comparison for n copies has residual in half-integral multiples of log 2,
as would hold for an extra integral dyadic valuation after squaring.
The differential comparison alone does not ensure this for a real volume. -/
theorem dyadic {D : ℝ} {n : ℕ} {t : Place → ℝ} (hn : 0 < n)
    (small : n ≤ 10^70) (rep : Represents D n t)
    (close : |D-1| ≤ 4 / 10^72)
    (discrete : ∃ z : ℤ, HasSum (defect n t) ((z : ℝ)*Real.log 2/2)) :
    D = 1 := by
  obtain ⟨z,hz⟩ := discrete
  have eq := (residual rep).unique hz
  obtain ⟨low,high⟩ := abs_le.mp close
  have hd : 0 < D := by linarith
  have near : |Real.log D| ≤ 8 / 10^72 := by
    refine abs_le.mpr ⟨?_, by linarith [Real.log_le_sub_one_of_pos hd]⟩
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hd)
    rw [Real.log_inv] at h
    have j := mul_le_mul_of_nonneg_right h hd.le
    rw [sub_mul,inv_mul_cancel₀ hd.ne',one_mul] at j
    apply le_of_mul_le_mul_right _ hd
    linarith
  have little : |(n : ℝ)*Real.log D| < 1/4 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    have n' : (n : ℝ) ≤ 10^70 := by exact_mod_cast small
    exact lt_of_le_of_lt (mul_le_mul n' near (abs_nonneg _) (by positivity)) (by norm_num)
  have z0 : z = 0 := by
    by_contra hne
    have one : (1:ℝ) ≤ |(z : ℝ)| := by
      have h : 0 < |z| := abs_pos.mpr hne
      exact_mod_cast (show (1:ℤ) ≤ |z| by omega)
    have l := Real.log_le_sub_one_of_pos (inv_pos.mpr (by norm_num : (0:ℝ) < 2))
    rw [Real.log_inv] at l
    have htwo : 1/2 ≤ Real.log 2 := by linarith
    have large := mul_le_mul one htwo (by norm_num) (abs_nonneg _)
    rw [eq,abs_div,abs_mul,abs_of_pos (by linarith : 0 < Real.log 2),
      abs_of_pos (by norm_num : (0:ℝ) < 2)] at little
    linarith
  rw [z0,Int.cast_zero,zero_mul,zero_div] at eq
  have hlog := (mul_eq_zero.mp eq).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
  exact Real.log_injOn_pos (show D ∈ Set.Ioi (0 : ℝ) from hd)
    (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) from (zero_lt_one : (0:ℝ) < 1))
    (hlog.trans Real.log_one.symm)

end LocalAnchor
