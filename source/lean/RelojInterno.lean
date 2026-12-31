import Determinista

/-!
An internal reading of the continuous halving parameter.
The mathematical domain of the clock is the open interval (0, 1).
For a nonzero state the memory stays in this interval along the whole path.
-/
namespace RelojInterno
open Determinista
noncomputable section

def C (m : ℝ) : ℝ := Real.log (m / (1 - m)) / Real.log 2

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

/-- A change of parameter acts by translation on the transformed memory. -/
theorem avance (hx : x ≠ 0) (s : ℝ) :
    C (reading (path s x)) = C (reading x) + s := by
  have eval (r : ℝ) (hr : 0 < r) :
      C (1 / (1 + r)) = -Real.log r / Real.log 2 := by
    have hd : 1 + r ≠ 0 := by linarith
    have h : 1 - 1 / (1 + r) = r / (1 + r) := by
      field_simp
      ring
    rw [C, h, div_div_div_cancel_right₀ hd, one_div, Real.log_inv]
  have hbase : (0 : ℝ) < 1 / 2 := by norm_num
  have hs := Real.rpow_pos_of_pos hbase s
  have hr := norm_pos_iff.mpr hx
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  unfold reading path
  rw [norm_smul, Real.norm_of_nonneg hs.le, eval _ (mul_pos hs hr), eval _ hr,
      Real.log_mul hs.ne' hr.ne', Real.log_rpow hbase, one_div, Real.log_inv]
  field_simp
  ring

/-- Two readings on one nonzero trajectory recover the signed number of halvings. -/
theorem diferencia (hx : x ≠ 0) (s t : ℝ) :
    C (reading (path t x)) - C (reading (path s x)) = t - s := by
  rw [avance hx t, avance hx s]
  ring

end
end RelojInterno
