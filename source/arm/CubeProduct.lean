import CubeScale
import SquareMultiples

/-! Composition for unsigned terms. A step by a positive ratio has a
perimeter rotation and a vertical scale factor. The unit-index step
uses a ratio that changes with n. The alternating sign belongs to eta. -/
noncomputable section
namespace ArmCube
open ArmFeedback ArmSquare

def combinePoints (p q : Pair × ℝ) : Pair × ℝ :=
  (mulBox p.1 q.1, p.2 * q.2)

def ratioStep (s : ℂ) (r : ℝ) : Pair × ℝ :=
  (square (unit (-s.im * Real.log r)), r^(-s.re))

theorem ratio_mul (s : ℂ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ratioStep s (u*v) = combinePoints (ratioStep s u) (ratioStep s v) := by
  simp only [combinePoints, ratioStep, Real.log_mul hu.ne' hv.ne',
    mul_add, add_angles, Real.mul_rpow hu.le hv.le]

theorem point_mul (s : ℂ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    point s (m*n) = combinePoints (point s m) (point s n) := by
  change ratioStep s ((m*n : ℕ) : ℝ) = _
  rw [Nat.cast_mul]
  exact ratio_mul s (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)

theorem point_pow (s : ℂ) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    point s (m^k) = (forward (point s m).1 k, (point s m).2 ^ k) := by
  have hp : (0 : ℝ) ≤ m := (Nat.cast_pos.mpr hm).le
  simp only [point, Nat.cast_pow, Real.log_pow, forward_correct]
  rw [mul_left_comm (-s.im), ← Real.rpow_natCast_mul hp,
    mul_comm (k : ℝ) (-s.re), Real.rpow_mul_natCast hp]

theorem point_succ (s : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    point s (n+1) =
      combinePoints (point s n) (ratioStep s (((n : ℝ)+1) / n)) := by
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  change ratioStep s ((n+1 : ℕ) : ℝ) =
    combinePoints (ratioStep s (n : ℝ)) _
  rw [← ratio_mul s hp (div_pos (by positivity) hp),
    mul_div_cancel₀ _ hp.ne', Nat.cast_add, Nat.cast_one]

#print axioms ratio_mul
#print axioms point_mul
#print axioms point_pow
#print axioms point_succ
end ArmCube
