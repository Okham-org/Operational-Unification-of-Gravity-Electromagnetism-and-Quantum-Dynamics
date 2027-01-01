import Mathlib
import Sky

/-!
The withheld null direction in Section 16.33. All ten contractions refer
to one symmetric form in a single orthonormal frame of signature (-,+,+,+)
with k = (1,n). No gravitational field equation is used. The error bounds
are deterministic and concern only the specified ten directions.
-/
noncomputable section
namespace SkyBound

abbrev Nine := Fin 9 → ℝ

/-- Order of the nine readings used by the independent rational control. -/
def sample (T : Sky.Tensor) : Nine :=
  ![Sky.observe T Sky.xp, Sky.observe T Sky.xm,
    Sky.observe T Sky.yp, Sky.observe T Sky.ym,
    Sky.observe T Sky.zp, Sky.observe T Sky.zm,
    Sky.observe T Sky.xyp, Sky.observe T Sky.xzp, Sky.observe T Sky.yzp]

def reserved : Sky.Ray :=
  ⟨![2/3, 2/3, 1/3], by norm_num [Matter.direction, Fin.sum_univ_three]⟩

def weights : Nine :=
  ![-6/54, 3/54, -18/54, 1/54, -24/54, -2/54, 50/54, 25/54, 25/54]

def predict (s : Nine) : ℝ := ∑ i, weights i * s i

def residual (s : Nine) (r : ℝ) : ℝ := r - predict s

theorem weights_sum : ∑ i, weights i = 1 := by
  norm_num [weights, Fin.sum_univ_succ]

theorem weights_l1 : ∑ i, |weights i| = 77/27 := by
  norm_num [weights, Fin.sum_univ_succ]

theorem predict_formula (s : Nine) :
    predict s = (-6*s 0 + 3*s 1 - 18*s 2 + s 3 - 24*s 4 - 2*s 5 +
      50*s 6 + 25*s 7 + 25*s 8)/54 := by
  norm_num [predict, weights, Fin.sum_univ_succ]
  ring

/-- The equality holds for all ten independent entries of the symmetric form. -/
theorem exact_prediction (T : Sky.Tensor) :
    predict (sample T) = Sky.observe T reserved := by
  rw [predict_formula]
  norm_num [sample, reserved, Sky.observe, Sky.xp, Sky.xm, Sky.yp, Sky.ym,
    Sky.zp, Sky.zm, Sky.xyp, Sky.xzp, Sky.yzp]
  ring

/-- The nine input readings from the synthetic example. -/
theorem control :
    predict ![13,9,8,16,19,7,289/25,433/25,16] = 127/9 := by
  norm_num [predict_formula]

/-- A representative with vanishing time-time component. -/
def rebuild (s : Nine) : Sky.Tensor :=
  let a := (s 0 - s 1)/4
  let b := (s 2 - s 3)/4
  let c := (s 4 - s 5)/4
  let x := (s 0 + s 1)/2
  let y := (s 2 + s 3)/2
  let z := (s 4 + s 5)/2
  ⟨0,a,b,c,x,y,z,Sky.mixed (s 6) a b x y,Sky.mixed (s 7) a c x z,Sky.mixed (s 8) b c y z⟩

theorem interpolates (s : Nine) : sample (rebuild s) = s := by
  funext i
  fin_cases i <;>
    norm_num [sample, rebuild, Sky.mixed, Sky.observe, Sky.xp, Sky.xm,
      Sky.yp, Sky.ym, Sky.zp, Sky.zm, Sky.xyp, Sky.xzp, Sky.yzp] <;> ring

theorem onto (s : Nine) : ∃ T : Sky.Tensor, sample T = s := ⟨rebuild s, interpolates s⟩

theorem predict_offset (s : Nine) (c : ℝ) :
    predict (fun i => s i + c) = predict s + c := by
  simp only [predict, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, weights_sum, one_mul]

/-- A common additive zero shift is invisible to the residual. -/
theorem residual_offset (s : Nine) (r c : ℝ) :
    residual (fun i => s i + c) (r + c) = residual s r := by
  rw [residual, predict_offset, residual]
  ring

theorem predict_bound (s t : Nine) (ε : ℝ)
    (h : ∀ i, |s i - t i| ≤ ε) : |predict s - predict t| ≤ 77/27*ε := by
  calc
    |predict s - predict t| = |∑ i, weights i * (s i - t i)| := by
      simp only [predict, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ i, |weights i * (s i - t i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |weights i| * ε := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
    _ = 77/27*ε := by rw [← Finset.sum_mul, weights_l1]

/-- The held-out reading may have a separate uncertainty. -/
theorem residual_two_bounds (T : Sky.Tensor) (s : Nine) (r ε δ : ℝ)
    (hs : ∀ i, |s i - sample T i| ≤ ε)
    (hr : |r - Sky.observe T reserved| ≤ δ) :
    |residual s r| ≤ δ + 77/27*ε := by
  calc
    |residual s r| = |(r - Sky.observe T reserved) - (predict s - predict (sample T))| := by
      rw [exact_prediction, residual]
      congr 1
      ring
    _ ≤ |r - Sky.observe T reserved| + |predict s - predict (sample T)| := abs_sub _ _
    _ ≤ δ + 77/27*ε := add_le_add hr (predict_bound _ _ _ hs)

theorem residual_bound (T : Sky.Tensor) (s : Nine) (r ε : ℝ)
    (hs : ∀ i, |s i - sample T i| ≤ ε)
    (hr : |r - Sky.observe T reserved| ≤ ε) :
    |residual s r| ≤ 104/27*ε := by
  calc
    |residual s r| ≤ ε + 77/27*ε := residual_two_bounds _ _ _ _ _ hs hr
    _ = 104/27*ε := by ring

def Compatible (s : Nine) (r ε : ℝ) : Prop :=
  ∃ T : Sky.Tensor, (∀ i, |s i - sample T i| ≤ ε) ∧ |r - Sky.observe T reserved| ≤ ε

/-- Move each of the nine readings along the sign of its weight. -/
def adjust (s : Nine) (a : ℝ) : Nine :=
  fun i => s i + (if 0 ≤ weights i then a else -a)

theorem adjust_size (s : Nine) (a : ℝ) (i : Fin 9) :
    |s i - adjust s a i| = |a| := by
  by_cases h : 0 ≤ weights i <;> simp [adjust, h]

theorem adjust_prediction (s : Nine) (a : ℝ) :
    predict (adjust s a) = predict s + 77/27*a := by
  have point (i : Fin 9) : weights i * adjust s a i = weights i * s i + |weights i| * a := by
    by_cases h : 0 ≤ weights i
    · simp [adjust, h, abs_of_nonneg h, mul_add]
    · simp [adjust, h, abs_of_neg (lt_of_not_ge h), mul_add]
  simp only [predict, point, Finset.sum_add_distrib, ← Finset.sum_mul, weights_l1]

/-- At the optimal uniform tolerance all ten errors can be made equal in magnitude. -/
theorem attained (s : Nine) (r : ℝ) :
    ∃ T : Sky.Tensor, (∀ i, |s i - sample T i| = 27/104 * |residual s r|) ∧
      |r - Sky.observe T reserved| = 27/104 * |residual s r| := by
  let a := 27/104 * residual s r
  have size : |a| = 27/104 * |residual s r| := by
    unfold a
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 27/104)]
  obtain ⟨T, ht⟩ := onto (adjust s a)
  refine ⟨T, ?_, ?_⟩
  · intro i
    rw [ht, adjust_size, size]
  · have eq : r - Sky.observe T reserved = a := by
      rw [← exact_prediction, ht, adjust_prediction]
      unfold a residual
      ring
    rw [eq, size]

/-- Exact feasibility in the uniform error model on these ten directions. -/
theorem compatible_iff (s : Nine) (r ε : ℝ) (_hε : 0 ≤ ε) :
    Compatible s r ε ↔ |residual s r| ≤ 104/27*ε := by
  constructor
  · rintro ⟨T,hs,hr⟩
    exact residual_bound T s r ε hs hr
  · intro h
    obtain ⟨T,hs,hr⟩ := attained s r
    have e : 27/104 * |residual s r| ≤ ε := by linarith only [h]
    exact ⟨T,fun i => (hs i).trans_le e,hr.trans_le e⟩

#print axioms weights_sum
#print axioms weights_l1
#print axioms predict_formula
#print axioms exact_prediction
#print axioms control
#print axioms interpolates
#print axioms onto
#print axioms predict_offset
#print axioms residual_offset
#print axioms predict_bound
#print axioms residual_two_bounds
#print axioms residual_bound

#print axioms adjust_size
#print axioms adjust_prediction
#print axioms attained
#print axioms compatible_iff

end SkyBound
