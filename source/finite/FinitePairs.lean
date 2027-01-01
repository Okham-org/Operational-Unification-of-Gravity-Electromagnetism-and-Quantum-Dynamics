import Mathlib

/-!
Finite symmetric clock comparisons. The inputs x,y are squared ratios.
A uniform error e is per squared reading and includes any Taylor remainder.
Sharpness uses independent additive errors in a full real box. For a box
of physical nonnegative ratios also require e ≤ min x y.
-/
noncomputable section
namespace FinitePairs

def corrected (h x y : ℝ) :=
  (x + y - 2) / (2*h^2) - ((x - y) / (4*h))^2

def radius (h e : ℝ) := e / h^2

variable {h x y u v e : ℝ}

/-- The exact quadratic readings eliminate the acceleration. -/
theorem ideal (hh : 0 < h) (a q : ℝ) :
    corrected h ((1+a*h)^2 + q*h^2) ((1-a*h)^2 + q*h^2) = q := by
  unfold corrected
  field_simp
  ring

/-- A common additive offset of the squared readings leaves the odd
part unchanged. -/
theorem common (hh : 0 < h) (x y t : ℝ) :
    corrected h (x+t) (y+t) = corrected h x y + t/h^2 := by
  unfold corrected
  field_simp
  ring

/-- The two weights in this exact difference identity add to one. -/
theorem difference (hh : 0 < h) (x y u v : ℝ) :
    (corrected h u v - corrected h x y) * h^2 =
    ((8 - ((u-v)+(x-y)))/16) * (u-x) +
    ((8 + ((u-v)+(x-y)))/16) * (v-y) := by
  unfold corrected
  field_simp
  ring

/-- The midpoint of the two differences suffices. In particular
|x-y| + e ≤ 4 suffices even if |x-y| + 2e > 4. -/
theorem bound (hh : 0 < h) (cap : |x-y|+e ≤ 4)
    (hx : |u-x| ≤ e) (hy : |v-y| ≤ e) :
    |corrected h u v - corrected h x y| ≤ radius h e := by
  obtain ⟨hl,hr⟩ := abs_le.mp (show |x-y| ≤ 4-e by linarith)
  obtain ⟨hul,hur⟩ := abs_le.mp hx
  obtain ⟨hvl,hvr⟩ := abs_le.mp hy
  have ha : 0 ≤ (8 - ((u-v)+(x-y)))/16 := by linarith
  have hb : 0 ≤ (8 + ((u-v)+(x-y)))/16 := by linarith
  rw [radius, le_div_iff₀ (by positivity), ← abs_of_pos (pow_pos hh 2), ← abs_mul,
    difference hh x y u v]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
    (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by ring)

/-- The all-corners monotonicity check in the proposed protocol. -/
theorem box_bound (hh : 0 < h) (cap : |x-y|+2*e ≤ 4)
    (hx : |u-x| ≤ e) (hy : |v-y| ≤ e) :
    |corrected h u v - corrected h x y| ≤ radius h e := by
  exact bound hh (by linarith [(abs_nonneg _).trans hx]) hx hy

/-- The same formula bounds the recovered quadratic coefficient when
the Taylor remainder and instrument error are covered together. -/
theorem observed (hh : 0 < h) (cap : |x-y|+e ≤ 4) {a q : ℝ}
    (hx : |(1+a*h)^2+q*h^2-x| ≤ e) (hy : |(1-a*h)^2+q*h^2-y| ≤ e) :
    |q - corrected h x y| ≤ radius h e := by
  simpa only [ideal hh] using bound hh cap hx hy

/-- Both common shifts attain the two endpoints. -/
theorem endpoints (hh : 0 < h) (x y e : ℝ) :
    corrected h (x-e) (y-e) = corrected h x y - radius h e ∧
    corrected h (x+e) (y+e) = corrected h x y + radius h e := by
  constructor
  · simpa only [sub_eq_add_neg, neg_div, radius] using common hh x y (-e)
  · exact common hh x y e

/-- The entire closed interval and no other values can arise from
the per-reading box. Every interior value also has a common-shift witness. -/
theorem interval (hh : 0 < h) (cap : |x-y|+e ≤ 4) (q : ℝ) :
    (∃ u v, |u-x| ≤ e ∧ |v-y| ≤ e ∧ corrected h u v = q) ↔
      q ∈ Set.Icc (corrected h x y - radius h e) (corrected h x y + radius h e) := by
  constructor
  · rintro ⟨u,v,hx,hy,rfl⟩
    obtain ⟨l,r⟩ := abs_le.mp (bound hh cap hx hy)
    constructor <;> linarith
  · rintro ⟨l,r⟩
    let t := (q-corrected h x y)*h^2
    have ht : |t| ≤ e := by
      unfold t
      rw [abs_mul, abs_of_pos (pow_pos hh 2), ← le_div_iff₀ (pow_pos hh 2)]
      change _ ≤ radius h e
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨x+t,y+t,by simpa using ht,by simpa using ht,?_⟩
    rw [common hh]
    unfold t
    rw [mul_div_cancel_right₀ _ (pow_pos hh 2).ne']
    ring

/-- Opposed errors can violate the lower endpoint. They show necessity
of the relaxed cap on the full real box when e is strictly positive. -/
theorem sharp_cap (hh : 0 < h) (he : 0 < e) :
    (∀ u v, |u-x| ≤ e → |v-y| ≤ e →
        |corrected h u v - corrected h x y| ≤ radius h e) ↔ |x-y|+e ≤ 4 := by
  constructor
  · intro valid
    have low (u v : ℝ) (hu : |u-x| ≤ e) (hv : |v-y| ≤ e) :
        -e ≤ ((8 - ((u-v)+(x-y)))/16) * (u-x) +
              ((8 + ((u-v)+(x-y)))/16) * (v-y) := by
      have hh' := valid u v hu hv
      rw [radius, le_div_iff₀ (by positivity), ← abs_of_pos (pow_pos hh 2), ← abs_mul,
         difference hh x y u v] at hh'
      exact (abs_le.mp hh').1
    have plus (t : ℝ) : |t+e-t| ≤ e := by simp [abs_of_pos he]
    have minus (t : ℝ) : |t-e-t| ≤ e := by simp [abs_of_pos he]
    rw [← le_sub_iff_add_le, abs_le]
    constructor
    · apply le_of_mul_le_mul_right _ he
      linarith only [low (x-e) (y+e) (minus x) (plus y)]
    · apply le_of_mul_le_mul_right _ he
      linarith only [low (x+e) (y-e) (plus x) (minus y)]
  · exact fun cap _ _ hx hy => bound hh cap hx hy

/-- Three orthogonal directions, with the same separation and budget.
No stochastic independence or cancellation is required. -/
theorem three (hh : 0 < h) (x y u v : Fin 3 → ℝ)
    (cap : ∀ i, |x i - y i|+e ≤ 4)
    (hx : ∀ i, |u i-x i| ≤ e) (hy : ∀ i, |v i-y i| ≤ e) :
    |(∑ i, corrected h (u i) (v i)) - ∑ i, corrected h (x i) (y i)| ≤
      3 * radius h e := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin 3, radius h e := Finset.sum_le_sum (fun i _ =>
      bound hh (cap i) (hx i) (hy i))
    _ = _ := by simp

/-- A common shift of all six squared readings saturates the summed
radius for either sign of the shift. -/
theorem three_common (hh : 0 < h) (x y : Fin 3 → ℝ) (t : ℝ) :
    (∑ i, corrected h (x i+t) (y i+t)) =
    (∑ i, corrected h (x i) (y i)) + 3*(t/h^2) := by
  simp [common hh, Finset.sum_add_distrib]

/-- Add instrumental and cubic remainder errors in squared readings. -/
theorem combined {δ L r z w : ℝ} (instr : |r-z| ≤ δ)
    (remainder : |z-w| ≤ L*h^3) :
    |r-w| ≤ δ+L*h^3 :=
  (abs_sub_le r z w).trans (add_le_add instr remainder)

/-- Separate the instrumental and truncation contributions. -/
theorem scale (hh : 0 < h) (δ L : ℝ) :
    radius h (δ+L*h^3) = δ/h^2 + L*h := by
  unfold radius
  field_simp

/-- For positive budgets, s is the positive cube root of 2δ/L.
This optimizes the radius before restricting to admissible separations. -/
theorem scale_gap {δ L s : ℝ} (hh : 0 < h) (hs : 0 < s) (bal : L*s^3 = 2*δ) :
    radius h (δ+L*h^3) - radius s (δ+L*s^3) =
      L * (h-s)^2 * (2*h+s) / (2*h^2) := by
  rw [scale hh, scale hs, show δ = L*s^3/2 by linarith]
  field_simp
  ring

theorem scale_minimum {δ L s : ℝ} (hh : 0 < h) (hs : 0 < s) (hL : 0 < L)
    (bal : L*s^3 = 2*δ) (off : h ≠ s) :
    radius s (δ+L*s^3) < radius h (δ+L*h^3) := by
  rw [← sub_pos, scale_gap hh hs bal]
  have sq : 0 < (h-s)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr off)
  positivity

theorem scale_value {δ L s : ℝ} (hs : 0 < s) (bal : L*s^3 = 2*δ) :
    radius s (δ+L*s^3) = 3*L*s/2 := by
  rw [scale hs, show δ = L*s^3/2 by linarith]
  field_simp
  ring

/-- The positive minimizing separation exists for positive budgets. -/
theorem scale_exists {δ L : ℝ} (hd : 0 < δ) (hL : 0 < L) :
    ∃ s : ℝ, 0 < s ∧ L*s^3 = 2*δ := by
  let s := (2*δ/L) ^ ((3:ℝ)⁻¹)
  have hs : 0 < s := by unfold s; positivity
  refine ⟨s, hs, ?_⟩
  have hc : s^3 = 2*δ/L := by
    unfold s
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [hc, mul_div_cancel₀ _ hL.ne']

/-- Rational input check from the three pairs in §16.32. -/
theorem clock_control :
    corrected (1/10) (122/100) (82/100) = 1 ∧
    corrected (1/10) (66/100) (146/100) = 2 ∧
    corrected (1/10) (173/100) (53/100) = 4 ∧
    3 * radius (1/10) (1/1000) = 3/10 := by
  norm_num [corrected, radius]

/-- At the sharp threshold the opposed corner ties the lower common shift.
Beyond the threshold it falls outside the claimed radius, for both signs
of x-y. All the compared squared readings are strictly positive. -/
theorem signs_control :
    corrected 1 5 (1/2) - corrected 1 (9/2) 1 = -(1/2) ∧
    corrected 1 (11/2) (1/2) - corrected 1 5 1 = -(9/16) ∧
    corrected 1 (1/2) (11/2) - corrected 1 1 5 = -(9/16) ∧
    -(9/16) < -radius 1 (1/2) := by
  norm_num [corrected, radius]

/-- For an unknown acceleration, every coefficient in the interval has
a witness with acceleration equal to the observed odd part. Thus the
interval also characterizes the two quadratic compatibility inequalities. -/
theorem compatible (hh : 0 < h) (cap : |x-y|+e ≤ 4) (q : ℝ) :
    (∃ a : ℝ, |(1+a*h)^2+q*h^2-x| ≤ e ∧ |(1-a*h)^2+q*h^2-y| ≤ e) ↔
      q ∈ Set.Icc (corrected h x y - radius h e) (corrected h x y + radius h e) := by
  constructor
  · rintro ⟨a,hx,hy⟩
    obtain ⟨l,r⟩ := abs_le.mp (observed hh cap hx hy)
    constructor <;> linarith
  · rintro ⟨l,r⟩
    have ht : |(q-corrected h x y)*h^2| ≤ e := by
      rw [abs_mul, abs_of_pos (pow_pos hh 2), ← le_div_iff₀ (pow_pos hh 2)]
      change _ ≤ radius h e
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨(x-y)/(4*h),?_,?_⟩
    all_goals
      apply le_trans _ ht
      apply le_of_eq
      congr 1
      unfold corrected
      field_simp
      ring

#print axioms ideal
#print axioms common
#print axioms difference
#print axioms bound
#print axioms box_bound
#print axioms observed
#print axioms endpoints
#print axioms interval
#print axioms sharp_cap
#print axioms three
#print axioms three_common
#print axioms combined
#print axioms scale
#print axioms scale_gap
#print axioms scale_minimum
#print axioms scale_value
#print axioms scale_exists
#print axioms clock_control
#print axioms signs_control
#print axioms compatible

end FinitePairs
