import OpticalResponse

/-!
A joint test of the ideal paths across preparations. A, B and C denote
positive power ratios (12, 23 and 31) in linear units. The two hot
detunings u,v may be different in every row, with no law relating them to
the launch powers. The same u and v enter the relevant paths within a row.
The numerical enclosures are premises to be checked against the data.
-/
noncomputable section
namespace JointRings
open RelationalOptics

def row (e f A B C : ℝ) : Prop :=
  ∃ u v : ℝ, 0 < u ∧ 0 < v ∧
    A = 1 + u ∧ B = gain e u * (1 + v) ∧ C = gain f v

def alpha (e : ℝ) := (1-e)/e
def beta (f : ℝ) := f/(1-f)

variable {e f A B C : ℝ}

/-- Eliminating the detunings leaves a linear equation in the transformed
floors. The second factor is positive for every finite hot detuning. -/
theorem eliminate (he : 0 < e) (hf : 0 < f) (hf' : f < 1)
    (r : row e f A B C) :
    alpha e * (1 - 1/A) = B * (1 - beta f * (C - 1)) - 1 ∧
    0 < 1 - beta f * (C - 1) ∧ 1 < A ∧ 0 < B := by
  obtain ⟨u,v,hu,hv,rfl,rfl,rfl⟩ := r
  have hp := sub_pos.mpr hf'
  have bracket : 1 - beta f * (gain f v - 1) = 1 / (1 + v) := by
    unfold beta gain
    field_simp
    ring
  rw [bracket]
  refine ⟨?_, by positivity, by linarith, by unfold gain; positivity⟩
  rw [mul_assoc, mul_one_div, div_self (by positivity : 1+v ≠ 0), mul_one]
  unfold alpha gain
  field_simp
  ring

/-- Conservative one-sided enclosures for the lower power row. -/
theorem first_bound (he : 0 < e) (he' : e < 1) (hf : 0 < f) (hf' : f < 1)
    (r : row e f A B C) (ha : 10 ≤ A) (hb : B ≤ 224) (hc : 28 ≤ C) :
    9/10 * alpha e ≤ 224 * (1 - 27 * beta f) - 1 := by
  obtain ⟨eq,h,ha',_⟩ := eliminate he hf hf' r
  have ap : 0 < alpha e := div_pos (sub_pos.mpr he') he
  have bp : 0 < beta f := div_pos hf (sub_pos.mpr hf')
  have frac : 1/A ≤ (1:ℝ)/10 := one_div_le_one_div_of_le (by norm_num) ha
  have y : beta f * 27 ≤ beta f * (C-1) :=
    mul_le_mul_of_nonneg_left (by linarith) bp.le
  calc
    _ ≤ alpha e * (1 - 1/A) := by
      rw [mul_comm (9/10)]
      exact mul_le_mul_of_nonneg_left (by linarith) ap.le
    _ = _ := eq
    _ ≤ 224 * (1 - beta f * (C - 1)) - 1 :=
      sub_le_sub (mul_le_mul_of_nonneg_right hb h.le) le_rfl
    _ ≤ _ := by linarith

/-- Conservative one-sided enclosures for the middle power row. -/
theorem second_bound (he : 0 < e) (he' : e < 1) (hf : 0 < f) (hf' : f < 1)
    (r : row e f A B C) (ha : A ≤ 20) (hb : 446 ≤ B) (hc : C ≤ 90) :
    446 * (1 - 89 * beta f) - 1 ≤ 19/20 * alpha e := by
  obtain ⟨eq,h,ha',_⟩ := eliminate he hf hf' r
  have ap : 0 < alpha e := div_pos (sub_pos.mpr he') he
  have bp : 0 < beta f := div_pos hf (sub_pos.mpr hf')
  have frac : (1:ℝ)/20 ≤ 1/A := one_div_le_one_div_of_le (by linarith) ha
  have y : beta f * (C-1) ≤ beta f * 89 :=
    mul_le_mul_of_nonneg_left (by linarith) bp.le
  calc
    _ ≤ 446 * (1 - beta f * (C - 1)) - 1 := by linarith
    _ ≤ B * (1 - beta f * (C - 1)) - 1 :=
      sub_le_sub (mul_le_mul_of_nonneg_right hb h.le) le_rfl
    _ = _ := eq.symm
    _ ≤ _ := by
      rw [mul_comm (19/20)]
      exact mul_le_mul_of_nonneg_left (by linarith) ap.le

/-- No third-row data or heating curve enter the bound. Only the second
floor is needed for the prospective through-port ratio. -/
theorem joint_cap {D E F : ℝ} (he : 0 < e) (he' : e < 1)
    (hf : 0 < f) (hf' : f < 1)
    (r : row e f A B C) (s : row e f D E F)
    (ha : 10 ≤ A) (hb : B ≤ 224) (hc : 28 ≤ C)
    (hd : D ≤ 20) (hh : 446 ≤ E) (hi : F ≤ 90) :
    3773 / 599580 ≤ beta f ∧ ∀ v : ℝ, 0 < v → gain f v < 160 := by
  have x := first_bound he he' hf hf' r ha hb hc
  have y := second_bound he he' hf hf' s hd hh hi
  have bound : 3773 / 599580 ≤ beta f := by linarith
  refine ⟨bound, ?_⟩
  intro v hv
  apply lt_trans (gainBounds hf hf' hv).2
  rw [div_lt_iff₀ hf]
  unfold beta at bound
  rw [le_div_iff₀ (sub_pos.mpr hf')] at bound
  linarith

end JointRings
