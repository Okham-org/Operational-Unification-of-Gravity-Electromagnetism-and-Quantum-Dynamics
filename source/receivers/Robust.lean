import Mathlib

/-! A deterministic error analysis for the two-receiver protocol of §19.3.9.
The slopes a,b are reciprocal gains. The affine constant is a weighted
combination of two stationary additive offsets. A line test concerns
the conservation equation. Physical nonnegative deposits also constrain
the individual offsets, as described by offset_criterion below. -/

noncomputable section
namespace RobustReceiver

variable {ι : Type*} {a b C E F e : ℝ}

/-- The two coordinate errors may vary separately within the same radius. -/
def Row (a b C E x y e : ℝ) : Prop :=
  ∃ X Y : ℝ, |X - x| ≤ e ∧ |Y - y| ≤ e ∧ a*X + b*Y = E + C

theorem row_iff (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    Row a b C E x y e ↔ |a*x + b*y - E - C| ≤ (a+b)*e := by
  constructor
  · rintro ⟨X,Y,hx,hy,h⟩
    rw [abs_le] at hx hy ⊢
    constructor
    · linarith [mul_le_mul_of_nonneg_left hx.2 ha.le, mul_le_mul_of_nonneg_left hy.2 hb.le]
    · linarith [mul_le_mul_of_nonneg_left hx.1 ha.le, mul_le_mul_of_nonneg_left hy.1 hb.le]
  · intro h
    let d := (a*x + b*y - E - C)/(a+b)
    have hpos := add_pos ha hb
    have hd : |d| ≤ e := by
      unfold d
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, mul_comm e]
      exact h
    refine ⟨x-d, y-d, by simpa using hd, by simpa using hd, ?_⟩
    unfold d
    field_simp
    ring

/-- After fixing reciprocal gains this eliminates all coordinate errors
and the unknown common intercept, even for different calibrated totals. -/
theorem joint_iff [Fintype ι] [Nonempty ι] (ha : 0 < a) (hb : 0 < b)
    (x y t s : ι → ℝ) :
    (∃ c : ℝ, ∀ i, Row a b c (t i) (x i) (y i) (s i)) ↔
      ∀ i j, a*(x i-x j) + b*(y i-y j) - (t i-t j) ≤ (a+b)*(s i+s j) := by
  let low (i : ι) := a*x i + b*y i - t i - (a+b)*s i
  constructor
  · rintro ⟨c,h⟩ i j
    have u := abs_le.mp ((row_iff ha hb _ _).mp (h i))
    have v := abs_le.mp ((row_iff ha hb _ _).mp (h j))
    linarith
  · intro h
    obtain ⟨k,_,top⟩ := Finset.exists_max_image Finset.univ low Finset.univ_nonempty
    refine ⟨low k, fun i => (row_iff ha hb _ _).mpr (abs_le.mpr ?_)⟩
    have le := top i (Finset.mem_univ _)
    unfold low at le ⊢
    constructor <;> linarith [h k i]

/-- For corrected readings already on a line, this additional test is
equivalent to existence of two fixed zeros giving nonnegative deposits. -/
theorem offset_criterion [Fintype ι] [Nonempty ι]
    (ha : 0 < a) (hb : 0 < b) (x y : ι → ℝ) :
    (∃ u v : ℝ, a*u + b*v = C ∧ ∀ i, u ≤ x i ∧ v ≤ y i) ↔
      ∀ i j, C ≤ a*x i + b*y j := by
  constructor
  · rintro ⟨u,v,h,hn⟩ i j
    rw [← h]
    exact add_le_add (mul_le_mul_of_nonneg_left (hn i).1 ha.le)
      (mul_le_mul_of_nonneg_left (hn j).2 hb.le)
  · intro h
    obtain ⟨k,_,bot⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
    refine ⟨x k, (C-a*x k)/b, ?_, fun i => ⟨bot i (Finset.mem_univ _), ?_⟩⟩
    · field_simp
      ring
    · rw [div_le_iff₀ hb]
      linarith [h k i]

def Sample (a b C E e : ℝ) : Prop :=
  Row a b C E 2 6 e ∧ Row a b C E 6 2 e ∧ Row a b C E 3 4 e

/-- Synthetic points from §19.3.9. The witness even has zero offsets
and strictly positive corrected readings. -/
theorem threshold (hE : 0 < E) :
    (∃ a b C : ℝ, 0 < a ∧ 0 < b ∧ Sample a b C E e) ↔ 1/4 ≤ e := by
  constructor
  · rintro ⟨a,b,c,ha,hb,h₁,h₂,h₃⟩
    have u := abs_le.mp ((row_iff ha hb _ _).mp h₁)
    have v := abs_le.mp ((row_iff ha hb _ _).mp h₂)
    have w := abs_le.mp ((row_iff ha hb _ _).mp h₃)
    apply le_of_mul_le_mul_left _ (add_pos ha hb)
    linarith only [u.2,v.2,w.1]
  · intro he
    refine ⟨2*E/15,2*E/15,0,by positivity,by positivity, ?_,?_,?_⟩
    · exact ⟨7/4,23/4,by norm_num; linarith,by norm_num; linarith,by ring⟩
    · exact ⟨23/4,7/4,by norm_num; linarith,by norm_num; linarith,by ring⟩
    · exact ⟨13/4,17/4,by norm_num; linarith,by norm_num; linarith,by ring⟩

/-- For a fixed E, rescaling the two reciprocal gains can be absorbed
by a new intercept. For 0 < t ≤ 1 even physical feasibility persists. -/
theorem rescale (x y : ι → ℝ) (hE : 0 ≤ E) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ i, a*x i + b*y i = E+C)
    (hpos : ∀ i j, C ≤ a*x i + b*y j)
    {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) :
    0 < t*a ∧ 0 < t*b ∧
    (∀ i, (t*a)*x i + (t*b)*y i = E+(t*(E+C)-E)) ∧
    ∀ i j, t*(E+C)-E ≤ (t*a)*x i + (t*b)*y j := by
  refine ⟨mul_pos ht ha,mul_pos ht hb,?_,?_⟩
  · intro i
    linear_combination t * h i
  · intro i j
    linarith [mul_le_mul_of_nonneg_left (hpos i j) ht.le,
      mul_le_mul_of_nonneg_right h1 hE]

/-- Initial scans 1 and 2 have equal delivered energy E. A third
same-energy record can test collinearity. Record 4 has calibrated F ≠ E.
The determinant below is invariant under the two unknown offsets. -/
def det (x₁ y₁ x₂ y₂ x₄ y₄ : ℝ) :=
  (y₁-y₂)*(x₄-x₁) + (x₂-x₁)*(y₄-y₁)

variable {x₁ y₁ x₂ y₂ x₄ y₄ : ℝ}

theorem identify (hs : y₁ ≠ y₂) (ht : F ≠ E)
    (p : a*x₁ + b*y₁ = E+C) (q : a*x₂ + b*y₂ = E+C)
    (r : a*x₄ + b*y₄ = F+C) :
    det x₁ y₁ x₂ y₂ x₄ y₄ ≠ 0 ∧
    a = (F-E)*(y₁-y₂) / det x₁ y₁ x₂ y₂ x₄ y₄ ∧
    b = (F-E)*(x₂-x₁) / det x₁ y₁ x₂ y₂ x₄ y₄ ∧
    C = a*x₁ + b*y₁ - E := by
  have ha : a*det x₁ y₁ x₂ y₂ x₄ y₄ = (F-E)*(y₁-y₂) := by
    unfold det
    linear_combination (y₁-y₂)*(r-p) + (y₄-y₁)*(q-p)
  have dn : det x₁ y₁ x₂ y₂ x₄ y₄ ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at ha
    exact (mul_ne_zero (sub_ne_zero.mpr ht) (sub_ne_zero.mpr hs)) ha.symm
  refine ⟨dn,(eq_div_iff dn).mpr ha,(eq_div_iff dn).mpr ?_,by linarith⟩
  unfold det
  linear_combination (x₂-x₁)*(r-p) - (x₄-x₁)*(q-p)

/-- Conversely the recovered coefficients always interpolate the three
calibration records. Positivity and the separate zero test still apply. -/
theorem interpolate (dn : det x₁ y₁ x₂ y₂ x₄ y₄ ≠ 0) (E F : ℝ) :
    let a := (F-E)*(y₁-y₂) / det x₁ y₁ x₂ y₂ x₄ y₄
    let b := (F-E)*(x₂-x₁) / det x₁ y₁ x₂ y₂ x₄ y₄
    let c := a*x₁+b*y₁-E
    a*x₁+b*y₁=E+c ∧ a*x₂+b*y₂=E+c ∧ a*x₄+b*y₄=F+c := by
  dsimp only
  refine ⟨by ring, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    unfold det
    ring

/-- Equality in the threshold forces equal gains, even with arbitrary
stationary offsets. The intercept fixes the corrected sum to 15/2. -/
theorem boundary (ha : 0 < a) (hb : 0 < b) (h : Sample a b C E (1/4)) :
    a = b ∧ E+C = (15/2)*a := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  have u := abs_le.mp ((row_iff ha hb _ _).mp h₁)
  have v := abs_le.mp ((row_iff ha hb _ _).mp h₂)
  have w := abs_le.mp ((row_iff ha hb _ _).mp h₃)
  constructor <;> linarith only [u.2,v.2,w.1]

/-- At fixed zeros u,v an admissible reading must allocate a nonnegative
amount to each receiver, with the two amounts summing exactly to E. -/
def Physical (a b u v E x y e : ℝ) : Prop :=
  ∃ X Y : ℝ, |X-x| ≤ e ∧ |Y-y| ≤ e ∧
    u ≤ X ∧ v ≤ Y ∧ a*(X-u) + b*(Y-v) = E

theorem on_line {u v x y : ℝ} (h : Physical a b u v E x y e) :
    Row a b (a*u+b*v) E x y e := by
  obtain ⟨X,Y,hx,hy,_,_,hp⟩ := h
  exact ⟨X,Y,hx,hy,by linarith⟩

/-- This extra requirement preserves the exact threshold for the sample. -/
theorem physical_threshold (hE : 0 < E) :
    (∃ a b u v : ℝ, 0 < a ∧ 0 < b ∧
      Physical a b u v E 2 6 e ∧ Physical a b u v E 6 2 e ∧
      Physical a b u v E 3 4 e) ↔ 1/4 ≤ e := by
  constructor
  · rintro ⟨a,b,u,v,ha,hb,h₁,h₂,h₃⟩
    exact (threshold hE).mp
      ⟨a,b,a*u+b*v,ha,hb,on_line h₁,on_line h₂,on_line h₃⟩
  · intro he
    refine ⟨2*E/15,2*E/15,0,0,by positivity,by positivity, ?_,?_,?_⟩
    · refine ⟨7/4,23/4,?_,?_,by norm_num,by norm_num,by ring⟩ <;> norm_num <;> linarith
    · refine ⟨23/4,7/4,?_,?_,by norm_num,by norm_num,by ring⟩ <;> norm_num <;> linarith
    · refine ⟨13/4,17/4,?_,?_,by norm_num,by norm_num,by ring⟩ <;> norm_num <;> linarith

#print axioms row_iff
#print axioms joint_iff
#print axioms offset_criterion
#print axioms threshold
#print axioms rescale
#print axioms identify
#print axioms interpolate
#print axioms boundary
#print axioms on_line
#print axioms physical_threshold
end RobustReceiver
