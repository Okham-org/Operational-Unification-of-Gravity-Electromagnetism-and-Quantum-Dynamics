import Mathlib.Tactic

/-!
# Comparing responses to one transfer with two clock transitions

Take two stationary, spherical vacuum exteriors with the same areal radii
A and B = 2A. A clock transition supplies the squared ratio of inner to
outer rates. The exterior ratio law and the conversion from energy to
compactness are physical hypotheses. No experiment is inferred from them.
-/

noncomputable section
namespace PhysicalTrials

/-- Predicted squared inner/outer rate ratio at compactness z = μ/A. -/
def ratio (z : ℝ) := (1 - 2*z) / (1 - z)

/-- The compactness read out under the exterior model. -/
def compact (s : ℝ) := (1 - s) / (2 - s)

theorem domain {z : ℝ} (hz : 0 ≤ z) (hu : z < 1/2) :
    0 < ratio z ∧ ratio z ≤ 1 := by
  have hp : 0 < 1 - z := by linarith
  exact ⟨div_pos (by linarith) hp, (div_le_one hp).mpr (by linarith)⟩

theorem recover {z : ℝ} (hu : z < 1/2) : compact (ratio z) = z := by
  have hp : 0 < 1 - z := by linarith
  have h : 0 < 2 - ratio z := by
    unfold ratio
    rw [sub_pos, div_lt_iff₀ hp]
    linarith
  rw [compact, div_eq_iff h.ne', ratio]
  field_simp
  ring

theorem change {a b : ℝ} (ha : a < 1/2) (hb : b < 1/2) :
    ratio b - ratio a = -(b-a) / ((1-a)*(1-b)) := by
  have pa : 0 < 1-a := by linarith
  have pb : 0 < 1-b := by linarith
  unfold ratio
  field_simp
  ring

/-- A common prediction P must hold in each channel separately. -/
theorem forecast {a b A K E : ℝ} (ha : a < 1/2) (hb : b < 1/2) (hA : 0 < A)
    (transfer : A*b - A*a = K*E) :
    compact (ratio b) - compact (ratio a) = K*E/A := by
  rw [recover ha, recover hb, eq_div_iff hA.ne', ← transfer]
  ring

/-- Deterministic errors on squared ratios transfer to the reconstructed
compactness with a Lipschitz constant of one when both inputs are ≤ 1. -/
theorem stability {s t : ℝ} (hs : s ≤ 1) (ht : t ≤ 1) :
    |compact t - compact s| ≤ |t - s| := by
  have ps : 0 < 2 - s := by linarith
  have pt : 0 < 2 - t := by linarith
  have eq : compact t - compact s = (s-t) / ((2-s)*(2-t)) := by
    unfold compact
    field_simp
    ring
  have h : 1 ≤ (2-s)*(2-t) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  rw [eq, abs_div, abs_of_pos (mul_pos ps pt), abs_sub_comm s]
  exact div_le_self (abs_nonneg _) h

theorem transfer_error {s t a b u v : ℝ} (hs : s ≤ 1) (ht : t ≤ 1)
    (ha : 0 ≤ a) (ha' : a < 1/2) (hb : 0 ≤ b) (hb' : b < 1/2)
    (e₁ : |s - ratio a| ≤ u) (e₂ : |t - ratio b| ≤ v) :
    |(compact t - compact s) - (b-a)| ≤ u + v := by
  have x := (stability (domain ha ha').2 hs).trans e₁
  have y := (stability (domain hb hb').2 ht).trans e₂
  rw [recover ha'] at x
  rw [recover hb'] at y
  obtain ⟨xl, xh⟩ := abs_le.mp x
  obtain ⟨yl, yh⟩ := abs_le.mp y
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- If c and e estimate the field slope per radius and energy transfer,
their product error includes a cross term. -/
theorem prediction_error {c e C E u v : ℝ} (hc : |C-c| ≤ u) (he : |E-e| ≤ v) :
    |C*E-c*e| ≤ |c| * v + |e| * u + u*v := by
  calc
    |C*E-c*e| = |(c*(E-e) + e*(C-c)) + (C-c)*(E-e)| := by congr 1; ring
    _ ≤ |c*(E-e) + e*(C-c)| + |(C-c)*(E-e)| := abs_add_le _ _
    _ ≤ |c*(E-e)| + |e*(C-c)| + |(C-c)*(E-e)| :=
      add_le_add_left (abs_add_le _ _) _
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_mul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left he (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hc (abs_nonneg _)))
        (mul_le_mul hc he (abs_nonneg _) ((abs_nonneg _).trans hc))

/-- Each observation supplies an interval for the *same* unknown transfer.
The model is compatible at this scalar level iff all three pairs overlap.
This makes no independence or distributional assumption on the errors. -/
theorem common_iff {x y p u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    (∃ d : ℝ, |x-d| ≤ u ∧ |y-d| ≤ v ∧ |p-d| ≤ w) ↔
      |x-y| ≤ u+v ∧ |x-p| ≤ u+w ∧ |y-p| ≤ v+w := by
  simp only [abs_le]
  constructor
  · rintro ⟨d, ⟨a,b⟩, ⟨c,e⟩, ⟨f,g⟩⟩
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · rintro ⟨⟨a,b⟩, ⟨c,e⟩, ⟨f,g⟩⟩
    let d := max (x-u) (max (y-v) (p-w))
    have lx : x-u ≤ d := le_max_left _ _
    have ly : y-v ≤ d := le_trans (le_max_left _ _) (le_max_right _ _)
    have lp : p-w ≤ d := le_trans (le_max_right _ _) (le_max_right _ _)
    have ux : d ≤ x+u := max_le (by linarith) (max_le (by linarith) (by linarith))
    have uy : d ≤ y+v := max_le (by linarith) (max_le (by linarith) (by linarith))
    have up : d ≤ p+w := max_le (by linarith) (max_le (by linarith) (by linarith))
    exact ⟨d, ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

/-- Two separate comparisons with a broad forecast can miss disagreement. -/
theorem synthetic :
    |(1 : ℝ)-3| ≤ 1+2 ∧ |(5 : ℝ)-3| ≤ 1+2 ∧
      ¬ ∃ d : ℝ, |1-d| ≤ 1 ∧ |5-d| ≤ 1 ∧ |3-d| ≤ 2 := by
  rw [common_iff (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Illustrative signal size only, using the printed CODATA central value
of G in SI, A = 1 m and transferred energy 10⁹ J. -/
def bench : ℝ := ((667430 : ℝ) / 10^16) * 10^9 / 299792458^4

theorem benchmark : 8262 / (10:ℝ)^39 < bench ∧ bench < 8263 / (10:ℝ)^39 := by
  norm_num [bench]

theorem signal {a b : ℝ} (ha : a < 1/1000) (hb : b < 1/1000)
    (he : b-a = bench) : |ratio b - ratio a| < 9 / (10:ℝ)^36 := by
  have low : 0 < bench := by unfold bench; positivity
  have m : (999/1000:ℝ)^2 ≤ (1-a)*(1-b) := by
    rw [pow_two]
    exact mul_le_mul (by linarith only [ha]) (by linarith only [hb]) (by norm_num) (by linarith only [ha])
  have pd : 0 < (1-a)*(1-b) := lt_of_lt_of_le (by norm_num) m
  rw [change (by linarith) (by linarith), he, abs_div, abs_neg, abs_of_pos low,
      abs_of_pos pd, div_lt_iff₀ pd]
  linarith only [benchmark.2, m]

/-- Returning to the (unsquared) ratio preserves an extremely small
signal on the chosen weak-compactness interval. -/
theorem rate_signal {a b x y : ℝ} (ha : a < 1/1000) (hb : b < 1/1000)
    (he : b-a = bench) (hx : 0 < x) (hy : 0 < y)
    (sx : x^2 = ratio a) (sy : y^2 = ratio b) :
    |y-x| < 5 / (10:ℝ)^36 := by
  have large {u z : ℝ} (hu : 0 < u) (hz : z < 1/1000) (eq : u^2 = ratio z) :
      9/10 < u := by
    have d : 0 < 1-z := by linarith
    have p : 81/100 < u^2 := by rw [eq, ratio, lt_div_iff₀ d]; linarith
    by_contra! h
    nlinarith
  have up : 18/10 < y+x := by linarith only [large hx ha sx, large hy hb sy]
  have z := signal ha hb he
  rw [← sx, ← sy, sq_sub_sq, abs_mul, abs_of_pos (add_pos hy hx)] at z
  by_contra! h
  have low := mul_le_mul h up.le (by norm_num) (abs_nonneg _)
  linarith only [low,z]

end PhysicalTrials
