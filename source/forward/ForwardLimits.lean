import OpticalResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! No fitted contrast or absolute transmission is an input. T₃₁ and T₁₃
are opposite weak-probe transmissions taken in separate preparations.
A quantitative restriction requires a relation between the splitter at
the pump and probe wavelengths. -/
noncomputable section
namespace ForwardLimits
open RelationalOptics

theorem floor_bound {e z : ℝ} (he : 0 ≤ e) (hf : e ≤ 1) (hz : 0 ≤ z) :
    0 ≤ pass e z ∧ pass e z ≤ 1 := by
  unfold pass
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

/-- Eliminate a lower bound on the weak detuning from the pass formula. -/
theorem stronger_floor {e z w m : ℝ} (he : 0 ≤ e) (hf : e < 1)
    (hz : 0 ≤ z) (hm : 0 ≤ m) (hm' : m ≤ 1) (hw : m^2*z ≤ w) :
    m^2 * pass e z ≤ (1-(1-m^2)*pass e z) * pass e w := by
  have hp := (floor_bound he hf.le hz).2
  have ha : 0 ≤ 1-m^2 := by nlinarith
  have hg : 0 ≤ 1-(1-m^2)*pass e z := by nlinarith
  have hw' : pass e (m^2*z) ≤ pass e w := by
    rcases hw.eq_or_lt with h|h
    · rw [h]
    · exact (oppositeResponses hf (by positivity) h).1.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw' hg)
  have hc := mul_nonneg (mul_nonneg ha he) (sub_nonneg.mpr hf.le)
  unfold pass
  field_simp
  linarith only [hc]

theorem cubic_max {p m : ℝ} (hp : 0 ≤ p) (hm : 0 ≤ m) (hm' : m ≤ 1/2) :
    p^2 * (1-(1-m^2)*p) ≤ 64/243 := by
  have h : 0 ≤ 1/4-m^2 := by nlinarith
  have h1 := mul_nonneg h (pow_nonneg hp 3)
  have h2 := mul_nonneg (sq_nonneg (9*p-8)) (show 0 ≤ 9*p+4 by positivity)
  linarith only [h1,h2]

/-- m is the weak/strong effective pump feed ratio, b the reciprocal
power transmission of the minor probe branch. This version allows b ≠ m. -/
theorem scaled_inequality {e z w m b : ℝ} (he : 0 ≤ e) (hf : e < 1)
    (hz : 0 ≤ z) (hm : 0 ≤ m) (hm' : m ≤ 1/2) (hw : m^2*z ≤ w)
    (hb : 0 ≤ b) :
    m^2 * (b*pass e z)^3 ≤ (64/243)*b^2*(b*pass e w) := by
  have hp := (floor_bound he hf.le hz).1
  have ht := (floor_bound he hf.le (show 0 ≤ w from le_trans (by positivity) hw)).1
  have h1 := stronger_floor he hf hz hm (by linarith) hw
  have h2 := cubic_max hp hm hm'
  have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (pass e z))
  have h4 := mul_le_mul_of_nonneg_right h2 ht
  have h5 : m^2 * (pass e z)^3 ≤ (64/243)*pass e w := by linarith only [h3,h4]
  linarith only [mul_le_mul_of_nonneg_left h5 (pow_nonneg hb 3)]

theorem no_scale {e z w m b : ℝ} (he : 0 ≤ e) (hf : e < 1)
    (hz : 0 ≤ z) (hm : 0 < m) (hm' : m ≤ 1/2) (hw : m^2*z ≤ w)
    (hb : 0 ≤ b) (hbm : b ≤ m) :
    243*(b*pass e z)^3 ≤ 64*(b*pass e w) := by
  have ht := (floor_bound he hf.le (show 0 ≤ w from le_trans (by positivity) hw)).1
  have h := scaled_inequality he hf hz hm.le hm' hw hb
  have h' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hbm 2)
    (mul_nonneg hb ht)
  apply le_of_mul_le_mul_left _ (pow_pos hm 2)
  linarith only [h,h']

/-- The factor 64/243 is attained in the inclusive algebraic domain. -/
theorem limiting_example :
    243*((1/2:ℝ)*pass 0 8)^3 = 64*((1/2:ℝ)*pass 0 2) := by
  norm_num [pass]


/-- The extra inter-band condition cannot simply be dropped.
This is a dimensionless counterexample in the two-feed reduction. -/
theorem wavelength_control :
    let m : ℝ := 17/128
    let b : ℝ := 2/5
    let z : ℝ := 2*1^2
    let w : ℝ := 2*(1/4)^2
    let e : ℝ := 1/100
    0 < m ∧ m < b ∧ b < 1/2 ∧
    drive 1 (1/4) = m * drive 1 1 ∧ m^2*z ≤ w ∧
    64*b*pass e w < 243*(b*pass e z)^3 ∧
    243*m^2*(b*pass e z)^3 ≤ 64*b^2*(b*pass e w) := by
  norm_num [pass,drive]
end ForwardLimits
