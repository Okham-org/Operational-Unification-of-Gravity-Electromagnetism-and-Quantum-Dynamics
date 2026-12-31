import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An alternative clock law on one site

The field stiffness is 1. The energy cost of a local load E at a fixed
field t is E times the clock factor, after restoring the local energy.
The source in the stationarity condition instead depends on the derivative
of the factor. This calculation uses no path dependence or mixed derivatives.
-/

namespace AlternativeStudy
noncomputable section

open Real Filter Set

def rate (t : ℝ) : ℝ := sqrt (1+t^2) + t
def action (t E : ℝ) : ℝ := t^2/2 + E * (rate t - 1)
def source (t E : ℝ) : ℝ := E * deriv rate t

def site : ℝ := -3/4
def load : ℝ := 15/8

theorem rate_pos (t : ℝ) : 0 < rate t := by
  have h : -t < sqrt (1+t^2) := lt_sqrt_of_sq_lt (by nlinarith)
  unfold rate
  linarith

theorem rate_derivative (t : ℝ) :
    HasDerivAt rate (rate t / sqrt (1+t^2)) t := by
  have h : 0 < 1 + t^2 := by positivity
  have ht := (hasDerivAt_id' t)
  have d := ((((ht.fun_pow 2).const_add 1).sqrt h.ne').add ht)
  apply d.congr_deriv
  unfold rate
  have hn := (sqrt_pos_of_pos h).ne'
  norm_num
  field_simp
  ring

theorem rate_increasing : StrictMono rate := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(rate_derivative t).deriv]
  exact div_pos (rate_pos t) (by positivity)

theorem normalized : rate 0 = 1 ∧ deriv rate 0 = 1 := by
  rw [(rate_derivative 0).deriv]
  norm_num [rate]

/-- Reflection inverts the rate even though translations do not compose. -/
theorem reciprocal (t : ℝ) : rate (-t) * rate t = 1 := by
  simp only [rate, neg_sq]
  nlinarith [sq_sqrt (show 0 ≤ 1 + t^2 by positivity)]

theorem rate_at_site : rate site = 1/2 ∧ deriv rate site = 2/5 := by
  have r : sqrt (1 + site^2) = 5/4 := by
    rw [sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    norm_num [site]
  rw [(rate_derivative site).deriv]
  unfold rate
  rw [r]
  norm_num [site]

theorem fails_composition : rate site * rate site < rate (site + site) := by
  rw [rate_at_site.1]
  have h : 7/4 < sqrt (1 + (site + site)^2) :=
    lt_sqrt_of_sq_lt (by norm_num [site])
  unfold rate
  unfold site at *
  linarith

theorem not_exponential : ¬∃ k : ℝ, ∀ t, rate t = exp (k*t) := by
  rintro ⟨k, h⟩
  have bad := fails_composition
  rw [h, h, mul_add, exp_add] at bad
  exact lt_irrefl _ bad

theorem field_derivative (t E : ℝ) :
    HasDerivAt (fun z => action z E) (t + source t E) t := by
  have d := (((hasDerivAt_id' t).fun_pow 2).div_const 2).add
    (((rate_derivative t).sub_const 1).const_mul E)
  apply d.congr_deriv
  rw [source, (rate_derivative t).deriv]
  norm_num

theorem load_derivative (t E : ℝ) :
    HasDerivAt (action t) (rate t - 1) E := by
  simpa only [one_mul, action] using!
    (((hasDerivAt_id' E).mul_const (rate t - 1)).const_add (t^2/2))

theorem source_values :
    source site load = 3/4 ∧ load * rate site = 15/16 ∧
    source site load ≠ load * rate site := by
  rw [source, rate_at_site.1, rate_at_site.2]
  norm_num [load]

theorem stationary : HasDerivAt (fun z => action z load) 0 site := by
  have h := field_derivative site load
  rwa [source_values.1, show site + 3/4 = 0 by norm_num [site]] at h

/-- The tangent estimate for the square root follows by squaring. -/
theorem tangent (t : ℝ) : (4 + 2*t)/5 ≤ rate t := by
  have h : (4 - 3*t)/5 ≤ sqrt (1+t^2) :=
    le_sqrt_of_sq_le (by nlinarith [sq_nonneg (4*t+3)])
  unfold rate
  linarith

/-- A lower quadratic touches the action at the specified field and load. -/
theorem lower (t E : ℝ) (h : 0 ≤ E) :
    (t + 2*E/5)^2/2 - E/5 - 2*E^2/25 ≤ action t E := by
  unfold action
  linarith only [mul_le_mul_of_nonneg_left (tangent t) h]

theorem at_site (E : ℝ) : action site E = 9/32 - E/2 := by
  rw [action, rate_at_site.1]
  unfold site
  ring

theorem quadratic_gap (t : ℝ) :
    action site load + (t - site)^2 / 2 ≤ action t load := by
  have h := lower t load (by norm_num [load])
  rw [at_site]
  unfold site load at *
  linarith

theorem unique_global_minimum (t : ℝ) :
    (∀ v, action t load ≤ action v load) ↔ t = site := by
  constructor
  · intro h
    have q := quadratic_gap t
    by_contra ne
    linarith only [h site, q, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
  · rintro rfl v
    linarith only [quadratic_gap v, sq_nonneg (v - site)]

/-- The infimum as a function of load. Only nonnegative loads enter
the estimates below, and the tested load is strictly positive. -/
def value (E : ℝ) : ℝ := ⨅ t : ℝ, action t E

theorem bounds (E : ℝ) (h : 0 ≤ E) :
    -E/5 - 2*E^2/25 ≤ value E ∧ value E ≤ 9/32 - E/2 := by
  have lo (t : ℝ) : -E/5 - 2*E^2/25 ≤ action t E := by
    linarith only [lower t E h, sq_nonneg (t + 2*E/5)]
  refine ⟨le_ciInf lo, ?_⟩
  rw [← at_site]
  exact ciInf_le ⟨-E/5 - 2*E^2/25, forall_mem_range.mpr lo⟩ site

theorem value_at_load : value load = -21/32 := by
  have h := bounds load (by norm_num [load])
  unfold load at *
  linarith

/-- Re-optimizing the field changes the fixed-field cost by at most
a quadratic remainder, so both costs have the same marginal at this load. -/
theorem remainder (E : ℝ) (h : 0 ≤ E) :
    -(2/25) * (E - load)^2 ≤ value E - value load - (E - load) * (-1/2) ∧
    value E - value load - (E - load) * (-1/2) ≤ 0 := by
  rw [value_at_load]
  unfold load
  obtain ⟨lo, hi⟩ := bounds E h
  constructor <;> linarith

theorem value_derivative : HasDerivAt value (-1/2) load := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Ioi_mem_nhds (show (0:ℝ) < load by norm_num [load]),
    Metric.ball_mem_nhds load hε] with E hE he
  rw [Metric.mem_ball, Real.dist_eq] at he
  have hs : (E - load)^2 ≤ ε * |E - load| := by
    rw [← sq_abs, pow_two]
    exact mul_le_mul_of_nonneg_right he.le (abs_nonneg _)
  obtain ⟨lo, hi⟩ := remainder E (le_of_lt hE)
  simp only [smul_eq_mul, Real.norm_eq_abs, abs_of_nonpos hi]
  linarith only [hs, lo, sq_nonneg (E - load)]

theorem total_marginal :
    HasDerivAt (fun E => value E + E) (rate site) load := by
  apply (value_derivative.add (hasDerivAt_id' load)).congr_deriv
  rw [rate_at_site.1]
  norm_num

end
end AlternativeStudy
