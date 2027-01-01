import Mathlib

/- For the constant-shape family the input lapse is proportional to r^q.
   Let y = r/a, x = y^(1+q). The unscaled proper-time integrand is
   y^q / sqrt(1-y^(2q)). We integrate in x to isolate the exponent.
   Relating this to a particular timelike geodesic requires the first
   integral and positive metric scales specified in the report. -/
noncomputable section
namespace PowerClock
open Filter Set Real MeasureTheory Topology

def elapsed (c d u : ℝ) := ∫ x in u^2..u, c / √(1 - x^d)
def index (w : ℝ) := 4*(1+w)/(1+3*w)

theorem change {y q : ℝ} (hy : 0 < y) (hq : 0 < q) :
    HasDerivAt (fun z : ℝ => z ^ (1+q)) ((1+q)*y^q) y ∧
    (y^(1+q))^(2*q/(1+q)) = y^(2*q) := by
  constructor
  · simpa only [one_mul, add_sub_cancel_left] using
      (hasDerivAt_id' y).rpow_const (p := 1+q) (Or.inl hy.ne')
  · rw [← Real.rpow_mul hy.le, mul_div_cancel₀ _ (show 1+q ≠ 0 by positivity)]

theorem conversion {q : ℝ} (hq : 0 < q) (t : ℝ) :
    let y := exp (-t/(1+q))
    y^(1+q) = exp (-t) ∧ (1/y)^4 = exp ((4/(1+q))*t) := by
  dsimp only
  constructor
  · rw [← Real.exp_mul, div_mul_cancel₀ _ (show 1+q ≠ 0 by positivity)]
  · rw [one_div, ← Real.exp_neg, ← Real.exp_natCast_mul]
    congr 1
    norm_num
    ring

set_option maxHeartbeats 600000 in
theorem bounds {c d u : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hu : 0 < u) (hs : u ≤ 1/2) (small : u^d ≤ 1/2) :
    (c/2)*u ≤ elapsed c d u ∧ elapsed c d u ≤ (2*c)*u := by
  have ab : u^2 ≤ u := by nlinarith
  have h (x : ℝ) (hx : x ∈ Icc (u^2) u) : 1/2 ≤ √(1-x^d) ∧ √(1-x^d) ≤ 1 := by
    have h1 : 0 ≤ x := le_trans (sq_nonneg u) hx.1
    have h2 := le_trans (rpow_le_rpow h1 hx.2 hd.le) small
    have hp := Real.rpow_nonneg h1 d
    have pp := sq_sqrt (show 0 ≤ 1-x^d by linarith)
    have pn := sqrt_nonneg (1-x^d)
    constructor <;> nlinarith
  have hi : IntervalIntegrable (fun x => c / √(1-x^d)) volume (u^2) u := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ab]
    have f : ContinuousOn (fun _ : ℝ => c) (Icc (u^2) u) := continuousOn_const
    have g : ContinuousOn (fun x : ℝ => √(1-x^d)) (Icc (u^2) u) :=
      (continuous_const.sub (Real.continuous_rpow_const hd.le)).sqrt.continuousOn
    refine f.div g ?_
    intro x hx
    exact (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (h x hx).1).ne'
  have ki (v : ℝ) : IntervalIntegrable (fun _ => v) volume (u^2) u :=
    continuous_const.intervalIntegrable _ _
  have low := intervalIntegral.integral_mono_on ab (ki c) hi (by
    intro x hx
    obtain ⟨hl,hh⟩ := h x hx
    rw [le_div_iff₀ (by linarith : 0 < √(1-x^d))]
    exact mul_le_of_le_one_right hc.le hh)
  have high := intervalIntegral.integral_mono_on ab hi (ki (2*c)) (by
    intro x hx
    obtain ⟨hl,hh⟩ := h x hx
    rw [div_le_iff₀ (by linarith : 0 < √(1-x^d))]
    nlinarith [mul_le_mul_of_nonneg_left hl hc.le])
  rw [intervalIntegral.integral_const, smul_eq_mul] at low high
  unfold elapsed
  constructor
  · apply le_trans _ low
    nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ c*u by positivity)]
  · apply le_trans high _
    nlinarith [show 0 ≤ c*u^2 by positivity]
private theorem rate (z : ℝ) :
    Tendsto (fun t : ℝ => 1 - log z / t) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_const_nhds (x := log z)).div_atTop (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id))

theorem exponent {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (g : ℝ) :
    Tendsto (fun t : ℝ => log (exp (g*t)) / log (1 / elapsed c d (exp (-t))))
      atTop (𝓝 g) := by
  have sm : Tendsto (fun t : ℝ => exp (-t) ^ d) atTop (𝓝 0) := by
    have e := ((Real.continuous_rpow_const hd.le).tendsto (0:ℝ)).comp
      Real.tendsto_exp_neg_atTop_nhds_zero
    rwa [Real.zero_rpow hd.ne'] at e
  have B : ∀ᶠ t : ℝ in atTop,
      1 - log (2*c) / t ≤ log (1 / elapsed c d (exp (-t))) / t ∧
      log (1 / elapsed c d (exp (-t))) / t ≤ 1 - log (c/2) / t := by
    filter_upwards [eventually_gt_atTop (0:ℝ),
      Real.tendsto_exp_neg_atTop_nhds_zero.eventually
        (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
      sm.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with t ht he hd2
    have H := bounds hc hd (exp_pos (-t)) (le_of_lt he) (le_of_lt hd2)
    have hpos : 0 < c/2*exp (-t) := by positivity
    have l := Real.log_le_log hpos H.1
    have h := Real.log_le_log (hpos.trans_le H.1) H.2
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at l h
    rw [one_div, Real.log_inv]
    constructor <;> field_simp <;> linarith
  have T : Tendsto (fun t : ℝ => log (1 / elapsed c d (exp (-t))) / t) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (rate (2*c)) (rate (c/2))
      (B.mono fun _ h => h.1) (B.mono fun _ h => h.2)
  have S := (tendsto_const_nhds (x := g) |>.div T (by norm_num))
  rw [div_one] at S
  apply S.congr'
  filter_upwards with t
  rw [Pi.div_apply, Real.log_exp, div_div_eq_mul_div]


theorem match_iff {w k : ℝ} (hw : 0 < w) (hk : k < 2) :
    index w = 4/(2-k) ↔ w = (1-k)/(1+k) := by
  by_cases hn : 1+k = 0
  · have eq : k = -1 := by linarith
    rw [eq, index, show (1:ℝ) + -1 = 0 by norm_num, div_zero]
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    constructor <;> intro H <;> linarith
  rw [index, div_eq_div_iff (by positivity) (show 2-k ≠ 0 by linarith),
    eq_div_iff hn]
  constructor <;> intro H <;> nlinarith

theorem calibration {w k : ℝ} (hw : 0 < w) (lo : 0 < k) (hi : k < 2/1000)
    (h : index w = 4/(2-k)) : 499/501 < w ∧ w < 1 := by
  have hk : 0 < 1+k := by linarith
  rw [(match_iff hw (by linarith)).mp h, lt_div_iff₀ hk, div_lt_iff₀ hk]
  constructor <;> linarith

theorem state_law {w : ℝ} (hw : 0 < w) : 4/(1+2*w/(1+w)) = index w := by
  unfold index
  field_simp
  ring

#print axioms change
#print axioms conversion
#print axioms bounds
#print axioms exponent
#print axioms match_iff
#print axioms calibration
#print axioms state_law
end PowerClock
