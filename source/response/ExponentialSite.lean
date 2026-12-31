import PacketResponse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A single conservative site with a nonlinear source

Section 16.10.2, unit stiffness and fixed boundary: u + q exp(u) = 0.
The clock N = exp(u) therefore satisfies log N = -q N. Here U is total
energy, including the direct loading cost, so its marginal is N.
-/

noncomputable section
namespace ExponentialSite

def Site (q n : ℝ) : Prop := 0 < n ∧ Real.log n = -q * n

def Law (N : ℝ → ℝ) (H : ℝ) : Prop :=
  ∀ q, ResponseLaw.inside H q → Real.log (N q) = -q * N q

variable {x y u v H : ℝ} {U N : ℝ → ℝ}

theorem unit (h : Site 0 u) : u = 1 := by
  rw [← Real.exp_log h.1, h.2, neg_zero, zero_mul, Real.exp_zero]

theorem unique (hx : 0 ≤ x) (a : Site x u) (b : Site x v) : u = v := by
  rcases lt_trichotomy u v with h | h | h
  · have l := Real.log_lt_log a.1 h
    nlinarith only [l, a.2, b.2, mul_le_mul_of_nonneg_left h.le hx]
  · exact h
  · have l := Real.log_lt_log b.1 h
    nlinarith only [l, a.2, b.2, mul_le_mul_of_nonneg_left h.le hx]

theorem exists_unique (hx : 0 ≤ x) : ∃! n, Site x n := by
  let f (z : ℝ) := Real.log z + x * z
  have p := Real.exp_pos (-x)
  have l := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have c : ContinuousOn f (Set.Icc (Real.exp (-x)) 1) := by
    intro z hz
    exact ((Real.continuousAt_log (p.trans_le hz.1).ne').add
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have bounds : 0 ∈ Set.Icc (f (Real.exp (-x))) (f 1) := by
    simp only [Set.mem_Icc, f, Real.log_exp, Real.log_one, zero_add, mul_one]
    exact ⟨by nlinarith, hx⟩
  obtain ⟨n, hn, e⟩ := intermediate_value_Icc l c bounds
  have a : Site x n := ⟨p.trans_le hn.1, by unfold f at e; linarith⟩
  exact ⟨n, a, fun _ b => unique hx b a⟩

theorem decreasing (hx : 0 ≤ x) (hxy : x < y) (a : Site x u) (b : Site y v) :
    v < u := by
  by_contra! h
  have h₁ := mul_le_mul_of_nonneg_left h hx
  have h₂ := mul_lt_mul_of_pos_right hxy b.1
  linarith only [Real.log_le_log a.1 h, a.2, b.2, h₁, h₂]

/-- A three-reading strict bound, valid at every admissible step. -/
theorem finite_test (hx : 0 < x) (a : Site x u) (b : Site (x + x) v) :
    u ^ 2 < v ∧ (1 - u)^2 < v - 2*u + 1 := by
  have d := decreasing hx.le (by linarith) a b
  have l : Real.log (u*u) < Real.log v := by
    rw [Real.log_mul a.1.ne' a.1.ne', a.2, b.2]
    nlinarith only [mul_lt_mul_of_pos_left d hx]
  have z : u ^ 2 < v := by
    rw [pow_two]
    exact (Real.log_lt_log_iff (mul_pos a.1 a.1) b.1).mp l
  exact ⟨z, by nlinarith only [z]⟩

theorem contrast (c : PacketResponse.Calibration U N H) (s : Law N H)
    (hx : 0 < x) (hi : x+x ≤ H) :
    (N x) ^ 2 < N (x+x) ∧ (1 - N x)^2 < N (x+x) - 2*N x + N 0 := by
  have site (q : ℝ) (h : ResponseLaw.inside H q) : Site q (N q) :=
    ⟨c.positive q h, s q h⟩
  rw [unit (site 0 ⟨le_rfl, c.width.le⟩)]
  exact finite_test hx (site x ⟨hx.le, by linarith⟩) (site _ ⟨by linarith, hi⟩)

/-- The pairwise model would require an exactly vanishing second difference
of the marginal rate. A positive-width window always admits a failing step. -/
theorem not_pairwise (c : PacketResponse.Calibration U N H) (s : Law N H) :
    ¬ PacketResponse.Pairwise U H := by
  intro p
  have hp := c.width
  have h : 0 < H/2 := by linarith
  have total : H/2 + H/2 ≤ H := by linarith
  linarith only [(contrast c s h total).2, sq_nonneg (1 - N (H/2)),
    PacketResponse.local_add c p h.le h.le total]

theorem not_square (c : PacketResponse.Calibration U N H) (s : Law N H) (k : ℝ) :
    ¬ PacketResponse.Square U N H k := by
  intro sq
  have line := PacketResponse.local_of_square c sq
  apply not_pairwise c s
  intro q a b hq ha hb hi
  rw [PacketResponse.pair_formula c line hq ha hb hi,
    PacketResponse.pair_formula c line le_rfl ha hb (by linarith)]

/-- A quantitative continuity bound follows from log z ≤ z - 1. -/
theorem stability (hx : 0 ≤ x) (hxy : x ≤ y) (a : Site x u) (b : Site y v) :
    |u - v| ≤ y - x := by
  rcases hxy.eq_or_lt with h | h
  · subst y
    simp [unique hx a b]
  have d := decreasing hx h a b
  have up : u ≤ 1 := by
    rw [← Real.exp_log a.1, a.2, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) a.1.le
  have l := Real.log_le_sub_one_of_pos (div_pos b.1 a.1)
  rw [Real.log_div b.1.ne' a.1.ne', a.2, b.2, le_sub_iff_add_le,
      le_div_iff₀ a.1] at l
  have t : y*v - x*u ≤ y - x := by
    nlinarith only [mul_le_mul_of_nonneg_left d.le hx,
      mul_le_mul_of_nonneg_left (d.le.trans up) (sub_nonneg.mpr hxy)]
  rw [abs_of_pos (sub_pos.mpr d)]
  nlinarith only [l, mul_le_mul_of_nonneg_right t a.1.le,
    mul_le_mul_of_nonneg_left up (sub_nonneg.mpr hxy)]

/-- Use a constant extension to negative loads only to give the energy
an ordinary two-sided derivative at the lower endpoint. -/
def rate (q : ℝ) :=
  Classical.choose (exists_unique (le_max_right q 0)).exists

theorem at_load (q : ℝ) : Site (max q 0) (rate q) :=
  Classical.choose_spec (exists_unique (le_max_right q 0)).exists

theorem continuous_rate : Continuous rate := by
  suffices LipschitzWith 1 rate from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro q r
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  apply le_trans _ (abs_max_sub_max_le_abs q r 0)
  rcases le_total (max q 0) (max r 0) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact stability (le_max_right _ _) h (at_load q) (at_load r)
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm (rate q)]
    exact stability (le_max_right _ _) h (at_load r) (at_load q)

def energy (q : ℝ) := ∫ t in (0:ℝ)..q, rate t

/-- Non-vacuity of the counterexample for every positive window. -/
theorem realization (hH : 0 < H) :
    PacketResponse.Calibration energy rate H ∧ Law rate H ∧
    ¬ PacketResponse.Pairwise energy H := by
  have c : PacketResponse.Calibration energy rate H := by
    refine ⟨hH, fun q _ => (at_load q).1, ?_⟩
    intro q _
    exact intervalIntegral.integral_hasDerivAt_right (continuous_rate.intervalIntegrable _ _)
      continuous_rate.aestronglyMeasurable.stronglyMeasurableAtFilter continuous_rate.continuousAt
  have s : Law rate H := by
    intro q hq
    simpa only [max_eq_left hq.1] using (at_load q).2
  exact ⟨c, s, not_pairwise c s⟩

/-- Parametrize the physical branch by t = -u ≥ 0, so q = t exp(t). -/
theorem parametric_rate {t : ℝ} (ht : 0 ≤ t) :
    rate (t * Real.exp t) = Real.exp (-t) := by
  have hp := Real.exp_pos t
  have hq := mul_nonneg ht hp.le
  apply unique hq (by simpa only [max_eq_left hq] using at_load (t * Real.exp t))
  refine ⟨Real.exp_pos _, ?_⟩
  rw [Real.log_exp, Real.exp_neg, neg_mul, mul_inv_cancel_right₀ hp.ne']

/-- The measured work integrated along the equilibrium branch. -/
theorem parametric_energy {t : ℝ} (ht : 0 ≤ t) :
    energy (t * Real.exp t) = t + t^2/2 := by
  let G (s : ℝ) := energy (s * Real.exp s) - (s + s^2/2)
  have g0 : G 0 = 0 := by simp [G, energy]
  have dz (s : ℝ) (hs : 0 ≤ s) : HasDerivAt G 0 s := by
    have d := hasDerivAt_id' s
    have h : HasDerivAt energy (rate (s * Real.exp s)) (s * Real.exp s) :=
      intervalIntegral.integral_hasDerivAt_right (continuous_rate.intervalIntegrable _ _)
        continuous_rate.aestronglyMeasurable.stronglyMeasurableAtFilter continuous_rate.continuousAt
    have g := (h.comp s (d.fun_mul d.exp)).fun_sub (d.fun_add ((d.fun_pow 2).div_const 2))
    unfold G
    simp only [Function.comp_def, parametric_rate hs, Real.exp_neg] at g
    convert g using 1
    norm_num
    have hp := Real.exp_pos s
    field_simp
    ring
  apply sub_eq_zero.mp
  change G t = 0
  rcases ht.eq_or_lt with he | hp
  · rw [← he, g0]
  obtain ⟨_,_,eq⟩ := exists_hasDerivAt_eq_slope G (fun _ => 0) hp
    (fun s hs => (dz s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => dz s hs.1.le)
  simpa [g0] using (div_eq_iff (sub_ne_zero.mpr hp.ne')).mp eq.symm

/-- The integral is precisely the total energy of Section 16.10.2,
including the direct term q in addition to the minimized interaction. -/
theorem stationary_energy {q : ℝ} (hq : 0 ≤ q) :
    energy q = q * rate q + (q * rate q)^2 / 2 := by
  have a : Site q (rate q) := by simpa only [max_eq_left hq] using at_load q
  have e : Real.exp (q * rate q) = (rate q)⁻¹ := by
    rw [show q * rate q = -Real.log (rate q) by rw [a.2]; ring,
        Real.exp_neg, Real.exp_log a.1]
  have w := parametric_energy (mul_nonneg hq a.1.le)
  rwa [e, mul_inv_cancel_right₀ a.1.ne'] at w

theorem stationary_value {q : ℝ} (hq : 0 ≤ q) :
    let u := Real.log (rate q)
    u + q * Real.exp u = 0 ∧
    energy q = q + (u^2/2 + q * (Real.exp u - 1)) := by
  intro u
  have a : Site q (rate q) := by simpa only [max_eq_left hq] using at_load q
  unfold u
  rw [stationary_energy hq, Real.exp_log a.1, a.2]
  constructor <;> ring

end ExponentialSite
