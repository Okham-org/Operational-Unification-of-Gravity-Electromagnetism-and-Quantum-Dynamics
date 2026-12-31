import AxiomWeights
import OpticalResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/- All data here are hypotheses or reported central values. This file checks
the consequences of explicit comparison protocols, not device physics. -/
noncomputable section
namespace WeightTest
open AxiomWeights RelationalOptics

/-- An equal step on the chosen coordinate eliminates the unknown slope. -/
theorem equal_steps {U : ℝ → ℝ → ℝ} (h : Protocol U) (x q : ℝ) :
    U q (U q x) = 2 * U q x - x := by
  rw [calibrated h, calibrated h]
  ring

/-- With no step rule a smooth continuation through the same endpoints can
hit any specified third reading, even at equally spaced arguments. -/
theorem free_third (a b c : ℝ) :
    ∃ m n : ℝ, (∀ t : ℝ, t = 1 → a + m*t + n*t^2 = b) ∧ a + m*2 + n*2^2 = c := by
  refine ⟨(4*b - 3*a - c)/2, (c - 2*b + a)/2, ?_, ?_⟩
  · rintro t rfl; ring
  · ring

theorem nominal_table :
    2*(19:ℝ)-15 = 23 ∧ 2*(27:ℝ)-23 = 31 ∧ 2*(125:ℝ)/10 - 105/10 = 145/10 ∧
    173/10 + 33 + (23:ℝ) - (105/10 + 23 + 15) = 124/5 := by norm_num

/-- Differences between two preparations. Each node may change arbitrarily.
A cycle change lower-bounds the largest edge contribution in dB. -/
theorem edge_bound {x y z a b c M : ℝ}
    (hx : |x - (a-b)| ≤ M) (hy : |y - (b-c)| ≤ M) (hz : |z - (c-a)| ≤ M) :
    |x+y+z| ≤ 3*M := by
  rw [abs_le] at *
  constructor <;> linarith

theorem sharp (x y z : ℝ) :
    ∃ a b c : ℝ, x - (a-b) = (x+y+z)/3 ∧ y - (b-c) = (x+y+z)/3 ∧
      z - (c-a) = (x+y+z)/3 := by
  refine ⟨0, (x+y+z)/3-x, 2*(x+y+z)/3-x-y, ?_⟩
  constructor
  · ring
  · constructor <;> ring

/-- Also robust under a prescribed illustrative perturbation at six endpoints. -/
theorem robust_minimum {x y z h M : ℝ}
    (hx : |x-68/10| ≤ 2*h) (hy : |y-10| ≤ 2*h) (hz : |z-8| ≤ 2*h)
    (bound : |x+y+z| ≤ 3*M) : 124/15 - 2*h ≤ M := by
  rw [abs_le] at *
  linarith

/-- Cold floor removed. The log odds of the normalized through response
are the log detuning coordinate. A multiplicative detuning step gives
an additive log-odds step with unit coefficient. -/
theorem normalized {e z : ℝ} (he : e < 1) (hz : 0 < z) :
    (pass e z - e)/(1-e) = share (Real.log z) := by
  rw [share, Real.exp_log hz, pass]
  have h := sub_pos.mpr he
  field_simp
  ring

theorem physical_step {e z t : ℝ} (he : e < 1) (hz : 0 < z) (ht : 0 < t) :
    (pass e (z*t) - e)/(1-e) = share (drift 1 (Real.log t) (Real.log z)) := by
  rw [normalized he (mul_pos hz ht), Real.log_mul hz.ne' ht.ne', drift, mul_one]

/-- Independently of assuming linear heating, a bound on normalized
detuning growth bounds the measured ratio relative to a cold arm. -/
theorem strict_cap {e u v k : ℝ} (he : 0 < e) (hf : e < 1)
    (hu : 0 < u) (hv : u < v) (hk : 1 < k) (hm : v ≤ k*u) :
    gain e v - 1 < k*(gain e u - 1) := by
  have hp := sub_pos.mpr hf
  have hv0 := hu.trans hv
  have hk0 : 0 < k := by linarith
  have more := mul_lt_mul_of_pos_left (show 1+u < 1+v by linarith) hv0
  have less := mul_le_mul_of_nonneg_right hm (show 0 ≤ 1+v by positivity)
  have w := mul_lt_mul_of_pos_left (more.trans_le less) hp
  unfold gain
  field_simp
  linarith

theorem no_exact_step {e u v k : ℝ} (he : 0 < e) (hf : e < 1)
    (hu : 0 < u) (hv : u < v) (hk : 1 < k) (hm : v ≤ k*u) :
    gain e v < k*gain e u := by
  linarith [strict_cap he hf hu hv hk hm]

def invLine (u R : ℝ) : ℝ := u/(R-1)

theorem thermal_line {e b u : ℝ} (he : 0 < e) (hf : e < 1)
    (hb : 0 < b) (hu : 0 < u) :
    invLine u (gain e (b*u)) = e/(b*(1-e)) + e/(1-e)*u := by
  have hl := sub_pos.mpr hf
  have ht := sub_pos.mpr (gainBounds he hf (mul_pos hb hu)).1
  unfold invLine
  apply (div_eq_iff ht.ne').mpr
  unfold gain
  field_simp
  ring

/-- Three normalized squared powers 1,k,k² give an affine
extrapolation of the inverse. The measured third value is absent. -/
theorem thermal_reserve {e b k : ℝ} (he : 0 < e) (hf : e < 1)
    (hb : 0 < b) (hk : 1 < k) :
    invLine (k^2) (gain e (b*k^2)) =
    (1+k)*invLine k (gain e (b*k)) - k*invLine 1 (gain e (b*1)) ∧
    invLine 1 (gain e (b*1)) < invLine k (gain e (b*k)) := by
  have hk0 : 0 < k := by linarith
  rw [thermal_line he hf hb (pow_pos hk0 2), thermal_line he hf hb hk0,
    thermal_line he hf hb one_pos]
  constructor
  · ring
  · exact add_lt_add_right (mul_lt_mul_of_pos_left hk (div_pos he (sub_pos.mpr hf))) _

theorem inverse_bounds {a b k l h : ℝ} (hk : 1 < k)
    (hl : l ≤ a) (hm : a < b) (hh : b ≤ h) :
    l < (1+k)*b-k*a ∧ (1+k)*b-k*a ≤ (1+k)*h-k*l := by
  have hk0 : 0 < k := by linarith
  constructor
  · nlinarith
  · exact sub_le_sub (mul_le_mul_of_nonneg_left hh (by linarith))
      (mul_le_mul_of_nonneg_left hl hk0.le)


/-- The saturating pump cannot magnify a multiplicative drive step. -/
theorem loading_cap {α x y h : ℝ} (ha : 0 ≤ α) (hx : 0 ≤ x)
    (hh : 1 ≤ h) (hd : drive α y = h * drive α x) : y ≤ h*x := by
  have hp : 0 ≤ h := by linarith
  have hxx : x ≤ h*x := by nlinarith
  have hd' : drive α y ≤ drive α (h*x) := by
    rw [hd,drive,drive,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxx 2) ha) _) (by positivity)
  exact le_of_not_gt (fun hlt => hd'.not_gt (driveOrder ha (by positivity) hlt))

/-- If the weak pump increases as well, it cannot restore a quadratic
increment in the full hot-to-weak ratio. The weak arm may be cold. -/
theorem heated_cap {e u v w y k : ℝ} (he : 0 < e) (hf : e < 1)
    (hu : 0 < u) (hv : u < v) (hw : 0 ≤ w) (hy : w ≤ y)
    (hk : 1 < k) (hm : v ≤ k*u) :
    pass e v / pass e y < k*(pass e u / pass e w) := by
  have hw' : 0 < pass e w := by unfold pass; positivity
  have hv' : 0 < v := hu.trans hv
  have hy' : pass e w ≤ pass e y := by
    rcases hy.eq_or_lt with h|h
    · rw [h]
    · exact (oppositeResponses hf hw h).1.le
  have hgv (x : ℝ) : gain e x * e = pass e x := by
    unfold pass gain
    rw [mul_comm e (1+x), ← div_div, div_mul_cancel₀ _ he.ne']
  have h := mul_lt_mul_of_pos_right (no_exact_step he hf hu hv hk hm) he
  rw [hgv, mul_assoc, hgv] at h
  calc
    _ ≤ pass e v / pass e w := div_le_div_of_nonneg_left (by unfold pass; positivity) hw' hy'
    _ < _ := by rw [← mul_div_assoc]; exact div_lt_div_of_pos_right h hw'

/-- With drive ratio m (weaker/stronger) the load ratio is at least m.
Consequently the weaker detuning is at least m² times the stronger one. -/
theorem split_floor {α x y β m : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (hm : 0 < m)
    (hm' : m < 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : drive α y = m*drive α x) :
    m^2 * (β*x^2) ≤ β*y^2 := by
  have rel : drive α x = m⁻¹ * drive α y := by rw [hd,inv_mul_cancel_left₀ hm.ne']
  have step := loading_cap ha hy (one_le_inv₀ hm |>.mpr hm'.le) rel
  rw [inv_mul_eq_div, le_div_iff₀ hm] at step
  rw [mul_left_comm,← mul_pow,mul_comm m]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) step 2) hb

/-- Eliminate the unknown hot detuning. The bound is attained in the
algebraic family at m*z=s with weak detuning m²*z. -/
theorem envelope {m s z w : ℝ} (hm : 0 < m) (hm' : m < 1)
    (hs : 0 < s) (hs' : s < 1) (hz : 0 ≤ z) (hw : m^2*z ≤ w) :
    pass (s^2) z / pass (s^2) w ≤ ((1+m*s)/(m+s))^2 := by
  have hs2 : s^2 < 1 := by nlinarith
  have hm2 : m^2 < 1 := by nlinarith
  have hl : pass (s^2) (m^2*z) ≤ pass (s^2) w := by
    rcases hw.eq_or_lt with h|h
    · rw [h]
    · exact (oppositeResponses hs2 (by positivity) h).1.le
  have bound : 0 ≤ (1-m^2)*(1-s^2)*(s-m*z)^2 :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hm2.le) (sub_nonneg.mpr hs2.le)) (sq_nonneg _)
  apply le_trans (div_le_div_of_nonneg_left (show 0 ≤ pass (s^2) z by unfold pass; positivity)
    (by unfold pass; positivity) hl)
  unfold pass
  rw [div_pow]
  field_simp
  linarith only [bound]

/-- For an observed intensity ratio H², constrain both the effective
splitter feed m and the square root s of the cold minimum. -/
theorem inverse_envelope {m s z w H : ℝ} (hm : 0 < m) (hm' : m < 1)
    (hs : 0 < s) (hs' : s < 1) (hz : 0 ≤ z) (hw : m^2*z ≤ w)
    (hH : 1 < H) (hobs : H^2 = pass (s^2) z / pass (s^2) w) :
    s < 1/H ∧ m < 1/H ∧ m ≤ (1-H*s)/(H-s) := by
  have bound := envelope hm hm' hs hs' hz hw
  rw [← hobs] at bound
  have hp : 0 < H := by linarith
  have hpos : 0 < (1+m*s)/(m+s) := by positivity
  have h : H ≤ (1+m*s)/(m+s) := by nlinarith
  rw [le_div_iff₀ (by positivity)] at h
  rw [lt_div_iff₀ hp,lt_div_iff₀ hp,le_div_iff₀ (show 0 < H-s by linarith)]
  refine ⟨?_,?_,?_⟩ <;> nlinarith
end WeightTest
