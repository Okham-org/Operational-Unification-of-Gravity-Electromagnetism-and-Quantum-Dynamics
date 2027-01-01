import Mathlib

/- Readings normalized by fixed reference values. No metric, coordinate
radius, manifold or field equation occurs in this module. -/
noncomputable section
namespace Pulse
open Real Filter Topology

def exponent (w : ℝ) : ℝ := 4*(1+w)/(1+3*w)
def alpha (w : ℝ) : ℝ := w/(1+w)
theorem pos {w : ℝ} (hw : 0 < w) : 0 < exponent w := by unfold exponent; positivity

structure Row where
  density : ℝ
  price : ℝ
  rate : ℝ
  signal : ℝ
  duration : ℝ
  hx : 0 < density
  hp : 0 < price
  hr : 0 < rate
  hs : 0 < signal
  ht : 0 < duration

namespace Row
variable (r : Row) (w : ℝ)
def L := log r.signal
def D := log (1/r.duration)
def B := r.duration * r.rate / r.price
def priceError := log r.price + alpha w * log r.density
def rateError := log r.rate - log r.density / 2
def signalError := log r.signal - 2*log r.density
def defect := r.L/exponent w - r.D

structure Calibrated : Prop where
  work : (1+w)*log r.price = -w*log r.density
  mode : r.rate^2 = r.density
  response : r.signal = r.density^2

theorem decomposition (hw : 0 < w) :
    r.defect w = log r.B + r.priceError w - r.rateError + r.signalError/exponent w := by
  unfold defect priceError rateError signalError L D B
  rw [log_div (mul_pos r.ht r.hr).ne' r.hp.ne', log_mul r.ht.ne' r.hr.ne', one_div, log_inv]
  unfold alpha exponent
  field_simp
  ring

theorem calibrated_defect (hw : 0 < w) (h : r.Calibrated w) :
    r.defect w = log r.B := by
  have a : r.priceError w = 0 := by
    unfold priceError alpha
    field_simp
    linarith [h.work]
  have b : r.rateError = 0 := by
    unfold rateError
    rw [← h.mode, log_pow]
    norm_num
  have c : r.signalError = 0 := by
    unfold signalError
    rw [h.response, log_pow]
    norm_num
  rw [decomposition r w hw, a, b, c]
  ring

theorem finite_error (hw : 0 < w) (h : r.Calibrated w) (hd : r.D ≠ 0) :
    r.L/r.D - exponent w = exponent w * (log r.B / r.D) := by
  have hg := pos hw
  rw [← calibrated_defect r w hw h]
  unfold defect
  field_simp
end Row

variable {ι : Type*} {f : Filter ι} {w : ℝ} {R : ι → Row}

theorem criterion (hw : 0 < w) (h : ∀ᶠ i in f, (R i).Calibrated w)
    (hd : Tendsto (fun i => (R i).D) f atTop) :
    Tendsto (fun i => (R i).L / (R i).D) f (𝓝 (exponent w)) ↔
    Tendsto (fun i => log (R i).B / (R i).D) f (𝓝 0) := by
  have hg := (pos hw).ne'
  constructor
  · intro ht
    have e := (ht.sub (tendsto_const_nhds (x := exponent w))).div_const (exponent w)
    rw [sub_self, zero_div] at e
    apply e.congr'
    filter_upwards [h,hd.eventually_ne_atTop 0] with i hi hn
    rw [Row.finite_error _ _ hw hi hn, mul_div_cancel_left₀ _ hg]
  · intro ht
    have e := (ht.const_mul (exponent w)).add (tendsto_const_nhds (x := exponent w))
    rw [mul_zero,zero_add] at e
    apply e.congr'
    filter_upwards [h,hd.eventually_ne_atTop 0] with i hi hn
    exact (sub_eq_iff_eq_add.mp (Row.finite_error _ _ hw hi hn)).symm

theorem bounded (hw : 0 < w) (h : ∀ᶠ i in f, (R i).Calibrated w)
    (hd : Tendsto (fun i => (R i).D) f atTop) {l u : ℝ} (hl : 0 < l)
    (hb : ∀ᶠ i in f, l ≤ (R i).B ∧ (R i).B ≤ u) :
    Tendsto (fun i => (R i).L / (R i).D) f (𝓝 (exponent w)) := by
  apply (criterion hw h hd).mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_const_nhds (x := log l)).div_atTop hd)
    ((tendsto_const_nhds (x := log u)).div_atTop hd)
  · filter_upwards [hb,hd.eventually (eventually_gt_atTop 0)] with i hi hn
    exact div_le_div_of_nonneg_right (log_le_log hl hi.1) hn.le
  · filter_upwards [hb,hd.eventually (eventually_gt_atTop 0)] with i hi hn
    exact div_le_div_of_nonneg_right (log_le_log (hl.trans_le hi.1) hi.2) hn.le

#print axioms pos
#print axioms Row.decomposition
#print axioms Row.calibrated_defect
#print axioms Row.finite_error
#print axioms criterion
#print axioms bounded
end Pulse
