import ExchangeRate
import TidalBlocks
import ClockInvariant

/- Comparison of the emitter exponents. No theorem about the existence of
a vacuum or fluid development is imported or used. -/
noncomputable section
namespace Joint
open Pulse TidalBlocks Filter Topology Real

def echo (k : ℝ) : ℝ := 4/(2-k)
def pressureIndex (w : ℝ) : ℝ := (1-w)/(1+w)

theorem echo_iff {k w : ℝ} (hw : 0 < w) (hk : k < 2) :
    echo k = exponent w ↔ k = pressureIndex w := by
  have hp : 0 < 2-k := by linarith
  unfold echo exponent pressureIndex
  rw [div_eq_div_iff hp.ne' (by positivity), eq_div_iff (by positivity)]
  constructor <;> intro H <;> linarith

theorem contact_index {w x N : ℝ} (hw : 0 < w) (hx : 1 < x)
    (work : (1+w)*log N = -w*log x) :
    1+2*log N/log x = pressureIndex w := by
  have ht := log_pos hx
  unfold pressureIndex
  field_simp
  linarith

theorem same_number {w x N k : ℝ} (hw : 0 < w) (hx : 1 < x)
    (work : (1+w)*log N = -w*log x) (hk : k < 2) :
    echo k = exponent w ↔ k = 1+2*log N/log x := by
  rw [echo_iff hw hk,contact_index hw hx work]

theorem index_range {w : ℝ} (hw : 0 < w) :
    exponent w < 4 ∧ (2 < exponent w ↔ w < 1) := by
  unfold exponent
  rw [div_lt_iff₀ (by positivity),lt_div_iff₀ (by positivity)]
  constructor
  · linarith
  · constructor <;> intro h <;> linarith

theorem factor {m : Data} {x w d : ℝ} (h : Fluid m x (w*x))
    (shape : residual m = d*x^2) :
    K m = (5/3+2*w+3*w^2+8*d)*x^2 := by
  rw [TidalBlocks.decomposition h, shape]
  ring

/-- Constancy of the dimensionless residual suffices. Its value need
not equal 2/3. K can have either sign, but must be nonzero at the reference. -/
theorem signal {m n : Data} {a b w d : ℝ}
    (h : Fluid m a (w*a)) (h' : Fluid n b (w*b))
    (s : residual m = d*a^2) (s' : residual n = d*b^2)
    (hn : K m ≠ 0) : |K n|/|K m| = (b/a)^2 := by
  rw [← abs_div, factor h s, factor h' s']
  rw [factor h s] at hn
  have hc := left_ne_zero_of_mul hn
  rw [mul_div_mul_left _ _ hc, ← div_pow, abs_of_nonneg (sq_nonneg _)]

theorem distinct {m n : Data} {x w : ℝ} (hx : 0 < x)
    (h : Fluid m x (w*x)) (v : Fluid n 0 0) :
    0 < J m ∧ J n = 0 := by
  rw [ricci h, ricci v]
  exact ⟨by positivity,by norm_num⟩

/-- Simultaneous test of the clock scaling and curvature ratio.
The residual at the comparison event and the duration drift are distinct. -/
theorem joint_iff {ι : Type*} {f : Filter ι} {R : ι → Row} {w x : ℝ} {m : Data}
    (hw : 0 < w) (h : ∀ᶠ i in f, (R i).Calibrated w)
    (hd : Tendsto (fun i => (R i).D) f atTop)
    (fluid : Fluid m x (w*x)) (hx : 0 < x) :
    (Tendsto (fun i => (R i).L / (R i).D) f (𝓝 (exponent w)) ∧
      K m / J m = ClockInvariant.predicted (exponent w)) ↔
    (Tendsto (fun i => log (R i).B / (R i).D) f (𝓝 0) ∧ residual m = 2*x^2/3) := by
  rw [Pulse.criterion hw h hd]
  have e : ClockInvariant.predicted (exponent w) = (7+2*w+3*w^2)/(1+3*w^2) := by
    change ClockInvariant.predicted (PowerClock.index w) = _
    rw [ClockInvariant.from_exponent hw]
    ring
  rw [e,pressure_criterion fluid hx (show w*x = w*x from rfl)]

theorem radiation :
    exponent (1/3) = 8/3 ∧ echo (1/2) = 8/3 ∧
    pressureIndex (1/3) = 1/2 ∧ ClockInvariant.predicted (8/3) = 6 := by
  norm_num [exponent,echo,pressureIndex,ClockInvariant.predicted]

#print axioms echo_iff
#print axioms contact_index
#print axioms same_number
#print axioms index_range
#print axioms factor
#print axioms signal
#print axioms distinct
#print axioms joint_iff
#print axioms radiation
end Joint
