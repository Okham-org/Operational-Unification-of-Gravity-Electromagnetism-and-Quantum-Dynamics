import Relational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.LinearCombination

/-!
The two-level interferometer of section 17.5, with the selective pulse
of section 17.6. A second ensemble allows a common-phase independent
readout of the signed delay near zero. No equation for the metric is used.
-/
noncomputable section
namespace ClockReadout
open Complex Filter
open scoped Topology

def phase (x : ℝ) := Complex.exp ((x : ℂ)*I)
def signal (a ω φ t : ℝ) (p : ℂ) := phase (φ - a*t) * (1+p*phase (-ω*t))/2

theorem manuscript (E t q Φ ħ ω : ℝ) (hn : ħ ≠ 0) :
    (Relational.phase (Relational.arm E t q Φ) ħ +
      Relational.phase (Relational.arm (E+ħ*ω) t q Φ) ħ)/2 =
    signal (E/ħ) ω (q*Φ/ħ) t 1 := by
  rw [Relational.two_levels _ _ _ _ _ _ hn]
  unfold signal phase Relational.phase
  rw [← Complex.exp_add,show q*Φ/ħ-E/ħ*t = -E*t/ħ+q*Φ/ħ by ring]
  simp only [ofReal_add,add_mul,mul_comm I,one_mul,mul_div_assoc]

theorem unit (x : ℝ) : normSq (phase x) = 1 := by
  rw [← Complex.sq_norm]
  simp [phase]

theorem contrast (a ω φ t : ℝ) (p : ℂ) (hp : normSq p = 1) :
    2*normSq (signal a ω φ t p)-1 = (p*phase (-ω*t)).re := by
  have h : normSq (p*phase (-ω*t)) = 1 := by rw [map_mul,hp,unit,mul_one]
  rw [signal,Complex.normSq_div,map_mul,unit,Complex.normSq_add]
  rw [h]
  norm_num [Complex.normSq_apply]
  ring

def read (a ω φ t : ℝ) (p : ℂ) := 2*normSq (signal a ω φ t p)-1

theorem unmarked (a ω φ t : ℝ) : read a ω φ t 1 = Real.cos (ω*t) := by
  rw [read,contrast _ _ _ _ _ (by simp),one_mul]
  rw [phase, Complex.exp_mul_I]
  simp [neg_mul]
  rw [← ofReal_mul,← ofReal_cos,← ofReal_sin]
  simp only [ofReal_re,ofReal_im,add_zero]

theorem quadrature (a ω φ t : ℝ) : read a ω φ t I = Real.sin (ω*t) := by
  rw [read,contrast _ _ _ _ _ (by simp)]
  rw [phase, Complex.exp_mul_I]
  simp [neg_mul]
  rw [← ofReal_mul,← ofReal_cos,← ofReal_sin]
  simp only [ofReal_re,ofReal_im,neg_zero,add_zero]

theorem recover (a ω φ t : ℝ) (hw : ω ≠ 0)
    (lo : -(Real.pi/2) ≤ ω*t) (hi : ω*t ≤ Real.pi/2) :
    Real.arcsin (read a ω φ t I) / ω = t := by
  rw [quadrature,Real.arcsin_sin lo hi,mul_div_cancel_left₀ _ hw]

/-- Difference of proper times for equal stationary dwells, with T the
    base proper duration. Any positive rescaling of the lapse cancels. -/
def delay (T : ℝ) (N : ℝ → ℝ) (x : ℝ) := T * (N x/N 0 - 1)

theorem independent (T : ℝ) (N : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    delay T (fun x => c*N x) = delay T N := by
  funext x
  simp only [delay,mul_div_mul_left _ _ hc.ne']

/-- The common phase may depend arbitrarily on the site. -/
def response (a ω T : ℝ) (φ N : ℝ → ℝ) (p : ℂ) (x : ℝ) :=
  read a ω (φ x) (delay T N x) p

def angle (ω T : ℝ) (N : ℝ → ℝ) (x : ℝ) := ω*delay T N x
def rate (ω T : ℝ) (N V : ℝ → ℝ) (x : ℝ) := ω*(T*(V x/N 0))
def speed (ω T : ℝ) (N V : ℝ → ℝ) (x : ℝ) :=
  Real.cos (angle ω T N x) * rate ω T N V x

variable (a ω T : ℝ) (φ N V : ℝ → ℝ)
theorem derivative {x : ℝ} (d : HasDerivAt N (V x) x) :
    HasDerivAt (response a ω T φ N I) (speed ω T N V x) x := by
  have e : response a ω T φ N I = fun t => Real.sin (angle ω T N t) :=
    funext fun _ => quadrature _ _ _ _
  rw [e]
  exact ((((d.div_const (N 0)).sub_const 1).const_mul T).const_mul ω).sin

theorem zero_angle (hn : N 0 ≠ 0) : angle ω T N 0 = 0 := by
  simp [angle,delay,div_self hn]

theorem slope (hn : N 0 ≠ 0) (d : HasDerivAt N (V 0) 0) :
    HasDerivAt (response a ω T φ N I) (ω*T*(V 0/N 0)) 0 := by
  simpa only [speed,zero_angle ω T N hn,Real.cos_zero,one_mul,rate,mul_assoc]
    using derivative a ω T φ N V d

/-- At the reference, the sine response has no spurious squared-gradient
    contribution. No slow-clock or weak-field expansion enters. -/
theorem second (hn : N 0 ≠ 0) (d : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt N (V x) x)
    {b : ℝ} (e : HasDerivAt V b 0) :
    HasDerivAt (deriv (response a ω T φ N I)) (ω*T*(b/N 0)) 0 := by
  have eq : deriv (response a ω T φ N I) =ᶠ[𝓝 (0 : ℝ)] speed ω T N V :=
    d.mono fun _ dx => (derivative a ω T φ N V dx).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ eq
  have angle' : HasDerivAt (angle ω T N) (rate ω T N V 0) 0 :=
    (((d.self_of_nhds.div_const (N 0)).sub_const 1).const_mul T).const_mul ω
  have rate' : HasDerivAt (rate ω T N V) (ω*(T*(b/N 0))) 0 :=
    (e.div_const (N 0)).const_mul T |>.const_mul ω
  unfold speed
  simpa only [zero_angle ω T N hn, Real.sin_zero, Real.cos_zero, neg_zero,zero_mul,
    zero_add,one_mul,mul_assoc] using angle'.cos.fun_mul rate'

end ClockReadout
