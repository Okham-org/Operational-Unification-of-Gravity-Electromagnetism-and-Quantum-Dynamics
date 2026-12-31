import ClockReadout
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Derivatives of the original unpulsed contrast. U = 2 |F|² - 1 uses p=1,
without a quadrature measurement. The slope sign requires independent
information. The local lapse hypotheses are stated on a neighborhood.
-/

noncomputable section
namespace Unmarked
open ClockReadout Filter
open scoped Topology

def U (a ω T : ℝ) (φ N : ℝ → ℝ) := response a ω T φ N 1
def firstRate (ω T : ℝ) (N V : ℝ → ℝ) (x : ℝ) :=
  -Real.sin (angle ω T N x) * rate ω T N V x
def secondRate (ω T : ℝ) (N V W : ℝ → ℝ) (x : ℝ) :=
  -(Real.cos (angle ω T N x) * rate ω T N V x) * rate ω T N V x +
    -Real.sin (angle ω T N x) * rate ω T N W x

variable (a ω T : ℝ) (φ N V W : ℝ → ℝ)

theorem measured (x : ℝ) : U a ω T φ N x = Real.cos (angle ω T N x) :=
  unmarked a ω (φ x) (delay T N x)

theorem first_at {x : ℝ} (d : HasDerivAt N (V x) x) :
    HasDerivAt (U a ω T φ N) (firstRate ω T N V x) x := by
  rw [funext (measured a ω T φ N)]
  exact ((((d.div_const (N 0)).sub_const 1).const_mul T).const_mul ω).cos

theorem first (hn : N 0 ≠ 0) (d : HasDerivAt N (V 0) 0) :
    HasDerivAt (U a ω T φ N) 0 0 := by
  simpa only [firstRate,zero_angle ω T N hn,Real.sin_zero,neg_zero,zero_mul]
    using first_at a ω T φ N V d

theorem second_at {x : ℝ} (d : ∀ᶠ y in 𝓝 x, HasDerivAt N (V y) y)
    (e : HasDerivAt V (W x) x) :
    HasDerivAt (deriv (U a ω T φ N)) (secondRate ω T N V W x) x := by
  have eq : deriv (U a ω T φ N) =ᶠ[𝓝 x] firstRate ω T N V :=
    d.mono fun _ dy => (first_at a ω T φ N V dy).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ eq
  have h : HasDerivAt (angle ω T N) (rate ω T N V x) x :=
    (((d.self_of_nhds.div_const (N 0)).sub_const 1).const_mul T).const_mul ω
  have k : HasDerivAt (rate ω T N V) (rate ω T N W x) x :=
    ((e.div_const (N 0)).const_mul T).const_mul ω
  exact h.sin.neg.fun_mul k

theorem second (hn : N 0 ≠ 0) (d : ∀ᶠ x in 𝓝 0, HasDerivAt N (V x) x)
    {b : ℝ} (e : HasDerivAt V b 0) :
    HasDerivAt (deriv (U a ω T φ N)) (-(ω*T)^2 * (V 0/N 0)^2) 0 := by
  have h := second_at a ω T φ N V (fun _ => b) d e
  simp only [secondRate,zero_angle ω T N hn,Real.sin_zero,Real.cos_zero,rate] at h
  convert h using 1
  ring

theorem third (hn : N 0 ≠ 0) (d : ∀ᶠ x in 𝓝 0, HasDerivAt N (V x) x)
    (e : ∀ᶠ x in 𝓝 0, HasDerivAt V (W x) x)
    (f : DifferentiableAt ℝ W 0) :
    HasDerivAt (deriv (deriv (U a ω T φ N)))
      (-3*(ω*T)^2 * (V 0/N 0) * (W 0/N 0)) 0 := by
  have eq : deriv (deriv (U a ω T φ N)) =ᶠ[𝓝 0] secondRate ω T N V W := by
    filter_upwards [eventually_eventually_nhds.mpr d,e] with x dx ex
    exact (second_at a ω T φ N V W dx ex).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ eq
  have h : HasDerivAt (angle ω T N) (rate ω T N V 0) 0 :=
    (((d.self_of_nhds.div_const (N 0)).sub_const 1).const_mul T).const_mul ω
  have k : HasDerivAt (rate ω T N V) (rate ω T N W 0) 0 :=
    ((e.self_of_nhds.div_const (N 0)).const_mul T).const_mul ω
  have l : HasDerivAt (rate ω T N W) (ω*(T*(deriv W 0/N 0))) 0 :=
    ((f.hasDerivAt.div_const (N 0)).const_mul T).const_mul ω
  have H := ((h.cos.fun_mul k).neg.fun_mul k).fun_add (h.sin.neg.fun_mul l)
  simp only [zero_angle ω T N hn,Real.sin_zero,Real.cos_zero,rate,Pi.neg_apply] at H
  convert H using 1
  · rfl
  · ring

def D2 (u : ℝ → ℝ) := deriv (deriv u) 0
def D3 (u : ℝ → ℝ) := deriv (deriv (deriv u)) 0

/-- A nonzero frequency and duration determine the absolute slope. -/
theorem magnitude (hn : N 0 ≠ 0) (hw : ω*T ≠ 0)
    (d : ∀ᶠ x in 𝓝 0, HasDerivAt N (V x) x)
    {b : ℝ} (e : HasDerivAt V b 0) :
    Real.sqrt (-D2 (U a ω T φ N)/(ω*T)^2) = |V 0/N 0| := by
  rw [D2,(second a ω T φ N V hn d e).deriv,neg_mul,neg_neg,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hw),Real.sqrt_sq_eq_abs]

/-- With signed slope A supplied, the second normalized derivative is
A U''' / (3 U''). The source itself need not carry a phase mark. -/
theorem recover (hn : N 0 ≠ 0) (hw : ω*T ≠ 0) (ha : V 0/N 0 ≠ 0)
    (d : ∀ᶠ x in 𝓝 0, HasDerivAt N (V x) x)
    (e : ∀ᶠ x in 𝓝 0, HasDerivAt V (W x) x)
    (f : DifferentiableAt ℝ W 0) :
    D2 (U a ω T φ N) ≠ 0 ∧
    (V 0/N 0) * D3 (U a ω T φ N) / (3 * D2 (U a ω T φ N)) = W 0/N 0 := by
  rw [D2,D3,(second a ω T φ N V hn d e.self_of_nhds).deriv,
    (third a ω T φ N V W hn d e f).deriv]
  have nz := mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hw)) (pow_ne_zero 2 ha)
  refine ⟨nz,(div_eq_iff (mul_ne_zero (by norm_num) nz)).mpr ?_⟩
  ring

/-- An increasing lapse branch uses the measured magnitude as signed slope. -/
theorem increasing (hn : N 0 ≠ 0) (hw : ω*T ≠ 0) (ha : 0 < V 0/N 0)
    (d : ∀ᶠ x in 𝓝 0, HasDerivAt N (V x) x)
    (e : ∀ᶠ x in 𝓝 0, HasDerivAt V (W x) x)
    (f : DifferentiableAt ℝ W 0) :
    Real.sqrt (-D2 (U a ω T φ N)/(ω*T)^2) * D3 (U a ω T φ N) /
      (3 * D2 (U a ω T φ N)) = W 0/N 0 := by
  rw [magnitude a ω T φ N V hn hw d e.self_of_nhds,abs_of_pos ha]
  exact (recover a ω T φ N V W hn hw ha.ne' d e f).2

theorem degenerate (hn : N 0 ≠ 0) (ha : V 0 = 0)
    (d : ∀ᶠ x in 𝓝 0, HasDerivAt N (V x) x)
    (e : ∀ᶠ x in 𝓝 0, HasDerivAt V (W x) x)
    (f : DifferentiableAt ℝ W 0) :
    D2 (U a ω T φ N) = 0 ∧ D3 (U a ω T φ N) = 0 := by
  rw [D2,D3,(second a ω T φ N V hn d e.self_of_nhds).deriv,
    (third a ω T φ N V W hn d e f).deriv]
  simp [ha]

def reflected (x : ℝ) := 2*N 0 - N x

/-- Reflection reverses both signed derivatives while preserving the
entire response, not merely its first three derivatives. -/
theorem ambiguity (hn : N 0 ≠ 0)
    (d : ∀ᶠ x in 𝓝 0, HasDerivAt N (V x) x)
    {b : ℝ} (e : HasDerivAt V b 0) :
    U a ω T φ (reflected N) = U a ω T φ N ∧
    deriv (reflected N) 0 / reflected N 0 = -(V 0/N 0) ∧
    D2 (reflected N) / reflected N 0 = -(b/N 0) := by
  have base : reflected N 0 = N 0 := by unfold reflected; ring
  have eq : deriv (reflected N) =ᶠ[𝓝 0] fun x => -V x :=
    d.mono fun _ dx => (dx.const_sub (2*N 0)).deriv
  refine ⟨?_,?_,?_⟩
  · funext x
    have h : angle ω T (reflected N) x = -angle ω T N x := by
      unfold angle delay
      rw [base,reflected]
      field_simp
      ring
    rw [measured,measured,h,Real.cos_neg]
  · rw [base,eq.self_of_nhds,neg_div]
  · rw [D2,eq.deriv_eq,base]
    have ne : HasDerivAt (fun x => -V x) (-b) 0 := e.neg
    rw [ne.deriv,neg_div]

/-- Local positivity of the lapse does not remove this ambiguity. -/
theorem reflected_positive (hn : 0 < N 0) (h : ContinuousAt N 0) :
    ∀ᶠ x in 𝓝 0, 0 < reflected N x := by
  have pos : 0 < reflected N 0 := by unfold reflected; linarith
  have c : ContinuousAt (reflected N) 0 :=
    (continuousAt_const (y := 2*N 0)).sub h
  exact c.eventually (lt_mem_nhds pos)

end Unmarked
