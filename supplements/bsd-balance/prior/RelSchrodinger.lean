import Localization
import ActionCore
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A real time-dependent action on a complex inner-product space.
Every variation uses an actual derivative of a C¹ curve. All intervals are
tested, which permits localization with elementary quadratic variations. -/
noncomputable section
namespace RelSchrodinger

open Complex
open scoped InnerProductSpace

/-- Kinematics. The velocity is constrained independently of any dynamics. -/
structure Curve (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  pos : ℝ → E
  vel : ℝ → E
  diff : ∀ t, HasDerivAt pos (vel t) t
  reg : Continuous vel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem Curve.cont (x : Curve E) : Continuous x.pos :=
  continuous_iff_continuousAt.mpr fun t => (x.diff t).continuousAt

/-- A real parameter times a complex direction varies both quadratures. -/
def vary (p v : Curve E) (s : ℝ) : Curve E where
  pos t := p.pos t + s • v.pos t
  vel t := p.vel t + s • v.vel t
  diff t := (p.diff t).add ((v.diff t).const_smul s)
  reg := p.reg.add (continuous_const.smul v.reg)

structure Direction (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  a : ℝ
  b : ℝ
  lt : a < b
  v : Curve E
  left : v.pos a = 0
  right : v.pos b = 0

def Hermitian (H : ℝ → E →L[ℂ] E) : Prop :=
  ∀ t x y, ⟪x, H t y⟫_ℂ = ⟪H t x, y⟫_ℂ

variable (h : ℝ) (H : ℝ → E →L[ℂ] E)

/-- On the diagonal this is the symplectic term minus the expected energy.
No equation of motion or squared equation enters the definition. -/
def mixed (p v : Curve E) (t : ℝ) : ℝ :=
  -h * (⟪p.pos t, v.vel t⟫_ℂ).im - (⟪p.pos t, H t (v.pos t)⟫_ℂ).re

def action (p : Curve E) (a b : ℝ) : ℝ :=
  ∫ t in a..b, mixed h H p p t

def trial (p : Curve E) (d : Direction E) (s : ℝ) : ℝ :=
  action h H (vary p d.v s) d.a d.b

theorem mixed_cont (hc : Continuous H) (p v : Curve E) : Continuous (mixed h H p v) :=
  (continuous_const.mul (continuous_im.comp (p.cont.inner (𝕜 := ℂ) v.reg))).sub
    (continuous_re.comp (p.cont.inner (𝕜 := ℂ) (hc.clm_apply v.cont)))

theorem real_left (x y : E) (s : ℝ) : ⟪s • x, y⟫_ℂ = s • ⟪x,y⟫_ℂ := by
  rw [← Complex.coe_smul]
  exact inner_smul_real_left (𝕜 := ℂ) x y s

theorem real_right (x y : E) (s : ℝ) : ⟪x, s • y⟫_ℂ = s • ⟪x,y⟫_ℂ := by
  rw [← Complex.coe_smul]
  exact inner_smul_real_right (𝕜 := ℂ) x y s

theorem quadratic (p v : Curve E) (s t : ℝ) :
    mixed h H (vary p v s) (vary p v s) t =
    mixed h H p p t + s * (mixed h H p v t + mixed h H v p t) +
      (s * s) * mixed h H v v t := by
  simp only [mixed, vary, map_add, ContinuousLinearMap.map_smul_of_tower,
    inner_add_left, inner_add_right, real_left, real_right, Complex.add_im,
    Complex.add_re, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem first_variation (p v : Curve E) (a b : ℝ) (hc : Continuous H) :
    HasDerivAt (fun s => action h H (vary p v s) a b)
      (∫ t in a..b, mixed h H p v t + mixed h H v p t) 0 := by
  let c := ∫ t in a..b, mixed h H p v t + mixed h H v p t
  have eq : (fun s => action h H (vary p v s) a b) =
      fun s => action h H p a b + s * c + (s * s) * action h H v a b := by
    funext s
    have hc₁ : Continuous (fun t => mixed h H p v t + mixed h H v p t) :=
      (mixed_cont h H hc p v).add (mixed_cont h H hc v p)
    have hc₂ : Continuous (fun t => s * (mixed h H p v t + mixed h H v p t)) :=
      continuous_const.mul hc₁
    have hc₃ : Continuous (fun t => (s*s) * mixed h H v v t) :=
      continuous_const.mul (mixed_cont h H hc v v)
    have hc₄ : Continuous (fun t => mixed h H p p t +
        s * (mixed h H p v t + mixed h H v p t)) :=
      (mixed_cont h H hc p p).add hc₂
    unfold action
    simp_rw [quadratic]
    rw [intervalIntegral.integral_add
        (hc₄.intervalIntegrable _ _)
        (hc₃.intervalIntegrable _ _),
      intervalIntegral.integral_add ((mixed_cont h H hc p p).intervalIntegrable _ _)
        (hc₂.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul s, intervalIntegral.integral_const_mul (s * s)]
  rw [eq]
  have hid := hasDerivAt_id' (0 : ℝ)
  simpa only [one_mul, mul_zero, zero_mul, zero_add, add_zero] using!
    (((hasDerivAt_const (0 : ℝ) (action h H p a b)).add (hid.mul_const c)).add
      ((hid.mul hid).mul_const (action h H v a b)))


/-- Product rule for the symplectic boundary pairing. -/
def flux (p v : Curve E) (t : ℝ) : ℝ := (⟪p.pos t, v.pos t⟫_ℂ).im

def fluxRate (p v : Curve E) (t : ℝ) : ℝ :=
  (⟪p.pos t, v.vel t⟫_ℂ + ⟪p.vel t, v.pos t⟫_ℂ).im

theorem flux_integral (p v : Curve E) (a b : ℝ) :
    (∫ t in a..b, fluxRate p v t) = flux p v b - flux p v a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t _
    exact imCLM.hasFDerivAt.comp_hasDerivAt t ((p.diff t).inner ℂ (v.diff t))
  · have hc : Continuous (fluxRate p v) :=
      continuous_im.comp ((p.cont.inner (𝕜 := ℂ) v.reg).add (p.reg.inner (𝕜 := ℂ) v.cont))
    exact hc.intervalIntegrable _ _

theorem exchange (p v : Curve E) (hH : Hermitian H) (t : ℝ) :
    mixed h H p v t + mixed h H v p t =
    2 * mixed h H v p t - h * fluxRate p v t := by
  unfold mixed fluxRate
  rw [hH, ← inner_conj_symm (𝕜 := ℂ) (H t (p.pos t)) (v.pos t)]
  rw [Complex.conj_re, Complex.add_im,
    ← inner_conj_symm (𝕜 := ℂ) (p.vel t) (v.pos t), Complex.conj_im]
  ring

theorem integration_by_parts (p v : Curve E) (a b : ℝ)
    (hc : Continuous H) (hH : Hermitian H) :
    HasDerivAt (fun s => action h H (vary p v s) a b)
      (2 * (∫ t in a..b, mixed h H v p t) - h * (flux p v b - flux p v a)) 0 := by
  have hd := first_variation h H p v a b hc
  have h₁ : Continuous (fun t => 2 * mixed h H v p t) :=
    continuous_const.mul (mixed_cont h H hc v p)
  have h₂ : Continuous (fun t => h * fluxRate p v t) :=
    continuous_const.mul (continuous_im.comp
      ((p.cont.inner (𝕜 := ℂ) v.reg).add (p.reg.inner (𝕜 := ℂ) v.cont)))
  simp_rw [exchange h H p v hH] at hd
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    flux_integral] at hd
  exact hd

def residual (p : Curve E) (t : ℝ) : E :=
  ((h : ℂ) * I) • p.vel t - H t (p.pos t)

theorem pairing (p v : Curve E) (t : ℝ) :
    mixed h H v p t = (⟪v.pos t, residual h H p t⟫_ℂ).re := by
  unfold mixed residual
  rw [inner_sub_right, inner_smul_right, Complex.sub_re, mul_assoc,
    Complex.re_ofReal_mul, Complex.I_mul_re]
  ring

theorem fixed_ends (p : Curve E) (hc : Continuous H) (hH : Hermitian H)
    (d : Direction E) :
    HasDerivAt (trial h H p d)
      (2 * (∫ t in d.a..d.b, mixed h H d.v p t)) 0 := by
  have hd := integration_by_parts h H p d.v d.a d.b hc hH
  simpa only [flux, d.left, d.right, inner_zero_right, sub_self, mul_zero,
    sub_zero] using! hd

/-- The probe is constant in the state space apart from a real polynomial. -/
def probe (x : E) (a b : ℝ) (hab : a < b) : Direction E where
  a := a
  b := b
  lt := hab
  v := {
    pos := fun t => ((t - a) * (b - t)) • x
    vel := fun t => (1 * (b - t) + (t - a) * (-1)) • x
    diff := fun t => (((hasDerivAt_id' t).sub_const a).mul
      ((hasDerivAt_id' t).const_sub b)).smul_const x
    reg := ((continuous_const.mul (continuous_const.sub continuous_id)).add
      ((continuous_id.sub continuous_const).mul continuous_const)).smul continuous_const }
  left := by simp
  right := by simp

theorem separate (p : Curve E) (hc : Continuous H)
    (test : ∀ d : Direction E, 2 * (∫ t in d.a..d.b, mixed h H d.v p t) = 0)
    (t : ℝ) : residual h H p t = 0 := by
  let x := residual h H p t
  let f := fun u => (⟪x, residual h H p u⟫_ℂ).re
  have hr : Continuous (residual h H p) :=
    (continuous_const.smul p.reg).sub (hc.clm_apply p.cont)
  have hf : Continuous f := continuous_re.comp (continuous_const.inner (𝕜 := ℂ) hr)
  have hz : f t = 0 := by
    apply Localization.localize f hf _ t
    intro a b hab
    have hu := (mul_eq_zero.mp (test (probe x a b hab))).resolve_left (by norm_num)
    simp_rw [pairing] at hu
    simpa only [probe, real_left, Complex.smul_re, smul_eq_mul] using! hu
  have hx : ‖x‖ ^ 2 = 0 := (inner_self_eq_norm_sq (𝕜 := ℂ) x).symm.trans hz
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)

/-- Real stationarity on all compact intervals is equivalent to the complex
time-dependent Schrödinger equation for a norm-continuous Hermitian H. -/
theorem stationary_iff_schrodinger (p : Curve E) (hc : Continuous H) (hH : Hermitian H) :
    ActionCore.Stationary (trial h H p) ↔
      ∀ t, ((h : ℂ) * I) • p.vel t = H t (p.pos t) := by
  rw [ActionCore.stationary_iff (fixed_ends h H p hc hH)]
  constructor
  · intro test t
    exact sub_eq_zero.mp (separate h H p hc test t)
  · intro e d
    have hz : ∀ t, residual h H p t = 0 := fun t => sub_eq_zero.mpr (e t)
    simp only [pairing, hz, inner_zero_right, Complex.zero_re, intervalIntegral.integral_zero,
      mul_zero]

/-- Conservation of the squared norm holds for time-dependent Hermitian H.
Only this implication needs the Planck parameter to be nonzero. -/
theorem norm_sq_constant (p : Curve E) (hh : h ≠ 0) (hH : Hermitian H)
    (e : ∀ t, ((h : ℂ) * I) • p.vel t = H t (p.pos t)) (a b : ℝ) :
    ‖p.pos a‖ ^ 2 = ‖p.pos b‖ ^ 2 := by
  let f := fun t => (⟪p.pos t,p.pos t⟫_ℂ).re
  have hd : ∀ t, HasDerivAt f 0 t := by
    intro t
    have hu := congrArg Complex.im (hH t (p.pos t) (p.pos t))
    rw [← inner_conj_symm (𝕜 := ℂ) (H t (p.pos t)) (p.pos t), Complex.conj_im,
      ← e t, inner_smul_right, mul_assoc, Complex.im_ofReal_mul, Complex.I_mul_im] at hu
    have hz : (⟪p.pos t,p.vel t⟫_ℂ).re = 0 :=
      (mul_eq_zero.mp (show h * (⟪p.pos t,p.vel t⟫_ℂ).re = 0 by linarith)).resolve_left hh
    have hd' : HasDerivAt f (⟪p.pos t,p.vel t⟫_ℂ + ⟪p.vel t,p.pos t⟫_ℂ).re t :=
      reCLM.hasFDerivAt.comp_hasDerivAt t ((p.diff t).inner ℂ (p.diff t))
    rw [Complex.add_re, ← inner_conj_symm (𝕜 := ℂ) (p.vel t) (p.pos t),
      Complex.conj_re, hz, add_zero] at hd'
    exact hd'
  have he : f a = f b :=
    is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) a b
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  exact he

theorem stationary_norm (p : Curve E) (hh : h ≠ 0) (hc : Continuous H)
    (hH : Hermitian H) (hs : ActionCore.Stationary (trial h H p)) (a b : ℝ) :
    ‖p.pos a‖ = ‖p.pos b‖ := by
  have he := (stationary_iff_schrodinger h H p hc hH).mp hs
  have hsq := norm_sq_constant h H p hh hH he a b
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end RelSchrodinger
