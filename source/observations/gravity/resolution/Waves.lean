import Resolution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Local circular Rosen waves, after Cropp & Visser, arXiv:1004.2734,
eqs. (40)-(44). The reduced Rosen Ricci formula is a physical input.
No global tensor theory, observer axioms, or convergence of curvature
under uniform metric convergence is assumed. The second part is a
scalar screen calculation, independent of any frame transport theorem. -/
noncomputable section
namespace Waves
open Real Filter
open scoped Topology

def env (a t : ℝ) := Real.cos (a*t)
def amp (a w : ℝ) := 2*a/w
def iso (p : ℝ) := Real.sqrt (1+p^2)
def plus (p w t : ℝ) := iso p + p*Real.cos (w*t)
def cross (p w t : ℝ) := p*Real.sin (w*t)
def minus (p w t : ℝ) := iso p - p*Real.cos (w*t)

/-- The only possible Ricci component of a circular Rosen wave
with envelope f, sinh(X₀)=p and frequency w, at a regular point. -/
def ric (f : ℝ → ℝ) (p w t : ℝ) :=
  -2*deriv (deriv f) t / f t - p^2*w^2/2

theorem determinant (p w t : ℝ) :
    plus p w t * minus p w t - cross p w t ^ 2 = 1 ∧ 0 < plus p w t := by
  have sq : (iso p)^2 = 1+p^2 := Real.sq_sqrt (by positivity)
  have h : 0 ≤ iso p := Real.sqrt_nonneg _
  unfold plus minus cross
  constructor
  · linear_combination sq - p^2 * Real.sin_sq_add_cos_sq (w*t)
  · have g : |p*Real.cos (w*t)| < iso p := by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
        (by rw [abs_lt];constructor <;> nlinarith)
    linarith [(abs_lt.mp g).1]

theorem envelope_ode (a t : ℝ) :
    deriv (deriv (env a)) t = -a^2 * env a t := by
  have d : deriv (env a) = fun s => -Real.sin (a*s)*a := by
    funext s
    exact ((((hasDerivAt_id' s).const_mul a).cos).congr_deriv (by simp)).deriv
  rw [d]
  exact (((((hasDerivAt_id' t).const_mul a).sin).neg.mul_const a).congr_deriv
    (by unfold env;ring)).deriv

theorem curvature {a w t : ℝ} (hw : 0 < w) (ht : env a t ≠ 0) :
    ric (env a) (amp a w) w t = 0 ∧ ric (env a) 0 0 t = 2*a^2 := by
  unfold ric amp
  rw [envelope_ode]
  constructor <;> field_simp <;> ring

/-- Largest absolute error of the three independent transverse metric
entries relative to the isotropic limit; the null cross slot is fixed. -/
def dist (a w t : ℝ) :=
  let p := amp a w
  let c := (env a t)^2
  max |c * plus p w t - c| (max |c * cross p w t| |c * minus p w t - c|)

theorem uniform_bound (a w t : ℝ) (hw : 0 < w) :
    dist a w t ≤ (4*|a|)/w := by
  let p := amp a w
  have sq : (iso p)^2 = 1+p^2 := Real.sq_sqrt (by positivity)
  have h : 0 ≤ iso p := Real.sqrt_nonneg _
  have hs : |iso p - 1| ≤ |p| := by
    rw [abs_le]
    constructor <;> nlinarith [abs_nonneg p, sq_abs p]
  have hc : |p * Real.cos (w*t)| ≤ |p| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have f : |(env a t)^2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
  have upper : (4*|a|)/w = 2*|p| := by
    dsimp [p,amp]
    rw [abs_div,abs_of_pos hw,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    ring
  have b : ∀ x : ℝ, |x| ≤ 2*|p| → |(env a t)^2 * x| ≤ 2*|p| := by
    intro x hx
    rw [abs_mul]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) f) hx
  rw [upper]
  unfold dist
  dsimp only
  refine max_le ?_ (max_le ?_ ?_)
  · rw [← mul_sub_one]
    apply b
    change |iso p + p * Real.cos (w*t) - 1| ≤ _
    rw [abs_le] at hc hs ⊢
    constructor <;> linarith
  · apply b
    change |p * Real.sin (w*t)| ≤ _
    rw [abs_mul]
    exact le_trans (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
      (by linarith [abs_nonneg p])
  · rw [← mul_sub_one]
    apply b
    change |iso p - p * Real.cos (w*t) - 1| ≤ _
    rw [abs_le] at hc hs ⊢
    constructor <;> linarith

theorem limit_metric {w : ℕ → ℝ} (a : ℝ) (hw : Tendsto w atTop atTop)
    (t : ℕ → ℝ) : Tendsto (fun n => dist a (w n) (t n)) atTop (𝓝 0) := by
  have lim : Tendsto (fun n => (4*|a|)/w n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hw
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim ?_ ?_
  · exact Eventually.of_forall fun _ => le_max_of_le_left (abs_nonneg _)
  · exact (hw.eventually (eventually_gt_atTop 0)).mono fun n hn =>
      uniform_bound a (w n) (t n) hn

/-- A trace-free circular pair in a chosen screen. The frequency nu
is the rotation rate of the signed components in that screen. -/
def x (a nu t : ℝ) := 2*a*Real.cos (nu*t)
def y (a nu t : ℝ) := a*Real.sin (nu*t)
def avg (f : ℝ → ℝ) (t h : ℝ) := (∫ s in t..t+h, f s) / h

theorem power (a nu t : ℝ) : Resolution.shear (x a nu t) (y a nu t) = 2*a^2 := by
  unfold Resolution.shear x y
  linear_combination 2*a^2 * Real.sin_sq_add_cos_sq (nu*t)

theorem power_avg (a nu t h : ℝ) (hh : 0 < h) :
    avg (fun s => Resolution.shear (x a nu s) (y a nu s)) t h = 2*a^2 := by
  simp only [avg,power,intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left]
  field_simp

theorem signed_avg {a nu t h : ℝ} (hn : 0 < nu) (hh : 0 < h) :
    |avg (x a nu) t h| ≤ 4*|a|/(nu*h) ∧ |avg (y a nu) t h| ≤ 2*|a|/(nu*h) := by
  constructor
  · unfold avg x
    rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left Real.cos hn.ne',smul_eq_mul,integral_cos,
        abs_div,abs_of_pos hh,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
        abs_mul,abs_inv,abs_of_pos hn]
    have b : |Real.sin (nu*(t+h)) - Real.sin (nu*t)| ≤ 2 :=
      (abs_sub _ _).trans (by linarith [Real.abs_sin_le_one (nu*(t+h)),Real.abs_sin_le_one (nu*t)])
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left b (abs_nonneg a)]
  · unfold avg y
    rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left Real.sin hn.ne',smul_eq_mul,integral_sin,
        abs_div,abs_of_pos hh,abs_mul,abs_mul,abs_inv,abs_of_pos hn]
    have b : |Real.cos (nu*t) - Real.cos (nu*(t+h))| ≤ 2 :=
      (abs_sub _ _).trans (by linarith [Real.abs_cos_le_one (nu*(t+h)),Real.abs_cos_le_one (nu*t)])
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left b (abs_nonneg a)]

def defect (a nu t h : ℝ) :=
  avg (fun s => Resolution.shear (x a nu s) (y a nu s)) t h -
  Resolution.shear (avg (x a nu) t h) (avg (y a nu) t h)

/-- Any averaging windows containing an unbounded number of cycles.
They may shrink and the center can change with the frequency. -/
theorem signed_limit {nu h : ℕ → ℝ} (a : ℝ) (t : ℕ → ℝ)
    (hn : ∀ n, 0 < nu n) (hh : ∀ n, 0 < h n)
    (cycles : Tendsto (fun n => nu n*h n) atTop atTop) :
    Tendsto (fun n => avg (x a (nu n)) (t n) (h n)) atTop (𝓝 0) ∧
    Tendsto (fun n => avg (y a (nu n)) (t n) (h n)) atTop (𝓝 0) := by
  constructor
  · have lim : Tendsto (fun n => 4*|a|/(nu n*h n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop cycles
    exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs];exact (signed_avg (hn n) (hh n)).1) lim
  · have lim : Tendsto (fun n => 2*|a|/(nu n*h n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop cycles
    exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs];exact (signed_avg (hn n) (hh n)).2) lim

theorem limit_defect {nu h : ℕ → ℝ} (a : ℝ) (t : ℕ → ℝ)
    (hn : ∀ n, 0 < nu n) (hh : ∀ n, 0 < h n)
    (cycles : Tendsto (fun n => nu n*h n) atTop atTop) :
    Tendsto (fun n => defect a (nu n) (t n) (h n)) atTop (𝓝 (2*a^2)) := by
  obtain ⟨p,q⟩ := signed_limit a t hn hh cycles
  have eq : ∀ n, defect a (nu n) (t n) (h n) =
      2*a^2 - Resolution.shear (avg (x a (nu n)) (t n) (h n))
          (avg (y a (nu n)) (t n) (h n)) := fun n => by
    rw [defect, power_avg _ _ _ _ (hh n)]
  simp_rw [eq]
  simpa only [Resolution.shear,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,
    mul_zero,add_zero,sub_zero] using
    (tendsto_const_nhds (x:=2*a^2)).sub
      (((p.pow 2).div_const 2).add ((q.pow 2).const_mul 2))

/- Match the optical profile to the polar square root of the transverse
shape. Write P=cI+d[[cos φ,sin φ],[sin φ,-cos φ]], c²-d²=1,
2cd=p. In the frame of P the velocity P' P⁻¹ has skew coefficient
-d² w and symmetric coefficients -a sin φ, a cos φ. Rotating at
angular speed d² w cancels the skew. The constant angle -π/4 fixes
the frame convention of x,y. All equations below are scalar entries. -/
theorem root_parameters (p : ℝ) :
    ∃ c d : ℝ, c^2-d^2 = 1 ∧ c^2+d^2 = iso p ∧ 2*c*d = p := by
  let c := Real.sqrt ((iso p + 1)/2)
  have hc : 0 < c := Real.sqrt_pos.mpr (by unfold iso;positivity)
  have h : c^2 = (iso p+1)/2 := Real.sq_sqrt (by unfold iso;positivity)
  have s : iso p ^ 2 = 1 + p^2 := Real.sq_sqrt (by positivity)
  have d2 : (p/(2*c))^2 = (iso p - 1)/2 := by
    rw [div_pow,mul_pow,h]
    have hi : 0 ≤ iso p := Real.sqrt_nonneg _
    field_simp
    nlinarith
  refine ⟨c,p/(2*c),?_,?_,?_⟩
  · rw [d2,h];ring
  · rw [d2,h];ring
  · field_simp

theorem root_entries {p c d : ℝ} (unit : c^2-d^2 = 1)
    (diag : c^2+d^2 = iso p) (off : 2*c*d = p) (w t : ℝ) :
    let m := Real.cos (w*t)
    let n := Real.sin (w*t)
    (c+d*m)^2 + (d*n)^2 = plus p w t ∧
    (c+d*m)*(d*n) + (d*n)*(c-d*m) = cross p w t ∧
    (d*n)^2 + (c-d*m)^2 = minus p w t ∧
    (c+d*m)*(c-d*m) - (d*n)^2 = 1 := by
  dsimp only [plus,cross,minus]
  rw [← diag, ← off]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination d^2 * Real.sin_sq_add_cos_sq (w*t)
  · ring
  · linear_combination d^2 * Real.sin_sq_add_cos_sq (w*t)
  · linear_combination unit - d^2 * Real.sin_sq_add_cos_sq (w*t)

theorem spin {c d a w : ℝ} (hw : 0 < w) (off : 2*c*d = amp a w) (t : ℝ) :
    let m := Real.cos (w*t)
    let n := Real.sin (w*t)
    let u := deriv (fun s => c+d*Real.cos (w*s)) t
    let v := deriv (fun s => d*Real.sin (w*s)) t
    let z := deriv (fun s => c-d*Real.cos (w*s)) t
    u*(c-d*m) - v*d*n = -a*n ∧
    -u*d*n + v*(c+d*m) = a*m + d^2*w ∧
    v*(c-d*m) - z*d*n = a*m - d^2*w ∧
    -v*d*n + z*(c+d*m) = a*n := by
  have f := (hasDerivAt_id' t).const_mul w
  have h : c*d*w = a := by
    unfold amp at off
    rw [eq_div_iff hw.ne'] at off
    linarith
  dsimp only
  rw [((f.cos.const_mul d).const_add c).deriv, (f.sin.const_mul d).deriv,
      ((f.cos.const_mul d).const_sub c).deriv,←h]
  refine ⟨by ring,?_,?_,by ring⟩
  · linear_combination d^2*w * Real.sin_sq_add_cos_sq (w*t)
  · linear_combination -(d^2*w) * Real.sin_sq_add_cos_sq (w*t)

theorem rotated {c d a w : ℝ} (unit : c^2-d^2 = 1)
    (diag : c^2+d^2 = iso (amp a w)) (t : ℝ) :
    let nu := iso (amp a w) * w
    let θ := fun s : ℝ => d^2*w*s - Real.pi/4
    let b := -a * Real.sin (w*t)
    let e := a * Real.cos (w*t)
    deriv θ t = d^2*w ∧
    2*(Real.cos (2*θ t)*b - Real.sin (2*θ t)*e) = x a nu t ∧
    Real.sin (2*θ t)*b + Real.cos (2*θ t)*e = y a nu t := by
  have h : iso (amp a w) = 1 + 2*d^2 := by linarith
  dsimp [x,y]
  have angle : w*t + 2*(d^2*w*t-Real.pi/4) = iso (amp a w)*w*t - Real.pi/2 := by
    rw [h];ring
  have p := congrArg Real.sin angle
  have q := congrArg Real.cos angle
  rw [Real.sin_add,Real.sin_sub_pi_div_two] at p
  rw [Real.cos_add,Real.cos_sub_pi_div_two] at q
  refine ⟨((((hasDerivAt_id' t).const_mul (d^2*w)).sub_const (Real.pi/4)).congr_deriv
    (by ring)).deriv,?_,?_⟩
  · linear_combination -2*a * p
  · linear_combination a * q

def freq (a w : ℝ) := iso (amp a w)*w

/-- Uniformly converging shape, zero microscopic Ricci, and positive
Ricci of the limiting metric equal to the unresolved shear power.
The windows are taken on the affine parameter axis. For a physical
reading take them within a regular patch of the chosen null geodesic. -/
theorem effective {a t : ℝ} (ha : a ≠ 0) (ht : env a t ≠ 0)
    {w h : ℕ → ℝ} (hw : ∀ n, 0 < w n) (hh : ∀ n, 0 < h n)
    (high : Tendsto w atTop atTop)
    (cycles : Tendsto (fun n => w n * h n) atTop atTop) :
    (∀ n, ric (env a) (amp a (w n)) (w n) t = 0) ∧
    (∀ z : ℕ → ℝ, Tendsto (fun n => dist a (w n) (z n)) atTop (𝓝 0)) ∧
    ric (env a) 0 0 t = 2*a^2 ∧ 0 < ric (env a) 0 0 t ∧
    Tendsto (fun n => defect a (freq a (w n)) t (h n)) atTop
      (𝓝 (ric (env a) 0 0 t)) := by
  have eq := (curvature (hw 0) ht).2
  have lo : ∀ n, w n ≤ freq a (w n) := by
    intro n
    have e : 1 ≤ iso (amp a (w n)) := by
      unfold iso
      exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (amp a (w n))])
    exact le_mul_of_one_le_left (hw n).le e
  refine ⟨fun n => (curvature (hw n) ht).1,limit_metric a high,eq,?_,?_⟩
  · rw [eq];positivity
  · rw [eq]
    exact limit_defect a (fun _ => t) (fun n => (hw n).trans_le (lo n)) hh
      (tendsto_atTop_mono (fun n => mul_le_mul_of_nonneg_right (lo n) (hh n).le) cycles)

end Waves
