import LapseInverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Two genuine fixed-endpoint variational laws on one and the same
    operational account. The observer uses the oriented first coordinate.
    A constant rest energy fixes the positive baseline. -/
noncomputable section
namespace MagneticPair
open Mechanics DimensionModels ActionCore Real LapseInverse

structure State where
  x : ℝ
  y : ℝ
  p : ℝ
  q : ℝ

def energy (s : State) := 1 + (s.p^2 + s.q^2)/2

def record : Account State where
  energy := energy
  source := fun s => 1 + s.p^2/2
  observer := fun s => s.q^2/2
  memory := State.x
  step := fun s t => energy s = energy t
  detected := fun s t => energy s = energy t ∧ s.x ≠ t.x
  tick := fun s t => energy s = energy t ∧ s.x < t.x

theorem laws : Laws record := by
  constructor
  · exact fun _ _ h => ⟨h.1,h.1,h.2⟩
  · intro s
    change 0 < 1 + (s.p^2+s.q^2)/2
    positivity
  · intro s
    simp only [record,energy]
    refine ⟨by positivity,by positivity,by ring⟩
  · exact fun _ _ h => h
  · exact fun _ _ h => ⟨h.1,h.2.ne⟩

def L (B x N : ℝ) (v : ℝ × ℝ) := (v.1^2+v.2^2)/(2*N) - N + B*x*v.2

theorem clock (B x : ℝ) : Covariant (L B x) := by
  intro c N hc hn v
  simp only [L,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  field_simp

theorem same_energy (B : ℝ) (s : State) :
    HasDerivAt (fun n => L B s.x n (s.p,s.q)) (-record.energy s) 1 := by
  have h := canonical_response (fun v : ℝ × ℝ => (v.1^2+v.2^2)/2) 1 1 one_pos (s.p,s.q)
  have he : (fun n => L B s.x n (s.p,s.q)) =
      (fun n => evenPart (fun v : ℝ × ℝ => (v.1^2+v.2^2)/2) 1 n (s.p,s.q) + B*s.x*s.q) := by
    funext n
    simp only [L,evenPart,mul_one,div_mul_eq_div_div]
  rw [he]
  simpa only [reading,record,energy,one_pow,div_one,add_comm] using h.add_const (B*s.x*s.q)

/-- Vary x and y separately, with the other curve held fixed. Each family
    evaluates exactly the same density L at unit lapse. -/
def alongX (B : ℝ) (Y : Curve) : Density where
  L := fun t x p => L B x 1 (p,Y.v t)
  X := fun t _ _ => B*Y.v t
  P := fun _ _ p => p
  cL := by have := Y.cv; unfold L; fun_prop
  cX := by exact continuous_const.mul (Y.cv.comp continuous_fst)
  cP := by fun_prop
  diff := by
    intro t x p h k e
    have d := (((((hasDerivAt_id' e).mul_const k).const_add p).fun_pow 2).add_const
      (Y.v t ^ 2)).div_const (2*1)
    have f := ((((hasDerivAt_id' e).mul_const h).const_add x).const_mul B).mul_const (Y.v t)
    convert (d.sub_const 1).fun_add f using 1
    · rfl
    norm_num
    ring

def alongY (B : ℝ) (X : Curve) : Density where
  L := fun t _ q => L B (X.x t) 1 (X.v t,q)
  X := fun _ _ _ => 0
  P := fun t _ q => q+B*X.x t
  cL := by have := X.cv; have := cx X; unfold L; fun_prop
  cX := continuous_const
  cP := by exact continuous_snd.snd.add (continuous_const.mul ((cx X).comp continuous_fst))
  diff := by
    intro t y q h k e
    have v := ((hasDerivAt_id' e).mul_const k).const_add q
    have d := (((v.fun_pow 2).const_add (X.v t ^ 2)).div_const (2*1)).sub_const 1
    convert d.fun_add (v.const_mul (B*X.x t)) using 1
    · rfl
    norm_num
    ring

def X : Curve where
  x := sin
  v := cos
  dx := hasDerivAt_sin
  cv := continuous_cos

def Y (s : ℝ) : Curve where
  x := fun t => s*(cos t-1)
  v := fun t => s*(-sin t)
  dx := fun t => ((hasDerivAt_cos t).sub_const 1).const_mul s
  cv := by fun_prop

def stationary (B s : ℝ) : Prop :=
  Stationary (path (alongX B (Y s)) X) ∧ Stationary (path (alongY B X) (Y s))

theorem selects (B s : ℝ) (hs : s^2 = 1) : stationary B s ↔ B = s := by
  have dx : ∀ t, HasDerivAt (momentum (alongX B (Y s)) X) (-sin t) t := hasDerivAt_cos
  have dy : ∀ t, HasDerivAt (momentum (alongY B X) (Y s)) (s*(-cos t)+B*cos t) t :=
    fun t => (((hasDerivAt_sin t).neg).const_mul s).fun_add ((hasDerivAt_sin t).const_mul B)
  rw [stationary,euler_lagrange _ _ _ (by fun_prop) dx,
    euler_lagrange _ _ _ (by fun_prop) dy]
  simp only [force,alongX,alongY,Y]
  constructor
  · intro h
    have h0 := h.2 0
    rw [cos_zero] at h0
    linarith
  · rintro rfl
    constructor
    · intro t
      linear_combination sin t * hs
    · intro t
      ring

def run (s t : ℝ) : State := ⟨X.x t,(Y s).x t,X.v t,(Y s).v t⟩

theorem balance (s : ℝ) (hs : s^2 = 1) (t : ℝ) : record.energy (run s t) = 3/2 := by
  simp only [record,energy,run,X,Y,mul_pow,hs,neg_sq,one_mul]
  linarith [sin_sq_add_cos_sq t]

theorem tick (s : ℝ) (hs : s^2 = 1) : record.tick (run s 0) (run s (π/2)) := by
  refine ⟨(balance s hs 0).trans (balance s hs _).symm,?_⟩
  simp [run,X]

/-- At the same nonzero clock reading both trajectories exchange energy
    between the same shares, but their transverse coordinates disagree.
    Exchanging actions fails the fixed-endpoint stationarity test. -/
theorem witness :
    Laws record ∧ (∀ s B, HasDerivAt (fun n => L B s.x n (s.p,s.q)) (-record.energy s) 1) ∧
    run 1 0 = run (-1) 0 ∧
    stationary 1 1 ∧ stationary (-1) (-1) ∧ ¬stationary 1 (-1) ∧ ¬stationary (-1) 1 ∧
    (∀ s : ℝ, s^2 = 1 → record.tick (run s 0) (run s (π/2)) ∧
      record.memory (run s (π/2)) = 1 ∧ record.observer (run s 0) = 0 ∧
      record.observer (run s (π/2)) = 1/2) ∧
    (run 1 (π/2)).y = -1 ∧ (run (-1) (π/2)).y = 1 := by
  have p := selects 1 1 (by norm_num)
  have m := selects (-1) (-1) (by norm_num)
  refine ⟨laws,fun s B => same_energy B s,?_,p.mpr rfl,m.mpr rfl,
    fun h => (by norm_num : (1:ℝ) ≠ -1) ((selects 1 (-1) (by norm_num)).mp h),
    fun h => (by norm_num : (-1:ℝ) ≠ 1) ((selects (-1) 1 (by norm_num)).mp h),?_,?_,?_⟩
  · simp [run,X,Y]
  · intro s hs
    refine ⟨tick s hs,?_,?_,?_⟩ <;> simp [record,run,X,Y,hs]
  · simp [run,Y]
  · simp [run,Y]


theorem ordered (s : ℝ) :
    StrictMonoOn (fun t => record.memory (run s t)) (Set.Icc 0 (π/2)) :=
  strictMonoOn_sin.mono (Set.Icc_subset_Icc (by linarith [pi_pos]) le_rfl)

def jointPath (B : ℝ) (X Y : Curve) (u v : Test) (e : ℝ) :=
  ∫ t in u.a..u.b, L B (X.x t + e*u.h.x t) 1
    (X.v t + e*u.h.v t, Y.v t + e*v.h.v t)

/-- The only mixed term is quadratic in the variation parameter. -/
theorem simultaneous {B : ℝ} {X Y : Curve}
    (p : Stationary (path (alongX B Y) X) ∧ Stationary (path (alongY B X) Y)) (u v : Test)
    (a : v.a = u.a) (b : v.b = u.b) : HasDerivAt (jointPath B X Y u v) 0 0 := by
  let Lx := alongX B Y
  let Ly := alongY B X
  let f := fun t => B*u.h.x t*v.h.v t
  have cf : Continuous f := (continuous_const.mul (cx u.h)).mul v.h.cv
  have eq : jointPath B X Y u v = fun e =>
      path Lx X u e + path Ly Y v e - path Lx X u 0 +
        e^2 * (∫ t in u.a..u.b, f t) := by
    funext e
    unfold path
    rw [a,b]
    have cx' := (integrand_cont Lx X u.h e).intervalIntegrable u.a u.b (μ := MeasureTheory.volume)
    have cy' := (integrand_cont Ly Y v.h e).intervalIntegrable u.a u.b (μ := MeasureTheory.volume)
    have c0 := (integrand_cont Lx X u.h 0).intervalIntegrable u.a u.b (μ := MeasureTheory.volume)
    have cp : Continuous (fun t => e^2 * f t) := continuous_const.mul cf
    rw [← intervalIntegral.integral_add cx' cy',
      ← intervalIntegral.integral_sub (cx'.add cy') c0,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((cx'.add cy').sub c0) (cp.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [integrand,Lx,Ly,alongX,alongY,L,f]
    ring
  rw [eq]
  have z := (((hasDerivAt_id' (0:ℝ)).fun_pow 2).mul_const (∫ t in u.a..u.b, f t))
  simpa using ((((p.1 u).fun_add (p.2 v)).sub_const (path Lx X u 0)).fun_add z)

end MagneticPair
