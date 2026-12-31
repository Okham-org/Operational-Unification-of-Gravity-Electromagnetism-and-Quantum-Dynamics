import ActionCore
import Localization
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A classical, one-coordinate variational problem on the time line.
    All compact intervals are tested. The Lagrangian is specified by its
    density and continuous directional derivative at every (t,x,v). -/
noncomputable section
namespace Mechanics
open MeasureTheory Set ActionCore
open scoped Topology

structure Density where
  L : ℝ → ℝ → ℝ → ℝ
  X : ℝ → ℝ → ℝ → ℝ
  P : ℝ → ℝ → ℝ → ℝ
  cL : Continuous (fun z : ℝ × ℝ × ℝ => L z.1 z.2.1 z.2.2)
  cX : Continuous (fun z : ℝ × ℝ × ℝ => X z.1 z.2.1 z.2.2)
  cP : Continuous (fun z : ℝ × ℝ × ℝ => P z.1 z.2.1 z.2.2)
  diff : ∀ t x v h k e : ℝ,
    HasDerivAt (fun s => L t (x+s*h) (v+s*k))
      (h * X t (x+e*h) (v+e*k) + k * P t (x+e*h) (v+e*k)) e

structure Curve where
  x : ℝ → ℝ
  v : ℝ → ℝ
  dx : ∀ t, HasDerivAt x (v t) t
  cv : Continuous v

theorem cx (q : Curve) : Continuous q.x := continuous_iff_continuousAt.mpr
  fun t => (q.dx t).continuousAt

structure Test where
  a : ℝ
  b : ℝ
  order : a < b
  h : Curve
  left : h.x a = 0
  right : h.x b = 0

def bubble (a b : ℝ) (ab : a < b) : Test where
  a := a
  b := b
  order := ab
  h := {
    x := fun t => (t-a)*(b-t)
    v := fun t => (b-t) - (t-a)
    dx := by
      intro t
      simpa only [Pi.mul_def,one_mul, mul_neg_one, sub_eq_add_neg, id_eq] using
        (((hasDerivAt_id' t).sub_const a).mul ((hasDerivAt_id' t).const_sub b))
    cv := by fun_prop }
  left := by simp
  right := by simp

variable (L : Density) (q : Curve)

def force (t : ℝ) := L.X t (q.x t) (q.v t)
def momentum (t : ℝ) := L.P t (q.x t) (q.v t)
def integrand (h : Curve) (e t : ℝ) := L.L t (q.x t + e*h.x t) (q.v t + e*h.v t)
def variation (h : Curve) (e t : ℝ) :=
  h.x t * L.X t (q.x t + e*h.x t) (q.v t + e*h.v t) +
  h.v t * L.P t (q.x t + e*h.x t) (q.v t + e*h.v t)
def path (u : Test) (e : ℝ) := ∫ t in u.a..u.b, integrand L q u.h e t

theorem force_cont : Continuous (force L q) :=
  L.cX.comp (continuous_id.prodMk ((cx q).prodMk q.cv))

theorem momentum_cont : Continuous (momentum L q) :=
  L.cP.comp (continuous_id.prodMk ((cx q).prodMk q.cv))

theorem integrand_cont (h : Curve) (e : ℝ) : Continuous (integrand L q h e) :=
  L.cL.comp (continuous_id.prodMk (((cx q).add (continuous_const.mul (cx h))).prodMk
    (q.cv.add (continuous_const.mul h.cv))))

theorem join (h : Curve) (a b c e : ℝ) :
    (∫ t in a..b, integrand L q h e t) + (∫ t in b..c, integrand L q h e t) =
    ∫ t in a..c, integrand L q h e t :=
  intervalIntegral.integral_add_adjacent_intervals
    ((integrand_cont L q h e).intervalIntegrable _ _)
    ((integrand_cont L q h e).intervalIntegrable _ _)

theorem variation_cont (h : Curve) :
    Continuous (fun z : ℝ × ℝ => variation L q h z.1 z.2) := by
  have hc : Continuous (fun z : ℝ × ℝ =>
      (z.2, q.x z.2 + z.1*h.x z.2, q.v z.2 + z.1*h.v z.2)) :=
    continuous_snd.prodMk ((((cx q).comp continuous_snd).add
      (continuous_fst.mul ((cx h).comp continuous_snd))).prodMk
      ((q.cv.comp continuous_snd).add (continuous_fst.mul (h.cv.comp continuous_snd))))
  exact (((cx h).comp continuous_snd).mul (L.cX.comp hc)).add
    ((h.cv.comp continuous_snd).mul (L.cP.comp hc))

theorem differentiate (u : Test) : HasDerivAt (path L q u)
    (∫ t in u.a..u.b, u.h.x t * force L q t + u.h.v t * momentum L q t) 0 := by
  have hc := variation_cont L q u.h
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1) |>.prod
    (isCompact_uIcc (a := u.a) (b := u.b))).exists_bound_of_continuousOn hc.continuousOn
  have h0 : Continuous (variation L q u.h 0) := hc.comp (continuous_const.prodMk continuous_id)
  have he : Icc (-1:ℝ) 1 ∈ 𝓝 (0:ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have H := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := integrand L q u.h) (F' := variation L q u.h) (bound := fun _ => C)
    (μ := volume) (a := u.a) (b := u.b) he
    (Filter.Eventually.of_forall fun e => (integrand_cont L q u.h e).aestronglyMeasurable)
    ((integrand_cont L q u.h 0).intervalIntegrable _ _)
    h0.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ht e he' => hC (e,t) ⟨he',uIoc_subset_uIcc ht⟩)
    (continuous_const.intervalIntegrable _ _)
    (Filter.Eventually.of_forall fun t _ e _ => L.diff t (q.x t) (q.v t) (u.h.x t) (u.h.v t) e)
  have H' := H.2
  simp only [variation, zero_mul, add_zero] at H'
  exact H'

variable (dp : ℝ → ℝ) (cp : Continuous dp) (hp : ∀ t, HasDerivAt (momentum L q) (dp t) t)

include cp hp in
theorem first_variation (u : Test) : HasDerivAt (path L q u)
    (∫ t in u.a..u.b, u.h.x t * (force L q t - dp t)) 0 := by
  have hD : Continuous (fun t => u.h.v t * momentum L q t + u.h.x t * dp t) :=
    (u.h.cv.mul (momentum_cont L q)).add ((cx u.h).mul cp)
  have hR : Continuous (fun t => u.h.x t * (force L q t - dp t)) := (cx u.h).mul ((force_cont L q).sub cp)
  have hb := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := u.a) (b := u.b) (f := fun t => u.h.x t * momentum L q t)
    (fun t _ => (u.h.dx t).mul (hp t)) (hD.intervalIntegrable _ _)
  simp only [u.left,u.right,zero_mul,sub_zero] at hb
  have hi : (∫ t in u.a..u.b, u.h.x t * force L q t + u.h.v t * momentum L q t) =
      ∫ t in u.a..u.b, u.h.x t * (force L q t - dp t) := by
    have eq : (fun t => u.h.x t * force L q t + u.h.v t * momentum L q t) =
        fun t => u.h.x t * (force L q t - dp t) +
          (u.h.v t * momentum L q t + u.h.x t * dp t) := by funext t; ring
    rw [eq, intervalIntegral.integral_add (hR.intervalIntegrable _ _) (hD.intervalIntegrable _ _),
      hb, add_zero]
  rw [← hi]
  exact differentiate L q u

include cp hp in
theorem euler_lagrange : Stationary (path L q) ↔ ∀ t, dp t = force L q t := by
  rw [stationary_iff (first_variation L q dp cp hp)]
  constructor
  · intro H t
    have r := Localization.localize _ ((force_cont L q).sub cp)
      (fun a b hab => H (bubble a b hab)) t
    exact (sub_eq_zero.mp r).symm
  · intro H u
    simp [H]

def oscillator (m k : ℝ) : Density where
  L := fun _ x v => (m*v*v - k*x*x)/2
  X := fun _ x _ => -k*x
  P := fun _ _ v => m*v
  cL := by fun_prop
  cX := by fun_prop
  cP := by fun_prop
  diff := by
    intro t x v h u e
    have hx := ((hasDerivAt_id' e).mul_const h).const_add x
    have hv := ((hasDerivAt_id' e).mul_const u).const_add v
    convert ((((hv.const_mul m).mul hv).sub ((hx.const_mul k).mul hx)).div_const 2) using 1
    ring

theorem newton (m k : ℝ) (acc : ℝ → ℝ) (ca : Continuous acc)
    (ha : ∀ t, HasDerivAt q.v (acc t) t) :
    Stationary (path (oscillator m k) q) ↔ ∀ t, m * acc t + k * q.x t = 0 := by
  rw [euler_lagrange (oscillator m k) q (fun t => m * acc t) (continuous_const.mul ca)
    (fun t => (ha t).const_mul m)]
  simp only [force, oscillator, neg_mul, eq_neg_iff_add_eq_zero]

end Mechanics
