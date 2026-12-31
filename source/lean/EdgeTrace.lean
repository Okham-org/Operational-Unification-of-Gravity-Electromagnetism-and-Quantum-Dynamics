import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An interval and a discrete edge with the same boundary energy

No source or sensor is allowed in the interior. The continuum trial
fields have continuous derivative on [0,1] and are defined on the real
line to avoid any convention about endpoint derivatives. The parameter
is dimensionless. The remaining energy may depend on all visible sites.
-/

noncomputable section
namespace TraceStudy
open Set MeasureTheory

def edge (w a b : ℝ) := w/2 * (b-a)^2
def splitCost (w a b x : ℝ) := edge (2*w) a x + edge (2*w) x b

theorem split_identity (w a b x : ℝ) :
    splitCost w a b x = edge w a b + 2*w*(x-(a+b)/2)^2 := by
  unfold splitCost edge
  ring

theorem discrete (w a b : ℝ) (hw : 0 ≤ w) :
    IsLeast (Set.range (splitCost w a b)) (edge w a b) := by
  constructor
  · exact ⟨(a+b)/2, by rw [split_identity]; ring⟩
  · rintro _ ⟨x,rfl⟩
    rw [split_identity]
    exact le_add_of_nonneg_right (mul_nonneg (by linarith) (sq_nonneg _))

def Admissible (a b : ℝ) (f g : ℝ → ℝ) : Prop :=
  f 0 = a ∧ f 1 = b ∧ ContinuousOn g (Icc 0 1) ∧ ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t

def wire (w : ℝ) (g : ℝ → ℝ) := w/2 * ∫ t in (0:ℝ)..1, (g t)^2

theorem identity {a b : ℝ} {f g : ℝ → ℝ} (h : Admissible a b f g) (w : ℝ) :
    wire w g = edge w a b + w/2 * ∫ t in (0:ℝ)..1, (g t - (b-a))^2 := by
  obtain ⟨h0,h1,hc,hd⟩ := h
  have cg : ContinuousOn g (uIcc 0 1) := by rwa [uIcc_of_le zero_le_one]
  have ig := cg.intervalIntegrable (μ := volume)
  have eg : (∫ t in (0:ℝ)..1, g t) = b-a := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) _ ig, h0, h1]
    rwa [uIcc_of_le zero_le_one]
  have ia : IntervalIntegrable (fun t => (g t)^2) volume 0 1 := (cg.pow 2).intervalIntegrable (μ := volume)
  have ib := ig.const_mul (2*(b-a))
  have expand (t : ℝ) : (g t - (b-a))^2 =
      (g t)^2 - 2*(b-a)*g t + (b-a)^2 := by ring
  simp_rw [expand]
  rw [intervalIntegral.integral_add (ia.sub ib) intervalIntegrable_const,
    intervalIntegral.integral_sub ia ib, intervalIntegral.integral_const_mul,
    eg,intervalIntegral.integral_const,smul_eq_mul]
  unfold wire edge
  ring

theorem affine (a b : ℝ) : Admissible a b (fun t => a + t*(b-a)) (fun _ => b-a) := by
  refine ⟨by ring,by ring,continuousOn_const,fun t _ => ?_⟩
  simpa using (((hasDerivAt_id' t).mul_const (b-a)).const_add a)

theorem continuum (w a b : ℝ) (hw : 0 ≤ w) :
    IsLeast {z : ℝ | ∃ f g, Admissible a b f g ∧ wire w g = z} (edge w a b) := by
  constructor
  · refine ⟨_,_,affine a b,?_⟩
    simp [wire,edge]
  · rintro _ ⟨f,g,h,rfl⟩
    rw [identity h]
    exact le_add_of_nonneg_right (mul_nonneg (by linarith)
      (intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)))

/-- The extra energy can include the entire visible nonlinear loading law. -/
theorem same_minimizers {X : Type} (A a b : X → ℝ) (w : ℝ) (hw : 0 ≤ w) (x : X) :
    (∀ y, A x + edge w (a x) (b x) ≤ A y + edge w (a y) (b y)) ↔
    ∃ f g, Admissible (a x) (b x) f g ∧
      ∀ y F H, Admissible (a y) (b y) F H → A x + wire w g ≤ A y + wire w H := by
  constructor
  · intro hm
    obtain ⟨f,g,h,eq⟩ := (continuum w (a x) (b x) hw).1
    refine ⟨f,g,h,fun y F H hy => ?_⟩
    rw [eq]
    exact (hm y).trans (add_le_add_right ((continuum w (a y) (b y) hw).2 ⟨F,H,hy,rfl⟩) _)
  · rintro ⟨f,g,h,hm⟩ y
    obtain ⟨F,H,hy,eq⟩ := (continuum w (a y) (b y) hw).1
    rw [← eq]
    exact (add_le_add_right ((continuum w (a x) (b x) hw).2 ⟨f,g,h,rfl⟩) _).trans (hm y F H hy)

end TraceStudy
end
