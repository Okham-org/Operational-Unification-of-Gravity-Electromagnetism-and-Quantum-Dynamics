import Symmetry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/- A phase clock on a whole interval where the assumed equations hold.
   Its origin and orientation are choices. It is not a universal time. -/
noncomputable section
namespace InternalClock
open AnchorSymmetry
variable {f : Record} {I : Set ℝ} {a t k g : ℝ}

def amp (f : Record) (t : ℝ) := f.x t ^ 2 + f.y t ^ 2
def rate (f : Record) (t : ℝ) := orbital f t / amp f t
def phase (f : Record) (a t : ℝ) := ∫ u in a..t, rate f u

theorem bloch_bound (u v z : ℝ) (h : u^2+v^2+z^2 ≤ 1) : |z| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg u, sq_nonneg v]

theorem field_ne (h : orbital f t ≠ 0) : 0 < amp f t := by
  by_cases hx : f.x t = 0
  · have hy : f.y t ≠ 0 := by
      intro hz
      exact h (by simp [orbital,hx,hz])
    simpa [amp,hx] using sq_pos_of_ne_zero hy
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)

-- The strict threshold is optimal as a guarantee from the population bound alone.
theorem threshold (c : ℝ) :
    (∀ z : ℝ, |z| ≤ 1 → c-z/2 ≠ 0) ↔ 1/2 < |c| := by
  constructor
  · intro h
    by_contra! h'
    have hz : |2*c| ≤ 1 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
    exact h (2*c) hz (by ring)
  · intro hc z hz he
    have e : z = 2*c := by linarith
    rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hz
    linarith

theorem chart_x (h : Laws f k k g g t) (hx : f.x t ≠ 0) :
    HasDerivAt (fun s => Real.arctan (f.y s / f.x s)) (rate f t) t := by
  apply (h.dy.div h.dx hx).arctan.congr_deriv
  unfold rate orbital amp
  simp only [Pi.div_apply]
  have ha := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg (f.y t))
  field_simp

theorem chart_y (h : Laws f k k g g t) (hy : f.y t ≠ 0) :
    HasDerivAt (fun s => -Real.arctan (f.x s / f.y s)) (rate f t) t := by
  apply (h.dx.div h.dy hy).arctan.neg.congr_deriv
  unfold rate orbital amp
  simp only [Pi.div_apply]
  have ha := add_pos_of_nonneg_of_pos (sq_nonneg (f.x t)) (sq_pos_of_ne_zero hy)
  field_simp
  ring

theorem rate_cont (h : Laws f k k g g t) (e : orbital f t ≠ 0) :
    ContinuousAt (rate f) t := by
  exact (exchange h).continuousAt.div
    ((h.dx.continuousAt.pow 2).add (h.dy.continuousAt.pow 2)) (field_ne e).ne'

theorem running (hi : IsOpen I) (hc : Convex ℝ I) (ha : a ∈ I)
    (dyn : ∀ t ∈ I, ∃ k g, Laws f k k g g t)
    (hz : ∀ t ∈ I, |f.z t| ≤ 1) (c : 1/2 < |charge f 1 a|) :
    (∀ t ∈ I, 0 < amp f t ∧ HasDerivAt (phase f a) (rate f t) t) ∧
    (0 < charge f 1 a → StrictMonoOn (phase f a) I) ∧
    (charge f 1 a < 0 → StrictAntiOn (phase f a) I) := by
  have eq : ∀ t ∈ I, orbital f t = charge f 1 a - f.z t/2 := by
    intro t ht
    have e := conserved hi hc.isPreconnected dyn ha ht
    unfold charge at *
    linarith
  have ne : ∀ t ∈ I, orbital f t ≠ 0 := by
    intro t ht
    rw [eq t ht]
    exact (threshold _).mpr c _ (hz t ht)
  have cont : ContinuousOn (rate f) I := by
    intro t ht
    obtain ⟨k,g,d⟩ := dyn t ht
    exact (rate_cont d (ne t ht)).continuousWithinAt
  have hd : ∀ t ∈ I, HasDerivAt (phase f a) (rate f t) t := by
    intro t ht
    exact intervalIntegral.integral_hasDerivAt_right
      (cont.mono (hc.ordConnected.uIcc_subset ha ht)).intervalIntegrable
      (ContinuousOn.stronglyMeasurableAtFilter hi cont t ht)
      (cont.continuousAt (hi.mem_nhds ht))
  have cp : ContinuousOn (phase f a) I := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  refine ⟨fun t ht => ⟨field_ne (ne t ht),hd t ht⟩,?_,?_⟩
  · intro hp
    apply strictMonoOn_of_deriv_pos hc cp
    intro t ht
    have hu := interior_subset ht
    rw [(hd t hu).deriv,rate,eq t hu]
    rw [abs_of_pos hp] at c
    exact div_pos (by linarith [(abs_le.mp (hz t hu)).2]) (field_ne (ne t hu))
  · intro hn
    apply strictAntiOn_of_deriv_neg hc cp
    intro t ht
    have hu := interior_subset ht
    rw [(hd t hu).deriv,rate,eq t hu]
    rw [abs_of_neg hn] at c
    exact div_neg_of_neg_of_pos (by linarith [(abs_le.mp (hz t hu)).1]) (field_ne (ne t hu))

-- Any other continuous phase with this derivative differs only by its origin.
theorem common_origin (hi : IsOpen I) (hc : IsPreconnected I)
    (T U : ℝ → ℝ) (dT : ∀ t ∈ I, HasDerivAt T (rate f t) t)
    (dU : ∀ t ∈ I, HasDerivAt U (rate f t) t) (ha : a ∈ I) (ht : t ∈ I) :
    T t - T a = U t - U a := by
  have hd : ∀ s ∈ I, HasDerivAt (fun x => T x - U x) 0 s := by
    intro s hs
    have e := (dT s hs).sub (dU s hs)
    rw [sub_self] at e
    exact e
  have e := hi.is_const_of_deriv_eq_zero hc
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) ht ha
  change T t - U t = T a - U a at e
  linarith

end InternalClock
