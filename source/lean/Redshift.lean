import RelojInterno
import Principios.Records
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Comparing internal clocks at labelled sites

Each site has the same source, observer, transfer path and internal readout.
A schedule pairs points on those paths with points on the reference path.
The label h and this pairing are extra structure for posing the comparison.
No metric or field equation is supplied by DimensionModels.Laws.

The examples show underdetermination even among smooth schedules with
stationary rates. The final theorem tests an additional translation symmetry.
-/
namespace RedshiftStudy
noncomputable section

open DimensionModels Determinista RelojInterno

/-- The parameter u labels progress at the reference site h = 0. -/
structure Schedule where
  rate : ℝ → ℝ
  positive : ∀ h, 0 < rate h
  reference : rate 0 = 1
  smooth : ContDiff ℝ ⊤ rate

def state (p : Schedule) (h u : ℝ) : ℝ := path (p.rate h * u) (1 : ℝ)

def share (p : Schedule) (h u : ℝ) : ℝ := reading (state p h u)

/-- One step at each site corresponds to one step of the reference clock.
All sites have the same energy budget and the same memory function. -/
def site (p : Schedule) (h : ℝ) : Account ℝ where
  step := fun x y => path (p.rate h) x = y
  energy := fun _ => 2
  source := fun x => 2 - reading x
  observer := reading
  memory := reading
  detected := fun x y => path (p.rate h) x = y ∧ reading x ≠ reading y
  tick := fun x y => path (p.rate h) x = y ∧ reading x < reading y

theorem site_laws (p : Schedule) (h : ℝ) : Laws (site p h) := by
  constructor
  · exact fun _ _ e => ⟨e.1, rfl, e.2⟩
  · exact (Determinista.laws ℝ).positive
  · exact (Determinista.laws ℝ).shares
  · exact fun _ _ _ => rfl
  · exact fun _ _ e => ⟨e.1, e.2.ne⟩

theorem genuine_ticks (p : Schedule) (h u : ℝ) :
    (site p h).tick (state p h u) (state p h (u + 1)) := by
  constructor
  · rw [state, state, mul_add, mul_one, add_comm, comp_path]
  · apply strict_transfer (one_ne_zero : (1 : ℝ) ≠ 0)
    exact mul_lt_mul_of_pos_left (lt_add_one u) (p.positive h)

/-- The readout is computed from the two energy shares actually reached. -/
def elapsed (p : Schedule) (h s t : ℝ) : ℝ := C (share p h t) - C (share p h s)

theorem elapsed_eq (p : Schedule) (h s t : ℝ) :
    elapsed p h s t = p.rate h * (t - s) := by
  unfold elapsed share state
  rw [diferencia one_ne_zero, mul_sub]

theorem comparison (p : Schedule) (h s t : ℝ) (hne : t ≠ s) :
    elapsed p h s t / elapsed p 0 s t = p.rate h := by
  rw [elapsed_eq, elapsed_eq, p.reference, one_mul, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne)]

def ratio (p : Schedule) (h : ℝ) : ℝ := elapsed p h 0 1 / elapsed p 0 0 1

theorem ratio_eq (p : Schedule) : ratio p = p.rate :=
  funext fun h => comparison p h 0 1 one_ne_zero

/-- The same entire reference history occurs for every schedule. -/
theorem reference_history (p q : Schedule) : share p 0 = share q 0 := by
  funext u
  rw [share, share, state, state, p.reference, q.reference]

/-- At every nonzero site H any positive ratio r is attainable, even
with the first spatial derivative at the reference prescribed as k. -/
theorem arbitrary_ratio (k : ℝ) {H r : ℝ} (hH : H ≠ 0) (hr : 0 < r) :
    ∃ p : Schedule, HasDerivAt (ratio p) k 0 ∧ ratio p H = r := by
  let a := (Real.log r - k * H) / (H * H)
  let p : Schedule := {
    rate := fun h => Real.exp (k * h + a * (h * h))
    positive := fun _ => Real.exp_pos _
    reference := by simp
    smooth := by fun_prop }
  refine ⟨p, ?_, ?_⟩
  · rw [ratio_eq]
    have d := hasDerivAt_id' (0 : ℝ)
    simpa [p] using ((d.const_mul k).add ((d.mul d).const_mul a)).exp
  · rw [ratio_eq]
    change Real.exp (k * H + a * (H * H)) = r
    rw [show a * (H * H) = Real.log r - k * H from div_mul_cancel₀ _ (mul_ne_zero hH hH),
        add_sub_cancel, Real.exp_log hr]

/-- The record includes all reference memories and even the local slope.
The operational premises still do not identify the distant rate. -/
def calibration (p : Schedule) : (ℝ → ℝ) × ℝ := (share p 0, deriv (ratio p) 0)

theorem no_calibration_readout {H : ℝ} (hH : H ≠ 0) :
    ¬ ∃ L : Set.range calibration → ℝ,
      ∀ p : Schedule, ratio p H = L (Set.rangeFactorization calibration p) := by
  obtain ⟨p, dp, hp⟩ := arbitrary_ratio 0 hH (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨q, dq, hq⟩ := arbitrary_ratio 0 hH (show (0 : ℝ) < 2 by norm_num)
  apply Principios.noRangeReadout_of_collision (record := calibration)
    (Q := fun p => ratio p H) (x := p) (y := q)
  · exact Prod.ext (reference_history p q) (dp.deriv.trans dq.deriv.symm)
  · rw [hp, hq]
    norm_num

/-- Additional condition: the ratio between sites x and x+d depends
only on their displacement, for all real sites and displacements. -/
def homogeneous (p : Schedule) : Prop :=
  ∀ x y d : ℝ, ratio p (x + d) / ratio p x = ratio p (y + d) / ratio p y

/-- Under this extra symmetry one measured slope fixes the entire law.
The symmetry does not determine the slope or impose any dynamics of gravity. -/
theorem exponential_of_homogeneous (p : Schedule) {k : ℝ}
    (slope : HasDerivAt (ratio p) k 0) (symm : homogeneous p) (h : ℝ) :
    ratio p h = Real.exp (k * h) := by
  have pos : ∀ x, 0 < ratio p x := by rw [ratio_eq]; exact p.positive
  have unit : ratio p 0 = 1 := by rw [ratio_eq, p.reference]
  have mult (x d : ℝ) : ratio p (x + d) = ratio p x * ratio p d := by
    have e := symm x 0 d
    rw [zero_add, unit, div_one] at e
    rw [(div_eq_iff (pos x).ne').mp e, mul_comm]
  let f := fun x => Real.log (ratio p x) - k * x
  have add (x d : ℝ) : f (x + d) = f x + f d := by
    unfold f
    rw [mult, Real.log_mul (pos x).ne' (pos d).ne']
    ring
  have df : HasDerivAt f 0 0 := by
    simpa [f, unit, Pi.sub_def] using (slope.log (pos 0).ne').sub ((hasDerivAt_id' (0 : ℝ)).const_mul k)
  have zero (x : ℝ) : HasDerivAt f 0 x := by
    have d := df.comp_of_eq x ((hasDerivAt_id' x).sub_const x) (sub_self x).symm
    have e : (fun y => f x + (f ∘ fun z => z - x) y) = f := by
      funext y
      simp only [Function.comp_apply, ← add, add_sub_cancel]
    simpa only [e, zero_mul] using d.const_add (f x)
  have same := is_const_of_deriv_eq_zero (fun x => (zero x).differentiableAt)
    (fun x => (zero x).deriv) h 0
  have val : Real.log (ratio p h) = k * h := by
    simpa [f, unit, sub_eq_zero] using same
  rw [← val, Real.exp_log (pos h)]

end
end RedshiftStudy
