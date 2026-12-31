import Transport
import Sphere

/-!
# A single transport test on the joint experimental domain

The control l is an optional local adjustment. It need not encode a rate.
The site i labels the whole instrument. A change of site may affect the
size of a contrast, but must preserve a match between two contrasts.
-/

namespace UnifiedStudy
noncomputable section
open Relational ClockStudy JointStudy ProtocolStudy TransportStudy QuantumStudy

def axis (t : ℝ) : Trial := (t,origin)
abbrev Family := ℝ → Instrument

/-- All auxiliary requirements refer to single-variable experiments.
The site parameter is a real label with no physical units assigned. -/
structure Standards (W : Family) : Prop where
  forward : ∀ i, 0 < clock (W i) 1
  unit : clock (W 0) 1 = 1
  timeBound : ∀ i, LocalCeiling (clock (W i))
  siteBound : LocalCeiling (fun i => clock (W i) 1)
  levelBound : LocalCeiling (level (W 0))
  floor : BddBelow (Set.range (total (W 0)))
  range : ∀ p, 0 ≤ prob (W 0) p ∧ prob (W 0) p ≤ 1
  pole : prob (W 0) north = 1

variable {W : Family}

theorem reference (c : Standards W) : Reference delta W axis :=
  ⟨fun _ _ _ _ h => Prod.ext h rfl, c.forward, c.unit, c.timeBound, c.siteBound⟩

theorem controls (c : Standards W) : Controls (W 0) :=
  ⟨c.unit, c.timeBound 0, c.levelBound, c.floor, c.range, c.pole⟩

def Prediction (W : Family) (k b : ℝ) : Prop :=
  ∀ (i t l u : ℝ) (p : PureState),
    W i (t,l,u,p) = base (W i) + Real.exp (k*i) * (t + b*l + (1+p.val.2.2)/2)

theorem at_origin {k b : ℝ} (h : Prediction W k b) : Formula (W 0) b := by
  intro t l u p
  rw [h, mul_zero, Real.exp_zero, one_mul]
  ring

theorem scale_of_prediction {k b : ℝ} (h : Prediction W k b) :
    Scaled W (axis 0) k := by
  rintro i ⟨t,l,u,p⟩
  change W i (t,l,u,p) - base (W i) = _ * (W 0 (t,l,u,p) - base (W 0))
  rw [h i, h 0, mul_zero, Real.exp_zero, one_mul]
  ring

/-- Both coefficients are identifiable for a given complete family,
although the hypothesis does not assign them particular numerical values. -/
theorem classification (c : Standards W) :
    Matches delta W ↔ ∃! params : ℝ × ℝ, Prediction W params.1 params.2 := by
  constructor
  · intro law
    obtain ⟨inv, k, hk, unique⟩ := (matches_iff (reference c)).mp law
    obtain ⟨b, hb, uniq⟩ := (joint_iff (controls c)).mp inv
    refine ⟨(k,b), ?_, ?_⟩
    · intro i t l u p
      have e := hk i (t,l,u,p)
      change W i (t,l,u,p) - base (W i) = Real.exp (k*i) * (W 0 (t,l,u,p) - base (W 0)) at e
      rw [hb] at e
      change W i (t,l,u,p) = base (W i) + Real.exp (k*i) * (t + b*l + (1+p.val.2.2)/2)
      linarith only [e]
    · intro params h
      exact Prod.ext (unique _ (scale_of_prediction h)) (uniq _ (at_origin h))
  · rintro ⟨params, hp, _⟩
    exact of_scaled (law_of_formula (at_origin hp)) (scale_of_prediction hp)

/-- At each site the total is constant along its own trajectory.
The sphere is supplied as a domain of preparations. -/
theorem consequences (law : Matches delta W) (c : Standards W) (pos : 0 < base (W 0)) :
    DimensionModels.Laws (protocol (W 0)) ∧
    (protocol (W 0)).tick 0 1 ∧
    (∀ i u, total (W i) u = base (W i)) ∧
    (∀ ⦃v w : ℂ⦄, Hopf.Unidad v w →
      response (W 0) (Hopf.H v w).1.re (Hopf.H v w).1.im (Hopf.H v w).2 = Complex.normSq v) ∧
    (∃ k : ℝ, ∀ i t, clock (W i) t = Real.exp (k*i) * t) := by
  have inv := at_site law 0
  have h := controls c
  refine ⟨three_laws inv h pos, (transfer inv h pos zero_lt_one).1, ?_, ?_, ?_⟩
  · intro i u
    obtain ⟨_, pred, _⟩ := (classification c).mp law
    rw [total, pred]
    simp [south]
  · apply (born_iff _).mpr
    refine ⟨?_, pairs_of_signal inv (by rw [c.unit]; exact one_ne_zero),
      (on_sphere _ north.property).trans c.pole, (on_sphere _ south.property).trans (sub_self _)⟩
    intro x y z p
    rw [on_sphere _ p]
    exact c.range _
  · obtain ⟨k, e⟩ := exponential law (reference c)
    exact ⟨k, fun i t => (linear_reading law (reference c) i t).trans (by rw [e])⟩

/-- A positive baseline is needed separately wherever the operational
laws are claimed. No conservation between distinct sites follows. -/
theorem site_laws (law : Matches delta W) (c : Standards W) (i : ℝ)
    (pos : 0 < base (W i)) : DimensionModels.Laws (protocol (W i)) := by
  obtain ⟨_, pred, _⟩ := (classification c).mp law
  refine laws_of_slices ?_ ?_ pos
  · intro u
    rw [total, pred]
    simp [south]
  · intro x y e
    have eq (s : ℝ) : clock (W i) s = rate W axis i * s :=
      linear_reading law (reference c) i s
    rw [eq, eq]
    exact mul_lt_mul_of_pos_left e ((reference c).forward i)

/-- Raw detector readings at a remote site use that site's scale.
Normalizing by its own reference contrast gives the same probability. -/
theorem normalized (law : Matches delta W) (c : Standards W) (i : ℝ) (p : PureState) :
    prob (W i) p / clock (W i) 1 = (1+p.val.2.2)/2 := by
  have h : prob (W i) p = clock (W i) 1 * prob (W 0) p :=
    transport law (reference c) i (0,0,0,p)
  rw [h, mul_div_cancel_left₀ _ (c.forward i).ne', prob_eq (at_site law 0) (controls c)]

/-- A witness for every exponent, local slope and site-dependent offset. -/
def witness (B : ℝ → ℝ) (k b : ℝ) : Family :=
  fun i q => B i + Real.exp (k*i) * (q.1 + b*q.2.1 + (1+q.2.2.2.val.2.2)/2)

theorem realization (B : ℝ → ℝ) (k b : ℝ) :
    Standards (witness B k b) ∧ Matches delta (witness B k b) ∧
    Prediction (witness B k b) k b ∧ ∀ i, base (witness B k b i) = B i := by
  have same : witness B k b 0 = device (B 0) b 0 := by
    funext q
    simp [witness, device]
    ring
  have fixed : ∀ i, base (witness B k b i) = B i := by
    intro i
    simp [witness, base, origin, south]
  have time (i : ℝ) : clock (witness B k b i) = (fun t => Real.exp (k*i)*t) := by
    funext t
    rw [clock, fixed]
    simp [witness, origin, south]
  have pred : Prediction (witness B k b) k b := by
    intro i t l u p
    rw [fixed]
    rfl
  have ctl : Controls (witness B k b 0) := by rw [same]; exact device_controls _ _ _
  refine ⟨⟨?_, ctl.unit, ?_, ?_, ctl.levelBound, ctl.floor, ctl.range, ctl.pole⟩,
    of_scaled (law_of_formula (at_origin pred)) (scale_of_prediction pred), pred, fixed⟩
  · intro i
    simpa only [time, mul_one] using Real.exp_pos (k*i)
  · intro i
    rw [time]
    exact ceiling_of_continuous (continuous_const.mul continuous_id)
  · apply ceiling_of_continuous
    simp_rw [time, mul_one]
    exact Real.continuous_exp.comp (continuous_const.mul continuous_id)

end
end UnifiedStudy
