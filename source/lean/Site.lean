import Unified
import Alternative
import Conjugate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Operational sites and the coordinate in which a source is measured

The matching rule refers to the additive instrument label. Assigning that
label to a physical field value is extra information. A change of labels
also changes the expression of the field energy. The operational protocol
here concerns a fixed load. It gives no accounting of reservoir work when
moving between loads.
-/
namespace SiteStudy
noncomputable section
open Real JointStudy UnifiedStudy AlternativeStudy

/-! ## An unconstrained assignment of field values to instrument labels -/

def chart (B : ℝ) : Family := witness (fun _ => B) 1 1
def label (N : ℝ → ℝ) (t : ℝ) := log (N t)
def panel (B : ℝ) (N : ℝ → ℝ) (t : ℝ) := chart B (label N t)

theorem standards (B : ℝ) :
    Standards (chart B) ∧ TransportStudy.Matches delta (chart B) := by
  obtain ⟨cal,law,_⟩ := realization (fun _ => B) 1 1
  exact ⟨cal,law⟩

theorem clock_reading {N : ℝ → ℝ} (pos : ∀ t, 0 < N t) (B t x : ℝ) :
    clock (panel B N t) x = N t * x := by
  simp [panel, chart, label, witness, clock, base, origin, south, exp_log (pos t)]

/-- Every positive profile admits the same calibrated family on the
label line. The assignment need not be injective. This is a realization,
not a prediction of which field values should be assigned to which sites. -/
theorem profile {N : ℝ → ℝ} (pos : ∀ t, 0 < N t) {B : ℝ} (budget : 0 < B) :
    Standards (chart B) ∧ TransportStudy.Matches delta (chart B) ∧
    ∀ t, DimensionModels.Laws (ProtocolStudy.protocol (panel B N t)) ∧
      (ProtocolStudy.protocol (panel B N t)).tick 0 1 ∧
      (∀ u, total (panel B N t) u = B) ∧ (∀ x, clock (panel B N t) x = N t * x) := by
  obtain ⟨cal,law⟩ := standards B
  refine ⟨cal,law,fun t => ⟨?_,?_,?_,clock_reading pos B t⟩⟩
  · apply site_laws law cal (label N t)
    simpa [chart,witness,base,origin,south] using budget
  · change 0 < clock (panel B N t) 1 - clock (panel B N t) 0
    simpa [clock_reading pos] using pos t
  · intro u
    simp [panel,chart,witness,total,south]

/-- At the specified equilibrium the restored energy is positive. -/
theorem restored : value load + load = 39/32 := by
  rw [value_at_load]
  norm_num [load]

/-- The nonexponential law has genuine operational ticks and gives the
correct optimized energy marginal. Its source conjugate to the original
field differs from the load times that same clock reading. -/
theorem operational_counterexample :
    let B := value load + load
    let W := panel B AlternativeStudy.rate
    Standards (chart B) ∧ TransportStudy.Matches delta (chart B) ∧
    (∀ t, DimensionModels.Laws (ProtocolStudy.protocol (W t)) ∧
      (ProtocolStudy.protocol (W t)).tick 0 1 ∧
      (∀ u, total (W t) u = B) ∧ (∀ x, clock (W t) x = AlternativeStudy.rate t * x)) ∧
    (∀ t, action site load ≤ action t load) ∧
    HasDerivAt (fun E => value E + E) (clock (W site) 1) load ∧
    source site load ≠ load * clock (W site) 1 := by
  dsimp only
  have p := profile rate_pos (B := value load + load) (by rw [restored]; norm_num)
  refine ⟨p.1,p.2.1,p.2.2,(unique_global_minimum site).mpr rfl,?_,?_⟩
  · rw [clock_reading rate_pos,mul_one]
    exact total_marginal
  · rw [clock_reading rate_pos,mul_one]
    exact source_values.2.2

/-- Translating the raw field t is a different experiment from translating
its assigned label. The former fails the full matching rule. -/
theorem raw_matching_fails (B : ℝ) :
    ¬ TransportStudy.Matches delta (panel B AlternativeStudy.rate) := by
  intro law
  let W := panel B AlternativeStudy.rate
  have eq : |clock (W 0) (AlternativeStudy.rate site)| = |clock (W site) 1| := by
    rw [show W = panel B AlternativeStudy.rate from rfl, clock_reading rate_pos,
      clock_reading rate_pos, AlternativeStudy.normalized.1, one_mul, mul_one]
  have h := law 0 site (axis (AlternativeStudy.rate site)) (axis 0)
    (axis 1) (axis 0) eq site (axis (AlternativeStudy.rate site)) (axis 0)
    (axis 1) (axis 0) rfl rfl
  change |clock (panel B AlternativeStudy.rate (0+site)) (AlternativeStudy.rate site)| =
    |clock (panel B AlternativeStudy.rate (site+site)) 1| at h
  rw [zero_add, clock_reading rate_pos, clock_reading rate_pos, mul_one,
    abs_of_pos (mul_pos (rate_pos _) (rate_pos _)), abs_of_pos (rate_pos _)] at h
  exact fails_composition.ne h

/-! ## The response after changing to the log-rate coordinate -/

/-- The inverse coordinate is t = sinh s. -/
theorem rate_sinh (s : ℝ) : AlternativeStudy.rate (sinh s) = exp s := by
  rw [AlternativeStudy.rate, ← cosh_sq' s, sqrt_sq (cosh_pos s).le, cosh_add_sinh]

theorem inverse_label (t s : ℝ) :
    sinh (label AlternativeStudy.rate t) = t ∧
    label AlternativeStudy.rate (sinh s) = s := by
  constructor
  · apply rate_increasing.injective
    rw [rate_sinh, label, exp_log (rate_pos t)]
  · rw [label, rate_sinh, log_exp]

def work (t E : ℝ) := E * (AlternativeStudy.rate t - 1)

theorem work_cost : ConjugateStudy.Cost AlternativeStudy.rate work := by
  refine ⟨fun u => zero_mul _, fun u e => ?_⟩
  simpa only [one_mul, work] using!
    (hasDerivAt_id' e).mul_const (AlternativeStudy.rate u - 1)

/-- The Jacobian of the coordinate change multiplies the old source.
The resulting derivative equals the converted energy. -/
theorem conjugate_change (s E : ℝ) :
    HasDerivAt (fun y => work (sinh y) E) (source (sinh s) E * cosh s) s ∧
    source (sinh s) E * cosh s = E * exp s := by
  have h := (ConjugateStudy.active work_cost (rate_derivative (sinh s)).differentiableAt E).comp
    s (hasDerivAt_sinh s)
  refine ⟨h,?_⟩
  rw [source, (rate_derivative _).deriv, rate_sinh, ← cosh_sq' s, sqrt_sq (cosh_pos s).le]
  rw [mul_assoc, div_mul_cancel₀ _ (cosh_pos s).ne']

/-- The same variational problem in the new label has a transformed
field term. The replacement of sinh(s)^2 by s^2 would change the model. -/
theorem transformed (s E : ℝ) :
    action (sinh s) E = (sinh s)^2/2 + E * (exp s - 1) ∧
    HasDerivAt (fun y => action (sinh y) E)
      (sinh s * cosh s + E * exp s) s := by
  constructor
  · rw [action, rate_sinh]
  · have h := (field_derivative (sinh s) E).comp s (hasDerivAt_sinh s)
    rw [add_mul, (conjugate_change s E).2] at h
    exact h

theorem changed_stiffness {s : ℝ} (hs : 0 < s) :
    s^2/2 < (sinh s)^2/2 := by
  have h := Real.self_lt_sinh_iff.mpr hs
  nlinarith

end
end SiteStudy
