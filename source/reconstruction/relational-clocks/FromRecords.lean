import EnergyLoops
import IntervalLink
import ClockRelease
import SmoothEcho
import RadialSurvey
import ClockReadout
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Composition of the results. Each theorem distinguishes observed
inputs, bridge hypotheses and derived quantities. No global trajectory,
Einstein equation or prediction of the link measurements is asserted. -/
noncomputable section
namespace FromRecords
open IntervalLink TransportRates Operational
open scoped ContDiff

variable {I X : Type*} {b : I} {E : I → I → (ℝ → ℝ) → Prop}

/-- Coupling via packet transport. The packet account and the local clocks
are linked by the measured factors, not identified by assumption. -/
theorem network (b : I) (h : RegularEdges E) (conn : Connected (ratios E))
    {a : DimensionModels.Account X} (laws : DimensionModels.Laws a) {K : ℝ}
    (runs : EnergyLoops.Reusable (ratios E) K a) :
    ∃! r : Profile b, Observed E r ∧ ∀ i, DimensionModels.Laws (view r i) := by
  obtain ⟨N,⟨fit,hb⟩,uniq⟩ := EnergyLoops.normalized b laws (positive h) conn runs
  let r : Profile b := ⟨N,fit.1,hb⟩
  refine ⟨r,⟨(observed_iff _ h).mpr ((matches_iff h).mpr fit),view_laws r⟩,?_⟩
  rintro ⟨M,hm,hM⟩ ⟨obs,_⟩
  have e : M = N := uniq M ⟨IntervalLink.fit ((observed_iff _ h).mp obs),hM⟩
  subst M
  rfl

/-- The extra energy test still does not select the data. A complete
set of *possible* responses for every normalized profile passes it. -/
theorem arbitrary_rates (r : Profile b) {K : ℝ} (hK : 0 < K) :
    ∃ E : I → I → (ℝ → ℝ) → Prop, RegularEdges E ∧
      Connected (ratios E) ∧ Observed E r ∧
      EnergyLoops.Reusable (ratios E) K (DimensionModels.exchange ℝ) := by
  let E : I → I → (ℝ → ℝ) → Prop := fun i j f => ∀ t, f t = r.rate j / r.rate i * t
  have reg : RegularEdges E := fun i j f e =>
    (regular_iff f).mpr ⟨_,div_pos (r.pos j) (r.pos i),e⟩
  have mat : Matches E r.rate := ⟨r.pos,fun _ _ _ e => e⟩
  refine ⟨E,reg,?_,(observed_iff _ reg).mpr mat,
    (EnergyLoops.reusable_iff hK (positive reg)).mpr (closed_of_fit (fit mat))⟩
  intro i j
  exact ⟨_, single ⟨fun t => r.rate j / r.rate i * t, fun _ => rfl, rfl⟩⟩

/-- A dimensionless difference potential, with no derivative, distance or
accelerometer interpretation needed. -/
theorem potential {r : Profile b} (h : RegularEdges E) (obs : Observed E r)
    {i j : I} {p : ℝ} (path : Walk (Reversible (ratios E)) i j p) :
    Real.log p = Real.log (r.rate j) - Real.log (r.rate i) := by
  rw [telescope (reversible_fits.mpr (fit ((observed_iff _ h).mp obs))) path,
      Real.log_div (r.pos j).ne' (r.pos i).ne']

/-- The delay at the two endpoints uses the actual increment at i. -/
theorem delay {r : Profile b} (h : RegularEdges E) (obs : Observed E r)
    {i j : I} {p : ℝ} (path : Walk (Reversible (ratios E)) i j p)
    {x y : I → State} (step : coupled r x y) :
    interval (x j) (y j) - interval (x i) (y i) = interval (x i) (y i) * (p-1) := by
  obtain ⟨d,_,rfl⟩ := step
  rw [reading, reading, telescope (reversible_fits.mpr (fit ((observed_iff _ h).mp obs))) path]
  field_simp [(r.pos i).ne']

/-- A chain of separately calibrated comparisons predicts the equal-weight
two-level signal if the paired increments are the arm clock times and all
other proper-time contributions are compensated. -/
theorem fringe {r : Profile b} (h : RegularEdges E) (obs : Observed E r)
    {i j : I} {p : ℝ} (path : Walk (Reversible (ratios E)) i j p)
    {x y : I → State} (step : coupled r x y)
    (e q flux ℏ omega : ℝ) (nz : ℏ ≠ 0) :
    let t := interval (x j) (y j) - interval (x i) (y i)
    (Relational.phase (Relational.arm e t q flux) ℏ +
      Relational.phase (Relational.arm (e+ℏ*omega) t q flux) ℏ)/2 =
    ClockReadout.signal (e/ℏ) omega (q*flux/ℏ) (interval (x i) (y i) * (p-1)) 1 := by
  dsimp only
  rw [delay h obs path step, ClockReadout.manuscript _ _ _ _ _ _ nz]

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Every identified clock profile and a smooth infinitesimal echo
survey give a unique spatial form. With the stated clock rule they
also give a moving interval, and a finite-dimensional release prediction
conditional on the local free-motion law of ClockRelease.release. -/
theorem joint [FiniteDimensional ℝ V] (b : I)
    (h : RegularEdges E) (conn : Connected (Reversible (ratios E)))
    (closed : Closed (Reversible (ratios E)))
    (Q : I → V → ℝ) (smooth : ∀ i, SmoothEcho.Response (Q i))
    (seen : ∀ i v, v ≠ 0 → 0 < Q i v) {C : ℝ → ℝ → ℝ} (law : Kinematics.Rule C) :
    ∃! r : Profile b, Observed E r ∧
      ∀ i, ∃! B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ,
        (∀ v w, B v w = B w v) ∧ (∀ v, B v v = Q i v) ∧
        (∀ t v, Real.sqrt (Q i v) < t →
          (Kinematics.tick C (r.rate i) t (Q i) v)^2 =
            (r.rate i)^2 * (t^2 - B v v)) ∧
        ∀ D : V →ₗ[ℝ] ℝ, ∃! a : V, ∀ w, r.rate i * B a w = -D w := by
  obtain ⟨r,obs,u⟩ := (operational_iff b h conn).mp closed
  refine ⟨r,⟨obs,?_⟩,fun p hp => u p hp.1⟩
  intro i
  let s := SmoothEcho.survey (smooth i) (seen i)
  exact ⟨EchoForm.optical s, ⟨EchoForm.symm s, EchoForm.represents s,
    fun _ _ ht => (Kinematics.interval s law (r.pos i) ht).2,
    ClockRelease.unique_release s (r.pos i)⟩, fun B k => EchoForm.unique s B k.1 k.2.1⟩

/-- Even a complete set of complex stationary fringes at finitely many
sites leaves arbitrary base acceleration and radial tide. All compared
profiles have the same radial coordinate light speeds in RadialSurvey. -/
theorem finite_fringes (S : Finset ℝ) (q : Profile (0:ℝ)) (g K : ℝ) :
    ∃ r : Profile (0:ℝ), ContDiff ℝ ω r.rate ∧
      (∀ i ∈ S, ∀ a omega φ T : ℝ, ∀ p : ℂ,
        ClockReadout.signal a omega φ (ClockReadout.delay T r.rate i) p =
        ClockReadout.signal a omega φ (ClockReadout.delay T q.rate i) p) ∧
      StaticTides.christ (RadialSurvey.atBase r) (some 0) none none = g ∧
      StaticTides.tide (RadialSurvey.atBase r) 0 0 = K := by
  obtain ⟨r,s,e,_,ag,tk⟩ := RadialSurvey.arbitrary S q g K
  refine ⟨r,s,?_,ag,tk⟩
  intro i hi a omega φ T p
  rw [ClockReadout.delay, ClockReadout.delay, r.unit, q.unit,
      (survey_eq (↑S : Set ℝ) r q).mp e i hi]

end FromRecords
