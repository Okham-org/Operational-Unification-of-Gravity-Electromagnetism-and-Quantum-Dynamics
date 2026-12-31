import PhysicalPairs
import FreeStationary

/-!
The draft's effective model, with the twelve matched electromagnetic
sectors, conformal lapse, spatially flat metric and wave number 3.
We keep the same equatorial state, orientation, field normalization and
initial velocity of the reference mode b as in PhysicalPairs. Changing g
changes the initial Maxwell current, which is an output of the law.

The local limits below concern exact signals, without detector noise.
The quantum ratio is dimensionless. The numerical value 3/10 for the
joint test is tied to this preparation and normalization.
-/

noncomputable section
namespace JointDynamics

open GravityFlow (Path b scale u z)
open PhysicalPairs (Trial equator ricci Disagree)
open Set Filter
open scoped Topology

variable {κ m g l ε : ℝ} {γ : Path}

/-- Stationarity for the reduced action, with the separate constraint
and the spatial field identities on the same interval. -/
structure Coupled (κ m g : ℝ) (γ : Path) (ε : ℝ) : Prop where
  solution : FreeBalance.Solution κ m g γ ε
  fields : ∀ P : RelEinstein.X, P 0 ∈ Ioo (-ε) ε → ∀ α : TotalStress.Angles,
    (∀ d σ θ, FreeFields.Laws m g γ P d σ θ ∧ ‖LocalFields.w γ P d σ θ‖ = 1) ∧
    (∀ i, Geometry.einsteinTensor (scale γ) P i = κ * FreeBalance.tensor m g γ α P i) ∧
    (∀ j, Geometry.divergence (scale γ) (FreeBalance.tensor m g γ α) P j = 0) ∧
    scale γ (P 0)^3 * Geometry.scalarCurv (scale γ) P = 12*κ*m*z γ (P 0)
  stationary : ∀ a c : ℝ, uIcc a c ⊆ Ioo (-ε) ε → ∀ Y : ℝ → ActionInterval.Jet,
    (∀ t ∈ uIcc a c, ActionInterval.Kinematic Y t) →
    ActionInterval.fixed (Y a) → ActionInterval.fixed (Y c) →
    HasDerivAt (FreeStationary.trial κ m g γ Y a c) 0 0

theorem coupled (h : Trial κ m g l γ ε) : Coupled κ m g γ ε := by
  refine ⟨h.sol,fun P hp => FreeFields.joint γ P h.sol hp,?_⟩
  intro a c sub Y y ha hc
  exact FreeStationary.stationary (fun t ht => h.sol.flow t (sub ht))
    (fun t ht => h.sol.radius t (sub ht)) y ha hc

/-- Only two dimensionless components of the Bloch vector enter. -/
def ratio (γ : Path) (t : ℝ) := z γ t / (-u γ t)

/-- All quantities are finite readings on the same solution.
The value at zero is irrelevant. -/
def test (γ : Path) (t : ℝ) :=
  ricci γ t * b γ t ^ 3 / ((-u γ t) * z γ t * (scale γ t - 1)^2)

theorem signs (h : Trial κ m g l γ ε) (hm : 0 < m) (hg : 0 < g) (hl : 0 < l) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < b γ t ∧ 0 < -u γ t ∧ 0 < z γ t ∧ 0 < scale γ t - 1 := by
  have H := PhysicalPairs.responses h
  have U : Tendsto (fun t => -u γ t / b γ t) (𝓝[>] 0) (𝓝 (2*m)) := by
    simpa only [PhysicalPairs.readings, neg_div, neg_neg] using H.fst_nhds.neg
  have Z : Tendsto (fun t => z γ t / b γ t) (𝓝[>] 0) (𝓝 (2*g)) := H.snd_nhds.fst_nhds
  have R : Tendsto (fun t => (scale γ t - 1) / b γ t) (𝓝[>] 0) (𝓝 l) :=
    H.snd_nhds.snd_nhds
  have h0 : (0:ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr h.sol.positive,h.sol.positive⟩
  have win : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo (-ε) ε :=
    (show ∀ᶠ t in 𝓝 (0:ℝ), t ∈ Ioo (-ε) ε from isOpen_Ioo.mem_nhds h0).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [win,self_mem_nhdsWithin,U.eventually (lt_mem_nhds (by positivity : 0 < 2*m)),
    Z.eventually (lt_mem_nhds (by positivity : 0 < 2*g)),R.eventually (lt_mem_nhds hl)]
    with t ht ht0 hu hz hr
  have hb : 0 < b γ t := by
    have B := h.clock h0 ht ht0
    rwa [show b γ 0 = 0 by simp [b,h.start,equator]] at B
  exact ⟨hb,(div_pos_iff_of_pos_right hb).mp hu,(div_pos_iff_of_pos_right hb).mp hz,
    (div_pos_iff_of_pos_right hb).mp hr⟩

theorem ratio_limit (h : Trial κ m g l γ ε) (hm : 0 < m) (hg : 0 < g) (hl : 0 < l) :
    Tendsto (ratio γ) (𝓝[>] 0) (𝓝 (g/m)) := by
  have H := PhysicalPairs.responses h
  have U : Tendsto (fun t => -u γ t / b γ t) (𝓝[>] 0) (𝓝 (2*m)) := by
    simpa only [PhysicalPairs.readings, neg_div, neg_neg] using H.fst_nhds.neg
  have Z : Tendsto (fun t => z γ t / b γ t) (𝓝[>] 0) (𝓝 (2*g)) := H.snd_nhds.fst_nhds
  have eq := Z.div U (by positivity)
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at eq
  refine eq.congr' ?_
  filter_upwards [signs h hm hg hl] with t ht
  exact div_div_div_cancel_right₀ ht.1.ne' _ _

theorem joint_limit (h : Trial κ m g l γ ε) (hm : 0 < m) (hg : 0 < g) (hl : 0 < l) :
    Tendsto (test γ) (𝓝[>] 0) (𝓝 (3/10)) := by
  have H := PhysicalPairs.responses h
  have U : Tendsto (fun t => -u γ t / b γ t) (𝓝[>] 0) (𝓝 (2*m)) := by
    simpa only [PhysicalPairs.readings, neg_div, neg_neg] using H.fst_nhds.neg
  have Z : Tendsto (fun t => z γ t / b γ t) (𝓝[>] 0) (𝓝 (2*g)) := H.snd_nhds.fst_nhds
  have R : Tendsto (fun t => (scale γ t - 1) / b γ t) (𝓝[>] 0) (𝓝 l) :=
    H.snd_nhds.snd_nhds
  have eq := (PhysicalPairs.gravity_response h).div ((U.mul Z).mul (R.pow 2)) (by positivity)
  have hc := (PhysicalPairs.admissible κ m g l).mp ⟨γ,ε,h⟩
  have limit : 24*κ*m*g / (2*m*(2*g)*l^2) = 3/10 := by
    field_simp
    rw [hc]
    ring
  rw [limit] at eq
  refine eq.congr' ?_
  filter_upwards [signs h hm hg hl] with t ht
  obtain ⟨h1,h2,h3,h4⟩ := ht
  simp only [Pi.div_apply,test]
  field_simp


/-- The inferred ratio needs no time calibration: arbitrarily nonlinear
sampling is allowed provided the samples tend to the start from the right. -/
theorem resampled (h : Trial κ m g l γ ε) (hm : 0 < m) (hg : 0 < g) (hl : 0 < l)
    {τ : ℝ → ℝ} (right : Tendsto τ (𝓝[>] 0) (𝓝[>] 0)) :
    Tendsto (ratio γ ∘ τ) (𝓝[>] 0) (𝓝 (g/m)) ∧
    Tendsto (test γ ∘ τ) (𝓝[>] 0) (𝓝 (3/10)) :=
  ⟨(ratio_limit h hm hg hl).comp right,(joint_limit h hm hg hl).comp right⟩

/-- A continuum of realizable responses. With m and l fixed, each path
starts at exactly the same state and has the same κ. Only g changes.
Existence is local for each choice, with no common lifetime presumed. -/
theorem every_ratio (hl : 0 < l) (hm : 0 < m) (x : ℝ) (hx : 0 < x) :
    ∃ γ ε, Trial (l^2/20) m (x*m) l γ ε ∧ Coupled (l^2/20) m (x*m) γ ε ∧
      Tendsto (ratio γ) (𝓝[>] 0) (𝓝 x) ∧ Tendsto (test γ) (𝓝[>] 0) (𝓝 (3/10)) ∧
      Tendsto (fun t => ricci γ t / b γ t) (𝓝[>] 0) (𝓝 (6*l^2*m^2*x/5)) := by
  obtain ⟨γ,ε,h⟩ := (PhysicalPairs.admissible (l^2/20) m (x*m) l).mpr (by ring)
  refine ⟨γ,ε,h,coupled h,?_,joint_limit h hm (mul_pos hx hm) hl,?_⟩
  · simpa only [mul_div_cancel_right₀ _ hm.ne'] using ratio_limit h hm (mul_pos hx hm) hl
  · convert PhysicalPairs.gravity_response h using 2
    ring

variable {γ' : Path} {g' ε' : ℝ}

/-- The two raw curvature readings and the two quantum ratios disagree
at the very same matched pair of times for every sufficiently small
positive reading of b. The initial geometric and stress data coincide. -/
theorem distinguish (h : Trial κ m g l γ ε) (h' : Trial κ m g' l γ' ε')
    (hm : 0 < m) (hl : 0 < l) (hg : 0 < g) (hg' : 0 < g') (ne : g ≠ g') :
    γ 0 = γ' 0 ∧
    (∀ P : RelEinstein.X, P 0 = 0 → ∀ α : TotalStress.Angles,
        FreeBalance.tensor m g γ α P = FreeBalance.tensor m g' γ' α P ∧
        Geometry.scalarCurv (scale γ) P = 0 ∧ Geometry.scalarCurv (scale γ') P = 0) ∧
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∃ t ∈ Ioo 0 ε, ∃ s ∈ Ioo 0 ε',
      b γ t = c ∧ b γ' s = c ∧ ratio γ t ≠ ratio γ' s ∧ ricci γ t ≠ ricci γ' s := by
  have hc := (PhysicalPairs.admissible κ m g l).mp ⟨γ,ε,h⟩
  have hk : 0 < κ := by nlinarith [sq_pos_of_pos hl]
  have sep : g/m ≠ g'/m := by
    intro e
    exact ne ((div_left_inj₀ hm.ne').mp e)
  have Q := PhysicalPairs.compare_limits (f := ratio) h h'
    (ratio_limit h hm hg hl) (ratio_limit h' hm hg' hl) sep
  have R := PhysicalPairs.gravity_separate h h'
    (fun e => ne (mul_left_cancel₀ (mul_pos hk hm).ne' e))
  refine ⟨h.start.trans h'.start.symm,
    fun P ht α => ⟨PhysicalPairs.initial_tensor h h' P ht α, PhysicalPairs.flat_trace h P ht,
      PhysicalPairs.flat_trace h' P ht⟩,?_⟩
  unfold Disagree at Q R
  filter_upwards [Q,R] with c q r
  obtain ⟨t,ht,s,hs,bt,bs,d⟩ := q
  obtain ⟨t',ht',s',hs',bt',bs',d'⟩ := r
  have sub (e : ℝ) (he : 0 < e) : Ioo (0:ℝ) e ⊆ Ioo (-e) e :=
    fun _ hu => ⟨(neg_lt_zero.mpr he).trans hu.1,hu.2⟩
  have et := h.clock.injOn (sub ε h.sol.positive ht) (sub ε h.sol.positive ht')
    (bt.trans bt'.symm)
  have es := h'.clock.injOn (sub ε' h'.sol.positive hs) (sub ε' h'.sol.positive hs')
    (bs.trans bs'.symm)
  exact ⟨t,ht,s,hs,bt,bs,d,by rwa [et,es]⟩

end JointDynamics
