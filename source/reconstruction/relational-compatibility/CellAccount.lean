import PhysicalPairs
import Modelos
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
A pressure-work account on actual local solutions of the equatorial
preparation. The additional reserve is a work ledger. Its integration
constant is freely chosen. No gravitational energy density, autonomous
reservoir dynamics or global energy of the spacetime is asserted.
-/
noncomputable section
namespace CellAccount
open PhysicalPairs DimensionModels Set Filter
open GravityFlow (Path scale speed b)
open FreeBalance (pressure)
open scoped Topology

variable {κ m g l ε R t s : ℝ} {γ : Path}

def volume (γ : Path) (t : ℝ) := scale γ t ^ 3
def properPressure (m g : ℝ) (γ : Path) (t : ℝ) := pressure m g γ t / scale γ t ^ 4
def power (m g : ℝ) (γ : Path) (t : ℝ) :=
  3 * speed γ t * pressure m g γ t / scale γ t ^ 2

def reserve (m g : ℝ) (γ : Path) (R t : ℝ) :=
  R + ∫ s in (0:ℝ)..t, power m g γ s

theorem origin (h : Trial κ m g l γ ε) : (0:ℝ) ∈ Ioo (-ε) ε :=
  ⟨neg_lt_zero.mpr h.sol.positive,h.sol.positive⟩

theorem pressure_work (h : Trial κ m g l γ ε) (ht : t ∈ Ioo (-ε) ε) :
    power m g γ t = properPressure m g γ t * deriv (volume γ) t := by
  have hr := h.sol.radius t ht
  unfold volume properPressure power
  rw [((h.sol.flow t ht).dr.fun_pow 3).deriv]
  norm_num
  field_simp

theorem continuous_power (h : Trial κ m g l γ ε) (ht : t ∈ Ioo (-ε) ε) :
    ContinuousAt (power m g γ) t := by
  have f := h.sol.flow t ht
  have d := FreeCoefficients.rotation γ t f
  have pc : ContinuousAt (pressure m g γ) t :=
    continuousAt_const.mul ((FreeBalance.light_rate γ t f).continuousAt.add
      (continuousAt_const.mul ((f.da.continuousAt.mul d.1.continuousAt).add
        (f.db.continuousAt.mul d.2.1.continuousAt))))
  exact ((continuousAt_const.mul f.dl.continuousAt).mul pc).div
    (f.dr.continuousAt.pow 2) (pow_ne_zero 2 (h.sol.radius t ht).ne')

theorem loss (h : Trial κ m g l γ ε) (ht : t ∈ Ioo (-ε) ε) :
    HasDerivAt (cellEnergy m g γ) (-power m g γ t) t := by
  simpa only [power,neg_mul,neg_div] using cell_rate (h.sol.flow _ ht) (h.sol.radius _ ht)

theorem accumulated (h : Trial κ m g l γ ε)
    (hs : s ∈ Ioo (-ε) ε) (ht : t ∈ Ioo (-ε) ε) :
    (∫ x in s..t, power m g γ x) = cellEnergy m g γ s - cellEnergy m g γ t := by
  have sub : uIcc s t ⊆ Ioo (-ε) ε := ordConnected_Ioo.uIcc_subset hs ht
  have c : ContinuousOn (power m g γ) (uIcc s t) :=
    fun x hx => (continuous_power h (sub hx)).continuousWithinAt
  have d (x : ℝ) (hx : x ∈ uIcc s t) :
      HasDerivAt (fun y => -cellEnergy m g γ y) (power m g γ x) x := by
    simpa only [neg_neg] using (loss h (sub hx)).fun_neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d c.intervalIntegrable]
  ring

theorem conservation (h : Trial κ m g l γ ε) (ht : t ∈ Ioo (-ε) ε) (R : ℝ) :
    cellEnergy m g γ t + reserve m g γ R t = 60 + R := by
  rw [reserve,accumulated h (origin h) ht,(initial_cell h).1]
  ring

theorem reserve_rate (h : Trial κ m g l γ ε) (ht : t ∈ Ioo (-ε) ε) (R : ℝ) :
    HasDerivAt (reserve m g γ R) (power m g γ t) t := by
  have d := (loss h ht).const_sub (60 + R)
  rw [neg_neg] at d
  apply d.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
  exact eq_sub_of_add_eq' (conservation h hx R)

theorem initial_work (h : Trial κ m g l γ ε) :
    power m g γ 0 = 60*l := by
  have e := (loss h (origin h)).unique (initial_cell h).2
  linarith

/-- Work fixes the reserve up to its calibration at the starting event. -/
theorem uniqueness (h : Trial κ m g l γ ε) {W : ℝ → ℝ} (init : W 0 = R)
    (dw : ∀ t ∈ Ioo (-ε) ε, HasDerivAt W (power m g γ t) t)
    (ht : t ∈ Ioo (-ε) ε) : W t = reserve m g γ R t := by
  have sub : uIcc 0 t ⊆ Ioo (-ε) ε := ordConnected_Ioo.uIcc_subset (origin h) ht
  have c : ContinuousOn (power m g γ) (uIcc 0 t) :=
    fun x hx => (continuous_power h (sub hx)).continuousWithinAt
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => dw x (sub hx))
    c.intervalIntegrable
  rw [reserve,eq,init]
  ring

def account (m g : ℝ) (γ : Path) (R δ : ℝ) : Account (Ioo (-δ) δ) where
  step x y := x.val ≤ y.val
  source x := cellEnergy m g γ x.val
  observer x := reserve m g γ R x.val
  energy x := cellEnergy m g γ x.val + reserve m g γ R x.val
  memory x := b γ x.val
  detected x y := x.val < y.val
  tick x y := x.val < y.val

def Window (m g : ℝ) (γ : Path) (R ε δ : ℝ) : Prop :=
  0 < δ ∧ Ioo (-δ) δ ⊆ Ioo (-ε) ε ∧
  ∀ t ∈ Ioo (-δ) δ, 0 < cellEnergy m g γ t ∧ 0 < reserve m g γ R t ∧
    (0 < power m g γ 0 → 0 < power m g γ t)

variable {δ : ℝ}

theorem window (h : Trial κ m g l γ ε) (hr : 0 < R) :
    ∃ δ, Window m g γ R ε δ := by
  have z := origin h
  have p : 0 < cellEnergy m g γ 0 := by rw [(initial_cell h).1]; norm_num
  have r : 0 < reserve m g γ R 0 := by simpa [reserve]
  have work : ∀ᶠ t in 𝓝 (0:ℝ), 0 < power m g γ 0 → 0 < power m g γ t := by
    by_cases active : 0 < power m g γ 0
    · exact ((continuous_power h z).eventually (lt_mem_nhds active)).mono
        (fun _ hx _ => hx)
    · exact Eventually.of_forall (fun _ hp => (active hp).elim)
  have region : ∀ᶠ t in 𝓝 (0:ℝ), t ∈ Ioo (-ε) ε ∧ 0 < cellEnergy m g γ t ∧
      0 < reserve m g γ R t ∧ (0 < power m g γ 0 → 0 < power m g γ t) :=
    (show ∀ᶠ t in 𝓝 (0:ℝ), t ∈ Ioo (-ε) ε from isOpen_Ioo.mem_nhds z).and
      (((loss h z).continuousAt.eventually (lt_mem_nhds p)).and
      (((reserve_rate h z R).continuousAt.eventually (lt_mem_nhds r)).and work))
  obtain ⟨d,hd,sub⟩ := Metric.mem_nhds_iff.mp region
  have all : Ioo (-d) d ⊆ Metric.ball (0:ℝ) d := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq,sub_zero,abs_lt]
    exact hx
  exact ⟨d,hd,fun _ ht => (sub (all ht)).1,fun _ ht => (sub (all ht)).2⟩

theorem tick_iff (h : Trial κ m g l γ ε) (win : Window m g γ R ε δ)
    (x y : Ioo (-δ) δ) : (account m g γ R δ).tick x y ↔
      (account m g γ R δ).memory x < (account m g γ R δ).memory y :=
  (h.clock.lt_iff_lt (win.2.1 x.property) (win.2.1 y.property)).symm

theorem laws (h : Trial κ m g l γ ε) (win : Window m g γ R ε δ) :
    Laws (account m g γ R δ) := by
  have total (x : Ioo (-δ) δ) : (account m g γ R δ).energy x = 60 + R :=
    conservation h (win.2.1 x.property) R
  constructor
  · intro x y step
    exact ⟨le_of_lt (show x.val < y.val from step),(total x).trans (total y).symm,
      ((tick_iff h win x y).mp step).ne⟩
  · intro x
    have e := win.2.2 x.val x.property
    exact add_pos e.1 e.2.1
  · intro x
    have e := win.2.2 x.val x.property
    exact ⟨e.1.le,e.2.1.le,rfl⟩
  · intro x y _
    exact (total x).trans (total y).symm
  · exact fun _ _ ht => ht


/-- In a trial starting with positive expansion, every increasing
reading in the chosen window registers strictly positive transfer. -/
theorem transfer (h : Trial κ m g l γ ε) (win : Window m g γ R ε δ)
    (expand : 0 < l) :
    StrictMonoOn (reserve m g γ R) (Ioo (-δ) δ) ∧
    StrictAntiOn (cellEnergy m g γ) (Ioo (-δ) δ) := by
  have pos : 0 < power m g γ 0 := by
    rw [initial_work h]
    exact mul_pos (by norm_num) expand
  have inc : StrictMonoOn (reserve m g γ R) (Ioo (-δ) δ) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun x hx => (reserve_rate h (win.2.1 hx) R).continuousAt.continuousWithinAt) ?_
    intro x hx
    have xi := interior_subset hx
    rw [(reserve_rate h (win.2.1 xi) R).deriv]
    exact (win.2.2 x xi).2.2 pos
  refine ⟨inc,?_⟩
  intro x hx y hy lt
  linarith [inc hx hy lt,conservation h (win.2.1 hx) R,conservation h (win.2.1 hy) R]

/-- Every sufficiently small positive field-clock reading is attained
inside this same window. The reserve gain equals the measured cell loss. -/
theorem visible (h : Trial κ m g l γ ε) (win : Window m g γ R ε δ)
    (expand : 0 < l) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∃ t ∈ Ioo 0 δ,
      b γ t = c ∧ 0 < reserve m g γ R t - R ∧
      reserve m g γ R t - R = 60 - cellEnergy m g γ t := by
  have zero : (0:ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr win.1,win.1⟩
  have near : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo (-δ) δ :=
    (show ∀ᶠ t in 𝓝 (0:ℝ), t ∈ Ioo (-δ) δ from isOpen_Ioo.mem_nhds zero).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [reaches h near] with c hc
  obtain ⟨t,ht,eq,hw⟩ := hc
  have growth := (transfer h win expand).1 zero hw ht.1
  rw [show reserve m g γ R 0 = R by simp [reserve]] at growth
  exact ⟨t,⟨ht.1,hw.2⟩,eq,sub_pos.mpr growth,by linarith [conservation h (win.2.1 hw) R]⟩

/-- Measured initial transfer per unit of the endogenous field clock. -/
theorem response (h : Trial κ m g l γ ε) (R : ℝ) :
    Tendsto (fun t => (reserve m g γ R t - R) / b γ t) (𝓝[>] 0) (𝓝 (60*l)) := by
  have rate := reserve_rate h (origin h) R
  rw [initial_work h] at rate
  have db : HasDerivAt (b γ) 1 0 := by
    simpa only [GravityFlow.q,h.start,equator] using (h.sol.flow _ (origin h)).db
  have zero : b γ 0 = 0 := by simp [b,h.start,equator]
  have result := PhysicalPairs.ratio rate db zero
  rw [show reserve m g γ R 0 = R by simp [reserve]] at result
  exact result

/-- Adding the local work account imposes no extra restriction on m
or g. Existence for this family retains exactly the initial constraint. -/
theorem admissible (κ m g l : ℝ) (hr : 0 < R) :
    (∃ γ ε δ, Trial κ m g l γ ε ∧ Window m g γ R ε δ ∧ Laws (account m g γ R δ)) ↔
      l^2 = 20*κ := by
  constructor
  · rintro ⟨γ,ε,_,h,_⟩
    exact (PhysicalPairs.admissible κ m g l).mp ⟨γ,ε,h⟩
  · intro eq
    obtain ⟨γ,ε,h⟩ := (PhysicalPairs.admissible κ m g l).mpr eq
    obtain ⟨δ,w⟩ := window h hr
    exact ⟨γ,ε,δ,h,w,laws h w⟩

end CellAccount
