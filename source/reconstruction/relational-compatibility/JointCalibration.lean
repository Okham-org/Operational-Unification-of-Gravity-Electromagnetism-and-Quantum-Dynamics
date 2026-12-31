import CellAccount
import JointDynamics

/-!
One local solution carries both the three operational clauses and the
joint variational and field equations. The only extra energy store in
the account is the measured integral of pressure work with positive
initial reserve. It does not feed back as another matter species.
All inversions are for the fixed, oriented and normalized equatorial
preparation, expanding branch, positive mass parameter and coupling.
-/
noncomputable section
namespace JointCalibration
open Filter Set
open GravityFlow (Path b)
open PhysicalPairs (Trial ricci)
open JointDynamics (Coupled ratio test)
open CellAccount (account reserve Window)
open scoped Topology

structure Model (κ m g l R : ℝ) (γ : Path) (ε δ : ℝ) : Prop where
  trial : Trial κ m g l γ ε
  fields : Coupled κ m g γ ε
  work : Window m g γ R ε δ
  postulates : DimensionModels.Laws (account m g γ R δ)

def readings (m g R : ℝ) (γ : Path) (x y w : ℝ) : Prop :=
  Tendsto (ratio γ) (𝓝[>] 0) (𝓝 x) ∧
  Tendsto (fun t => ricci γ t / b γ t) (𝓝[>] 0) (𝓝 y) ∧
  Tendsto (fun t => (reserve m g γ R t - R) / b γ t) (𝓝[>] 0) (𝓝 w)

variable {κ m g l R ε δ x y w : ℝ} {γ : Path}

theorem extend (a : Trial κ m g l γ ε) (hr : 0 < R) :
    ∃ d, Model κ m g l R γ ε d := by
  obtain ⟨d,h⟩ := CellAccount.window a hr
  exact ⟨d, a, JointDynamics.coupled a, h, CellAccount.laws a h⟩

theorem predict (a : Model κ m g l R γ ε δ) (hm : 0 < m) (hg : 0 < g) (hl : 0 < l) :
    readings m g R γ (g/m) (24*κ*m*g) (60*l) ∧
    Tendsto (test γ) (𝓝[>] 0) (𝓝 (3/10)) := by
  refine ⟨⟨JointDynamics.ratio_limit a.trial hm hg hl, ?_, CellAccount.response a.trial R⟩,
    JointDynamics.joint_limit a.trial hm hg hl⟩
  convert PhysicalPairs.gravity_response a.trial using 2

/-- Two ratios set the gravitational combination. The work channel
separates the factors. No time reparametrization is fitted. -/
theorem inverse (a : Model κ m g l R γ ε δ) (hm : 0 < m) (hg : 0 < g) (hl : 0 < l)
    (obs : readings m g R γ x y w) :
    κ*m^2 = y / (24*x) ∧ κ = w^2/72000 ∧ m^2 = 3000*y/(x*w^2) ∧ g = x*m := by
  obtain ⟨⟨u,v,k⟩,_⟩ := predict a hm hg hl
  obtain ⟨x₀,y₀,w₀⟩ := obs
  have ex := tendsto_nhds_unique x₀ u
  have ey := tendsto_nhds_unique y₀ v
  have ew := tendsto_nhds_unique w₀ k
  have h := (PhysicalPairs.admissible κ m g l).mp ⟨γ,ε,a.trial⟩
  have ek : κ = l^2/20 := by linarith
  rw [ex,ey,ew,ek]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

/-- The nonzero observed quantities belong to the same history on
which the three operational clauses and the local field laws hold. -/
theorem realize (hl : 0 < l) (hm : 0 < m) (hr : 0 < R) (hx : 0 < x) :
    ∃ γ ε δ, Model (l^2/20) m (x*m) l R γ ε δ ∧
      readings m (x*m) R γ x (6*l^2*m^2*x/5) (60*l) ∧
      Tendsto (test γ) (𝓝[>] 0) (𝓝 (3/10)) ∧
      ∀ᶠ c in 𝓝[>] (0:ℝ), ∃ t ∈ Ioo 0 δ,
        b γ t = c ∧ 0 < reserve m (x*m) γ R t - R ∧
        reserve m (x*m) γ R t - R = 60 - PhysicalPairs.cellEnergy m (x*m) γ t := by
  obtain ⟨γ,ε,h,_,v,i,y⟩ := JointDynamics.every_ratio hl hm x hx
  obtain ⟨δ,f⟩ := extend h hr
  exact ⟨γ,ε,δ,f,⟨v,y,CellAccount.response h R⟩,i,CellAccount.visible h f.work hl⟩

/-- A fixed normalized initial state, matter splitting, gravitational
coupling and work calibration still leave every positive quantum ratio. -/
theorem no_unique_ratio (hl : 0 < l) (hm : 0 < m) (hr : 0 < R) :
    ¬ ∃ x : ℝ, ∀ g γ ε δ, 0 < g → Model (l^2/20) m g l R γ ε δ →
      Tendsto (ratio γ) (𝓝[>] 0) (𝓝 x) := by
  rintro ⟨x, fixed⟩
  obtain ⟨γ,ε,δ,a,⟨u,_⟩,_⟩ := realize hl hm hr one_pos
  obtain ⟨γ',ε',δ',a',⟨u',_⟩,_⟩ := realize hl hm hr two_pos
  have e := tendsto_nhds_unique (fixed _ _ _ _ (mul_pos one_pos hm) a) u
  have e' := tendsto_nhds_unique (fixed _ _ _ _ (mul_pos two_pos hm) a') u'
  linarith

end JointCalibration
