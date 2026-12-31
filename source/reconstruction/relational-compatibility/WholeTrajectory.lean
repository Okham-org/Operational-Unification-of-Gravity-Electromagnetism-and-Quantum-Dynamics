import JointCalibration

/-!
The initial responses are measured using b, with b'(0) = 1.
No curvature reading enters either calibration. At a later event
z and the scale are still required. The result does not divide by z.
-/
noncomputable section
namespace WholeTrajectory

open Filter Set
open GravityFlow (Path b scale u z)
open JointCalibration (Model)
open CellAccount (reserve)
open scoped Topology

variable {κ m g l R ε δ A L W : ℝ} {γ : Path}

def slopes (m g R : ℝ) (γ : Path) (A L W : ℝ) : Prop :=
  Tendsto (fun t => u γ t / b γ t) (𝓝[>] 0) (𝓝 A) ∧
  Tendsto (fun t => (scale γ t - 1) / b γ t) (𝓝[>] 0) (𝓝 L) ∧
  Tendsto (fun t => (reserve m g γ R t - R) / b γ t) (𝓝[>] 0) (𝓝 W)

theorem initial (a : Model κ m g l R γ ε δ) :
    slopes m g R γ (-(2*m)) l (60*l) := by
  have H := PhysicalPairs.responses a.trial
  exact ⟨H.fst_nhds,H.snd_nhds.snd_nhds,CellAccount.response a.trial R⟩

theorem calibration (a : Model κ m g l R γ ε δ) (o : slopes m g R γ A L W) :
    m = -A/2 ∧ κ = L^2/20 ∧ W = 60*L := by
  obtain ⟨hu,hl,hw⟩ := initial a
  obtain ⟨hu',hl',hw'⟩ := o
  have e := (PhysicalPairs.admissible κ m g l).mp ⟨γ,ε,a.trial⟩
  rw [tendsto_nhds_unique hu' hu,tendsto_nhds_unique hl' hl,tendsto_nhds_unique hw' hw]
  exact ⟨by ring,by linarith,rfl⟩

/-- Predictions for the Ricci scalar at every point of the local spacetime.
The pressure-work and expansion calibrations are dependent. -/
theorem predict (a : Model κ m g l R γ ε δ) (o : slopes m g R γ A L W)
    (P : RelEinstein.X) (hp : P 0 ∈ Ioo (-ε) ε) :
    scale γ (P 0)^3 * Geometry.scalarCurv (scale γ) P = -(3/10)*A*L^2*z γ (P 0) ∧
    scale γ (P 0)^3 * Geometry.scalarCurv (scale γ) P = -A*W^2*z γ (P 0)/12000 := by
  have tr := (a.fields.fields P hp (fun _ _ => 0)).2.2.2
  obtain ⟨em,ek,ew⟩ := calibration a o
  rw [tr,em,ek,ew]
  constructor <;> ring

end WholeTrajectory
