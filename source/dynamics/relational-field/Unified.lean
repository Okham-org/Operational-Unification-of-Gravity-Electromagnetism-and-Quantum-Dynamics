import Feedback
import Rotate
import WaveLift
import MatterVariation

/-! Local coupling in a helical spatial sector. The current is evaluated
from the actual state and the Hamiltonian from the actual vector potential.
The field and matter energy densities are in rationalized model units. -/
noncomputable section
namespace Unified
open SourceODE Feedback MaxwellXYZ WaveLift Set
open scoped InnerProductSpace

def fromState (w : Qubit.E) : V := fun i =>
  -e i * Qubit.j1 w - f i * Qubit.j2 w
def fromField (r : V) := Qubit.H (dot r e) (dot r f)

theorem project (r s : ℝ) :
    fromField (fun i => e i*r + f i*s) = Qubit.H r s := by
  have he : dot (fun i => e i*r + f i*s) e = r := by norm_num [dot,e,f]; ring
  have hf : dot (fun i => e i*r + f i*s) f = s := by norm_num [dot,e,f]; ring
  rw [fromField,he,hf]

theorem circular_source (t x y z : ℝ) :
    fromState ((Qubit.p (space x y z)).pos t) = J t x y z := by
  funext i
  have h := Qubit.source1_eq (space x y z) t
  have k := Qubit.source2_eq (space x y z) t
  unfold Qubit.source1 at h
  unfold Qubit.source2 at k
  rw [fromState,h,k]
  unfold J A θ
  ring

theorem circular_evolution (t x y z : ℝ) :
    Complex.I • (Qubit.p (space x y z)).vel t =
      fromField (A t x y z) ((Qubit.p (space x y z)).pos t) := by
  unfold A
  rw [project]
  exact Qubit.evolves _ _

variable (g : Path)
def potential := pack (a g) (b g)
def electricField := pack (-(p g)) (-(q g))
def magneticField := curl (potential g)
def state (x y z t : ℝ) := Rotate.rot (space x y z) (ψ g t)
def currentField : Field := fun t x y z => fromState (state g x y z t)
def stateEnergy (x y z t : ℝ) :=
  (⟪state g x y z t, fromField (potential g t x y z) (state g x y z t)⟫_ℂ).re
def fieldEnergy (x y z t : ℝ) :=
  (dot (electricField g t x y z) (electricField g t x y z) +
   dot (magneticField g t x y z) (magneticField g t x y z))/2
def sourceSq (x y z t : ℝ) :=
  dot (currentField g t x y z) (currentField g t x y z)

theorem current_eq : currentField g =
    pack (fun t => -7*u g t) (fun t => -7*v g t) := by
  funext t x y z i
  simp only [currentField,fromState,state,Rotate.j1_rot,Rotate.j2_rot,spatial,u,v]
  unfold Qubit.j1 Qubit.j2
  ring

variable (x y z : ℝ)

theorem state_energy_eq : stateEnergy g x y z = matter g := by
  funext t
  unfold stateEnergy state potential pack plane profile
  rw [project,← Rotate.intertwine,Rotate.inner_rot]
  change MatterVariation.energy (a g t) (b g t) (ψ g t) = _
  rw [MatterVariation.affine]
  unfold MatterVariation.free Qubit.j1 Qubit.j2 matter SourceODE.z u v
  ring

theorem field_energy_eq : fieldEnergy g x y z = light g := by
  funext t
  exact WaveLift.field_energy _ _ _ _ _ _ _ _

theorem source_sq_eq : sourceSq g x y z = intensity g := by
  funext t
  unfold sourceSq
  rw [current_eq]
  exact WaveLift.source_size _ _ _ _ _ _

def Solves (t : ℝ) : Prop :=
  -(dT (potential g) t x y z) = electricField g t x y z ∧
  MaxwellXYZ.div (electricField g) t x y z = 0 ∧
  MaxwellXYZ.div (magneticField g) t x y z = 0 ∧
  curl (electricField g) t x y z + dT (magneticField g) t x y z = 0 ∧
  curl (magneticField g) t x y z - dT (electricField g) t x y z = currentField g t x y z ∧
  MaxwellXYZ.div (currentField g) t x y z = 0 ∧
  DifferentiableAt ℝ (state g x y z) t ∧
  Complex.I • deriv (state g x y z) t =
    fromField (potential g t x y z) (state g x y z t)

theorem lift (t : ℝ) (h : Flow g t) : Solves g x y z t := by
  have hm := WaveLift.maxwell (a g) (b g) (p g) (q g) (u g) (v g) t x y z h.da h.db h.dp h.dq
  have hr := Rotate.local_evolution (space x y z) t (a g t) (b g t)
    (ψ g) (vel g t) h.ds (schrodinger g t)
  unfold Solves
  rw [current_eq]
  refine ⟨WaveLift.electric _ _ _ _ _ _ _ _ h.da h.db,
    hm.1,hm.2.1,hm.2.2.1,hm.2.2.2.1,hm.2.2.2.2,?_,?_⟩
  · exact (((Rotate.rot (space x y z)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h.ds).differentiableAt
  · unfold potential pack plane profile
    rw [project]
    exact hr

theorem transfer (t : ℝ) (h : Flow g t) :
    HasDerivAt (fieldEnergy g x y z) (-power g t) t ∧
    HasDerivAt (stateEnergy g x y z) (power g t) t ∧
    dot (electricField g t x y z) (currentField g t x y z) = power g t := by
  rw [field_energy_eq,state_energy_eq,current_eq]
  exact ⟨light_rate g t h,matter_rate g t h,WaveLift.power _ _ _ _ _ _ _ _⟩

/-- All conclusions hold on the SAME open interval and for all spatial points. -/
theorem live_source :
    ∃ (γ : Path) (ε : ℝ), 0 < ε ∧ γ 0 = start ∧
      ∀ t ∈ Ioo (-ε) ε, ∀ X Y Z : ℝ,
      Solves γ X Y Z t ∧ ‖state γ X Y Z t‖ = 1 ∧
      0 < deriv (sourceSq γ X Y Z) t ∧
      0 < deriv (SourceODE.z γ) t ∧
      0 < dot (electricField γ t X Y Z) (currentField γ t X Y Z) ∧
      deriv (fieldEnergy γ X Y Z) t < 0 ∧ 0 < deriv (stateEnergy γ X Y Z) t ∧
      fieldEnergy γ X Y Z t + stateEnergy γ X Y Z t = 111/25 := by
  obtain ⟨γ,δ,pos,hi,flow⟩ := local_flow start
  obtain ⟨ε,hε,win⟩ := window γ hi pos flow
  refine ⟨γ,ε,hε,hi,?_⟩
  intro t ht X Y Z
  obtain ⟨h,hp,hg,hz,hn,he⟩ := win t ht
  obtain ⟨hf,hs,hw⟩ := transfer γ X Y Z t h
  rw [source_sq_eq,(intensity_rate γ t h).deriv,(rotation γ t h).2.2.deriv,
    hf.deriv,hs.deriv,hw,field_energy_eq,state_energy_eq]
  exact ⟨lift γ X Y Z t h,(Rotate.norm_rot _ _).trans hn,hg,hz,hp,neg_lt_zero.mpr hp,hp,he⟩

end Unified
