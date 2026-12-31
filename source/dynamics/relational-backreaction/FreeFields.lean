import FreeBalance

/-! Spatially resolved fields for arbitrary real m and g. The factors
g/7 convert the normalization of the existing helical mode interface.
There is no division by a model parameter, even in the decoupled case. -/
noncomputable section
namespace FreeFields
open GravityFlow (Path a b p q u v z ψ scale)
open FreeCoefficients (ham vel Flow)
open LocalFields (potential electric magnetic x y w F)
open Sectors (frame)
open DynamicMaxwell (vol flux scaled)
open scoped InnerProductSpace

theorem ham_split (m g r x y : ℝ) (s : Qubit.E) :
    ham m g r x y s = (m*r - g/7*2) • Qubit.Z s + (g/7) • Qubit.H x y s := by
  rw [Qubit.H_apply,smul_add,smul_smul,smul_smul,← add_assoc,← add_smul,sub_add_cancel,
    show g / 7 * 7 = g by ring]
  rfl

theorem rotate (θ m g r x y : ℝ) (s : Qubit.E) :
    Rotate.rot θ (ham m g r x y s) =
      ham m g r (x * Real.cos θ + y * Real.sin θ) (y * Real.cos θ - x * Real.sin θ)
        (Rotate.rot θ s) := by
  have move (d : ℝ) (c : Qubit.E) : Rotate.rot θ (d • c) = d • Rotate.rot θ c :=
    map_smul ((Rotate.rot θ).restrictScalars ℝ) d c
  rw [ham_split,ham_split,map_add,move,move,Rotate.intertwine,SectorQuantum.z_rot]

def modal (g : ℝ) (f : ℝ → ℝ) (t : ℝ) := g/7 * f t

def current (g : ℝ) (γ : Path) (d : Fin 3) (σ : Bool) (θ : ℝ) : MaxwellXYZ.Field :=
  fun t X Y Z =>
    let s := SectorQuantum.state d σ θ (ψ γ) X Y Z t
    frame d (-g * (⟪s,Qubit.X s⟫_ℂ).re) (-g * (⟪s,Qubit.Y s⟫_ℂ).re)

theorem source (g : ℝ) (γ : Path) (d : Fin 3) (σ : Bool) (θ : ℝ) :
    Sectors.J d σ θ (modal g (u γ)) (modal g (v γ)) = current g γ d σ θ := by
  funext t X Y Z
  have h1 := Rotate.j1_rot (Sectors.phase d σ θ X Y Z) (ψ γ t)
  have h2 := Rotate.j2_rot (Sectors.phase d σ θ X Y Z) (ψ γ t)
  simp only [Qubit.j1,Qubit.j2,Sectors.phase] at h1 h2
  simp only [current,SectorQuantum.state,Sectors.J,Sectors.pack,Sectors.U,Sectors.W,
    Sectors.phase,modal,u,v]
  congr 1
  · linear_combination g / 7 * h1
  · linear_combination g / 7 * h2

theorem evolution (γ : Path) (P : RelEinstein.X) {κ m g : ℝ} (h : Flow κ m g γ (P 0))
    (d : Fin 3) (σ : Bool) (θ : ℝ) :
    HasDerivAt (SectorQuantum.state d σ θ (ψ γ) (P 1) (P 2) (P 3))
      ((-Complex.I) • ham m g (scale γ (P 0)) (x γ P d σ θ) (y γ P d σ θ)
        (w γ P d σ θ)) (P 0) := by
  have hd := FreeBalance.velocity m g γ P d σ θ h
  rw [FreeBalance.tangent,vel,map_smul,rotate] at hd
  simp only [x,y,potential,Sectors.A,Sectors.pack,Sectors.fst_frame,Sectors.snd_frame]
  exact hd

structure Laws (m g : ℝ) (γ : Path) (P : RelEinstein.X) (d : Fin 3) (σ : Bool) (θ : ℝ) : Prop where
  current_eq : Sectors.J d σ θ (modal g (u γ)) (modal g (v γ)) = current g γ d σ θ
  state_eq : HasDerivAt (SectorQuantum.state d σ θ (ψ γ) (P 1) (P 2) (P 3))
    ((-Complex.I) • ham m g (scale γ (P 0)) (x γ P d σ θ) (y γ P d σ θ)
      (w γ P d σ θ)) (P 0)
  norm_eq : ‖w γ P d σ θ‖ = ‖ψ γ (P 0)‖
  energy_eq : (⟪w γ P d σ θ, ham m g (scale γ (P 0)) (x γ P d σ θ) (y γ P d σ θ)
    (w γ P d σ θ)⟫_ℂ).re = FreeBalance.matter m g γ (P 0)
  electric_eq : -(MaxwellXYZ.dT (potential γ d σ θ) (P 0) (P 1) (P 2) (P 3)) =
    electric γ d σ θ (P 0) (P 1) (P 2) (P 3)
  magnetic_eq : MaxwellXYZ.curl (potential γ d σ θ) = magnetic γ d σ θ
  gauge : MaxwellXYZ.div (potential γ d σ θ) (P 0) (P 1) (P 2) (P 3) = 0
  inhomogeneous : ∀ i, flux (scale γ) (fun Q => F γ Q d σ θ) P i =
    vol (scale γ) P * scaled (scale γ) (current g γ d σ θ) P i
  homogeneous : ∀ i, flux (scale γ)
    (CurvedMaxwell.form (magnetic γ d σ θ) (-(electric γ d σ θ))) P i = 0
  charge : (∑ i : Radiation.I, Radiation.d i
    (fun Q => vol (scale γ) Q * scaled (scale γ) (current g γ d σ θ) Q i) P) = 0

theorem live (γ : Path) (P : RelEinstein.X) {κ m g : ℝ} (h : Flow κ m g γ (P 0))
    (hr : 0 < scale γ (P 0)) (d : Fin 3) (σ : Bool) (θ : ℝ) : Laws m g γ P d σ θ := by
  have rescale (f : ℝ → ℝ) : 7 * modal g f (P 0) = g * f (P 0) := by unfold modal; ring
  have hm := Sectors.maxwell d σ θ (a γ) (b γ) (p γ) (q γ) (modal g (u γ)) (modal g (v γ))
    (P 0) (P 1) (P 2) (P 3) h.da h.db (by rw [rescale]; exact h.dp) (by rw [rescale]; exact h.dq)
  rw [source] at hm
  obtain ⟨amp,far,charge⟩ := DynamicMaxwell.wave (scale γ) P hr h.dr.continuousAt
    (electric γ d σ θ) (magnetic γ d σ θ) (current g γ d σ θ) hm
  exact ⟨source g γ d σ θ,evolution γ P h d σ θ,Rotate.norm_rot _ _,
    FreeBalance.expected m g γ P d σ θ,
    Sectors.electric d σ θ (a γ) (b γ) (p γ) (q γ) (P 0) (P 1) (P 2) (P 3) h.da h.db,
    Sectors.magnetic d σ θ (a γ) (b γ),
    Sectors.divergence d σ θ (a γ) (b γ) (P 0) (P 1) (P 2) (P 3),amp,far,charge⟩

theorem joint (γ : Path) (P : RelEinstein.X) {κ m g ε : ℝ}
    (s : FreeBalance.Solution κ m g γ ε) (ht : P 0 ∈ Set.Ioo (-ε) ε) (α : TotalStress.Angles) :
    (∀ d σ θ, Laws m g γ P d σ θ ∧ ‖w γ P d σ θ‖ = 1) ∧
    (∀ i, Geometry.einsteinTensor (scale γ) P i = κ * FreeBalance.tensor m g γ α P i) ∧
    (∀ j, Geometry.divergence (scale γ) (FreeBalance.tensor m g γ α) P j = 0) ∧
    scale γ (P 0)^3 * Geometry.scalarCurv (scale γ) P = 12*κ*m*z γ (P 0) := by
  refine ⟨?_,FreeBalance.einstein γ P s ht α⟩
  intro d σ θ
  have h := live γ P (s.flow _ ht) (s.radius _ ht) d σ θ
  exact ⟨h,h.norm_eq.trans (s.normalized _ ht)⟩

end FreeFields
