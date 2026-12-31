import GravityFlow
import SectorQuantum
import DynamicMaxwell

/-! The same trajectory drives the spatially resolved Maxwell and
Schrödinger equations. In the flux equations the source is defined
directly by local state expectations. Neither the local current nor
the local potential projections are extra trajectory variables. -/
noncomputable section
namespace LocalFields
open RelEinstein
open GravityFlow (Path a p q u v ψ scale Flow)
open Sectors (fstV sndV frame)
open DynamicMaxwell (vol flux scaled)

def potential (g : Path) (d : Fin 3) (b : Bool) (θ : ℝ) :=
  Sectors.A d b θ (a g) (GravityFlow.b g)
def electric (g : Path) (d : Fin 3) (b : Bool) (θ : ℝ) :=
  Sectors.E d b θ (p g) (q g)
def magnetic (g : Path) (d : Fin 3) (b : Bool) (θ : ℝ) :=
  Sectors.B d b θ (a g) (GravityFlow.b g)
def current (g : Path) (d : Fin 3) (b : Bool) (θ : ℝ) : MaxwellXYZ.Field := fun t X Y Z =>
  let s := SectorQuantum.state d b θ (ψ g) X Y Z t
  frame d (-Qubit.j1 s) (-Qubit.j2 s)

def w (g : Path) (P : X) (d : Fin 3) (b : Bool) (θ : ℝ) :=
  SectorQuantum.state d b θ (ψ g) (P 1) (P 2) (P 3) (P 0)
def x (g : Path) (P : X) (d : Fin 3) (b : Bool) (θ : ℝ) :=
  fstV d (potential g d b θ (P 0) (P 1) (P 2) (P 3))
def y (g : Path) (P : X) (d : Fin 3) (b : Bool) (θ : ℝ) :=
  sndV d (potential g d b θ (P 0) (P 1) (P 2) (P 3))
def F (g : Path) (P : X) (d : Fin 3) (b : Bool) (θ : ℝ) :=
  CurvedMaxwell.form (electric g d b θ) (magnetic g d b θ) P

theorem source (g : Path) (d : Fin 3) (b : Bool) (θ : ℝ) :
    Sectors.J d b θ (u g) (v g) = current g d b θ := by
  funext t X Y Z
  exact SectorQuantum.current d b θ (ψ g) (u g) (v g) t X Y Z rfl rfl

structure Laws (g : Path) (P : X) (d : Fin 3) (b : Bool) (θ : ℝ) : Prop where
  current_eq : Sectors.J d b θ (u g) (v g) (P 0) (P 1) (P 2) (P 3) =
    frame d (-Qubit.j1 (w g P d b θ)) (-Qubit.j2 (w g P d b θ))
  evolution : HasDerivAt (SectorQuantum.state d b θ (ψ g) (P 1) (P 2) (P 3))
    ((-Complex.I) • HilbertMatter.ham (scale g (P 0)) (x g P d b θ) (y g P d b θ)
      (w g P d b θ)) (P 0)
  norm_eq : ‖w g P d b θ‖ = ‖ψ g (P 0)‖
  electric_eq : -(MaxwellXYZ.dT (potential g d b θ) (P 0) (P 1) (P 2) (P 3)) =
    electric g d b θ (P 0) (P 1) (P 2) (P 3)
  magnetic_eq : MaxwellXYZ.curl (potential g d b θ) = magnetic g d b θ
  gauge : MaxwellXYZ.div (potential g d b θ) (P 0) (P 1) (P 2) (P 3) = 0
  inhomogeneous : ∀ i, flux (scale g) (fun Q => F g Q d b θ) P i =
    vol (scale g) P * scaled (scale g) (current g d b θ) P i
  homogeneous : ∀ i, flux (scale g)
    (CurvedMaxwell.form (magnetic g d b θ) (-(electric g d b θ))) P i = 0
  charge : (∑ i : Radiation.I, Radiation.d i
    (fun Q => vol (scale g) Q * scaled (scale g) (current g d b θ) Q i) P) = 0

theorem live (g : Path) (P : X) {κ : ℝ} (h : Flow κ g (P 0)) (hr : 0 < scale g (P 0))
    (d : Fin 3) (b : Bool) (θ : ℝ) : Laws g P d b θ := by
  have hm := Sectors.maxwell d b θ (a g) (GravityFlow.b g) (p g) (q g) (u g) (v g)
    (P 0) (P 1) (P 2) (P 3) h.da h.db h.dp h.dq
  rw [source] at hm
  obtain ⟨amp,far,charge⟩ := DynamicMaxwell.wave (scale g) P hr h.dr.continuousAt
    (electric g d b θ) (magnetic g d b θ) (current g d b θ) hm
  exact ⟨SectorQuantum.current d b θ (ψ g) (u g) (v g) (P 0) (P 1) (P 2) (P 3) rfl rfl,
    SectorQuantum.evolution d b θ (ψ g) (a g) (GravityFlow.b g) (scale g (P 0))
      (P 0) (P 1) (P 2) (P 3) h.ds,
    Rotate.norm_rot _ _, Sectors.electric d b θ (a g) (GravityFlow.b g) (p g) (q g)
      (P 0) (P 1) (P 2) (P 3) h.da h.db, Sectors.magnetic d b θ (a g) (GravityFlow.b g),
    Sectors.divergence d b θ (a g) (GravityFlow.b g) (P 0) (P 1) (P 2) (P 3), amp, far, charge⟩

end LocalFields
