import JointScale

/- Physical units and curvature calibration for the twelve-sector preparation.
   All statements are local. The prefactor of the physical stress is an
   explicitly supplied matching condition, not an output of the axioms. -/
noncomputable section
namespace PhysicalSlope

open FreePhase (Path Init Flow)
open scoped Topology
open Filter

variable {γ : Path} {φ : ℝ → ℝ} {a b c K Q L m g d κ τ ε G I B χ W C : ℝ}

/-- Physical matter energy per sector, including interaction, in the chosen
    split. It vanishes initially but the derivative need not vanish. -/
def matter (γ : Path) (m g ε t : ℝ) :=
  FieldCalibration.spin γ m g ε t / γ.r t ^ 4

def against (f y φ : ℝ → ℝ) := deriv (f ∘ φ) 0 / deriv (y ∘ φ) 0

def curvature (γ : Path) (c : ℝ) (φ : ℝ → ℝ) :=
  against (fun t => CurvatureScale.ricci γ t / c^2) γ.y φ

def work (γ : Path) (m g ε : ℝ) (φ : ℝ → ℝ) :=
  against (matter γ m g ε) γ.y φ

def ratio (γ : Path) (φ : ℝ → ℝ) := -against γ.u γ.y φ / 2

theorem matter_deriv (i : Init γ Q L) (f : Flow K κ m g d γ 0) :
    HasDerivAt (matter γ m g ε) (ε*g*Q) 0 := by
  have zero : FieldCalibration.spin γ m g ε 0 = 0 := by
    simp [FieldCalibration.spin,FreePhase.U,i.u0,i.z0,i.y0]
  have h := (FieldCalibration.spin_work (ε:=ε) i f).div (f.dr.pow 4)
    (show γ.r 0 ^ 4 ≠ 0 by rw [i.r0]; norm_num)
  apply h.congr_deriv
  simp [zero,i.r0]

theorem remove_clock {f y : ℝ → ℝ} {v : ℝ}
    (hf : HasDerivAt f v 0) (hy : HasDerivAt y Q 0)
    (e : HasDerivAt φ a 0) (e0 : φ 0 = 0) (ha : a ≠ 0) :
    against f y φ = v/Q := by
  have p : HasDerivAt f v (φ 0) := by rwa [e0]
  have q : HasDerivAt y Q (φ 0) := by rwa [e0]
  rw [against,(p.comp 0 e).deriv,(q.comp 0 e).deriv,mul_div_mul_right _ _ ha]

/-- First derivatives only. A locally regular clock may even reverse orientation. -/
theorem readings (i : Init γ Q L) (f : ∀ᶠ t in 𝓝 (0:ℝ), Flow K κ m g d γ t)
    (e : HasDerivAt φ a 0) (e0 : φ 0 = 0) (ha : a ≠ 0) (hq : Q ≠ 0)
    (c ε : ℝ) :
    curvature γ c φ = 24*κ*m*g/(c^2*Q) ∧
    work γ m g ε φ = ε*g ∧ ratio γ φ = m/Q := by
  have s := f.self_of_nhds
  have hy : HasDerivAt γ.y Q 0 := by rw [← i.q0]; exact s.dy
  have hu : HasDerivAt γ.u (-2*m) 0 := by simpa [i.y0,i.r0,i.v0] using s.du
  refine ⟨?_,?_,?_⟩
  · rw [curvature,remove_clock ((CurvatureScale.slope f i).2.div_const (c^2)) hy e e0 ha]
    ring
  · rw [work,remove_clock (matter_deriv i s) hy e e0 ha]
    field_simp
  · rw [ratio,remove_clock hu hy e e0 ha]
    ring

def fromWork (c C U W : ℝ) := c^4*C/(192*Real.pi*U*W)

def fromField (c C B : ℝ) (o : LocalScale.Readings) :=
  c^4*C*LocalScale.X o/(384*Real.pi*B*LocalScale.D o*LocalScale.U o)

theorem exchange_iff (i : Init γ Q L) (f : ∀ᶠ t in 𝓝 (0:ℝ), Flow K κ m g d γ t)
    (e : HasDerivAt φ a 0) (e0 : φ 0 = 0) (ha : a ≠ 0) (hq : Q ≠ 0)
    (hm : m ≠ 0) (hg : g ≠ 0) (_hc : 0 < c) (he : 0 < ε) :
    c^2*κ = 8*Real.pi*G*ε ↔
      G = fromWork c (curvature γ c φ) (ratio γ φ) (work γ m g ε φ) := by
  obtain ⟨hC,hW,hU⟩ := readings i f e e0 ha hq c ε
  rw [fromWork,hC,hW,hU]
  field_simp
  constructor <;> intro t <;> linarith only [t]

/-- Uses the tensor equations for the specified source and tests the SI
    Friedmann identification with the actual stress in the denominator. -/
theorem friedmann_iff (i : Init γ Q L)
    (f : ∀ᶠ t in 𝓝 (0:ℝ), Flow K κ m g d γ t)
    (e : HasDerivAt φ a 0) (e0 : φ 0 = 0) (ha : a ≠ 0) (hq : Q ≠ 0)
    (hm : m ≠ 0) (hg : g ≠ 0) (hc : 0 < c) (he : 0 < ε) (hK : 0 < K)
    (hk : κ ≠ 0) (ht : 0 < τ)
    (ein : ∀ᶠ t in 𝓝 (0:ℝ), ∀ P : RelEinstein.X, P 0 = t →
      ∀ j, Geometry.einsteinTensor γ.r P j = κ * ScaleBalance.source γ K m g τ P j) :
    3*c^2*L^2 = 8*Real.pi*G*(ε*ScaleBalance.rho γ K m g τ 0) ↔
      G = fromWork c (curvature γ c φ) (ratio γ φ) (work γ m g ε φ) := by
  obtain ⟨_,con⟩ := (ScaleBalance.tensor_iff i f hk hq ht.ne').mp ein
  rw [← exchange_iff i f e e0 ha hq hm hg hc he,NewtonBridge.initial_density i,
    NewtonBridge.friedmann (by positivity) con,NewtonBridge.fit]
  rw [← mul_assoc,← mul_assoc, mul_left_inj' ht.ne']

theorem field_iff (i : Init γ Q L)
    (f : ∀ᶠ t in 𝓝 (0:ℝ), Flow K κ m g d γ t)
    (clock : LocalScale.Retime φ a b) (ha : a ≠ 0) (hq : Q ≠ 0)
    (hm : m ≠ 0) (hg : g ≠ 0) (_hc : 0 < c) (he : 0 < ε) (hK : 0 < K)
    (hd : 0 < d) (ht : 0 < τ) (coupled : g = τ*d) (mag : B = ε*τ*K/2) :
    c^2*κ = 8*Real.pi*G*ε ↔
      G = fromField c (curvature γ c φ) B (LocalScale.observe γ φ) := by
  have r := LocalScale.ratios i f clock ha hq hm hg
  have ee : HasDerivAt φ a 0 := clock.speed ▸ clock.diff.self_of_nhds.hasDerivAt
  have cs := (readings i f ee clock.zero ha hq c ε).1
  rw [fromField,cs,r.x,r.d0,r.u,mag,coupled]
  field_simp
  constructor <;> intro t <;> linarith only [t]

end PhysicalSlope
