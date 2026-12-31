import Backreaction
import Geometry

/-! No equation of state is assumed here. The scaled energy and pressure
    used in this reduction are identified with the sector sum in TotalStress. -/
noncomputable section
namespace EinsteinFlow
open GravityFlow Backreaction Set
open scoped Topology
variable (g : Path) (P : RelEinstein.X) {κ : ℝ}

def rho (t : ℝ) := 12 * (light g t + matter g t)
def pressure (t : ℝ) := 4 * (light g t + 7*(a g t*u g t + b g t*v g t))
def source := Geometry.total (scale g) (rho g) (pressure g)

theorem trace_difference (t : ℝ) :
    rho g t - 3*pressure g t = 24 * scale g t * z g t := by
  unfold rho pressure matter
  ring

/-- Derive the acceleration, even at zero expansion. Do not divide by speed. -/
theorem reduction (κ w : ℝ) (hr : 0 < scale g (P 0))
    (dr : ∀ᶠ s in 𝓝 (P 0), HasDerivAt (scale g) (speed g s) s)
    (dl : HasDerivAt (speed g) w (P 0)) :
    (∀ i, Geometry.einsteinTensor (scale g) P i = κ * source g P i) ↔
    constraint g (P 0) κ = 0 ∧ w = 4*κ*z g (P 0) := by
  rw [show source g P = Geometry.source (scale g) P (rho g (P 0)) (pressure g (P 0)) from rfl,
    Geometry.einstein_iff _ _ _ _ _ hr dr dl]
  have tr := trace_difference g (P 0)
  have he : 3 * (speed g (P 0))^2 = κ * rho g (P 0) ↔ constraint g (P 0) κ = 0 := by
    unfold constraint rho
    constructor <;> intro H <;> linarith
  constructor
  · rintro ⟨e,f⟩
    refine ⟨he.mp e,mul_left_cancel₀ (ne_of_gt hr) ?_⟩
    linarith only [e,f,congrArg (fun x => κ*x) tr]
  · rintro ⟨c,rfl⟩
    exact ⟨he.mpr c,by linarith only [he.mpr c,congrArg (fun x => κ*x) tr]⟩

theorem conservation (h : Flow κ g (P 0)) (hr : 0 < scale g (P 0)) :
    ∀ j, Geometry.divergence (scale g) (source g) P j = 0 := by
  have hd : HasDerivAt (rho g) (12*(2*speed g (P 0)*z g (P 0))) (P 0) :=
    (total_rate g (P 0) h).const_mul 12
  apply (Geometry.conserved_iff _ _ (pressure g) _ _ _ hr h.dr hd).mpr
  rw [trace_difference]
  ring

structure Regular (κ : ℝ) (g : Path) (t : ℝ) : Prop where
  flow : Flow κ g t
  work : 0 < power g t
  positive : 0 < scale g t
  varying : 0 < dz g t
  unit : ‖ψ g t‖ = 1
  initialEquation : constraint g t κ = 0

def Solution (κ : ℝ) (g : Path) (ε : ℝ) :=
  0 < ε ∧ ∀ t ∈ Ioo (-ε) ε, Regular κ g t

theorem exists_solution (κ l : ℝ) (hc : l^2 = 4*κ*(139/25)) :
    ∃ (g : Path) (ε : ℝ), g 0 = seed l ∧ Solution κ g ε := by
  obtain ⟨g,δ,hδ,hi,h⟩ := local_flow κ (seed l)
  obtain ⟨ε,hε,u⟩ := window g hi hc hδ h
  refine ⟨g,ε,hi,hε,?_⟩
  intro t ht
  obtain ⟨f,w,r,v,n,c⟩ := u t ht
  exact ⟨f,w,r,v,n,c⟩

theorem around {ε t : ℝ} (s : Solution κ g ε) (ht : t ∈ Ioo (-ε) ε) :
    ∀ᶠ x in 𝓝 t, Flow κ g x :=
  (show ∀ᶠ x in 𝓝 t, x ∈ Ioo (-ε) ε from isOpen_Ioo.mem_nhds ht).mono
    fun x hx => (s.2 x hx).flow

theorem einstein {ε : ℝ} (s : Solution κ g ε) (ht : P 0 ∈ Ioo (-ε) ε) :
    ∀ i, Geometry.einsteinTensor (scale g) P i = κ * source g P i := by
  have r := s.2 _ ht
  exact (reduction g P κ _ r.positive ((around g s ht).mono (fun _ f => f.dr))
    r.flow.dl).mpr ⟨r.initialEquation,rfl⟩

/-- An open time interval exists for either branch and every positive coupling. -/
theorem branches (κ : ℝ) (hκ : 0 < κ) (σ : ℝ) (hs : σ^2 = 1) :
    ∃ (g : Path) (ε : ℝ), g 0 = seed (σ * Real.sqrt (4*κ*(139/25))) ∧ Solution κ g ε := by
  apply exists_solution
  rw [mul_pow,hs,Real.sq_sqrt (by positivity),one_mul]

end EinsteinFlow
