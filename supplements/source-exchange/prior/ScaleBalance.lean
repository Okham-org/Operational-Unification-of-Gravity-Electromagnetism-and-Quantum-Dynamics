import FreePhase
import Geometry

/- Conformal density and pressure are specified for twelve equal sectors.
   This extends the tensor calculation, not the microscopic field action. -/
noncomputable section
namespace ScaleBalance
open FreePhase RelEinstein
open scoped Topology
open Filter

variable {γ : Path} {K κ m g d τ Q L : ℝ}

def light (γ : Path) (K t : ℝ) := (F γ t + K * A γ t)/2
def total (γ : Path) (K m g τ t : ℝ) :=
  τ*light γ K t + (m*γ.r t*γ.z t + g*U γ t)
def rho (γ : Path) (K m g τ t : ℝ) := 12 * total γ K m g τ t
def pressure (γ : Path) (K g τ t : ℝ) := 4 * (τ*light γ K t + g*U γ t)
def source (γ : Path) (K m g τ : ℝ) :=
  Geometry.total γ.r (rho γ K m g τ) (pressure γ K g τ)

theorem trace (γ : Path) (K m g τ t : ℝ) :
    rho γ K m g τ t - 3*pressure γ K g τ t = 12*m*γ.r t*γ.z t := by
  unfold rho pressure total
  ring

theorem exchange (flow : ∀ᶠ t in 𝓝 (0:ℝ), Flow K κ m g d γ t) (τ : ℝ) :
    PhaseResponse.D (total γ K m g τ)
      (fun t => (g-τ*d)*V γ t + m*γ.l t*γ.z t) := by
  have b := body flow
  have h := (((b.df.add (b.da.c K)).c (1/2)).c τ).add
    (((b.dr.c m).mul b.dz).add (b.du.c g))
  unfold total light
  simp only [div_eq_mul_inv, mul_comm _ (2:ℝ)⁻¹, mul_one] at h ⊢
  apply h.co
  intro t
  simp only [F1,A1,U1,Z1]
  ring

theorem continuity (flow : ∀ᶠ t in 𝓝 (0:ℝ), Flow K κ m g d γ t)
    (P : X) (h0 : P 0 = 0) (hr : 0 < γ.r 0) (τ : ℝ) :
    (∀ j, Geometry.divergence γ.r (source γ K m g τ) P j = 0) ↔
      (g-τ*d)*V γ 0 = 0 := by
  have h := flow.self_of_nhds
  have hd : HasDerivAt (rho γ K m g τ)
      (12*((g-τ*d)*V γ 0 + m*γ.l 0*γ.z 0)) (P 0) := by
    rw [h0]
    exact ((exchange flow τ).at0).const_mul 12
  unfold source
  rw [Geometry.conserved_iff _ _ _ _ _ _ (by rwa [h0])
     (show HasDerivAt γ.r (γ.l 0) (P 0) by rw [h0]; exact h.dr) hd,h0,trace]
  constructor
  · intro e
    apply mul_left_cancel₀ (show 12*γ.r 0 ≠ 0 by positivity)
    linarith only [e]
  · intro e
    rw [e]
    ring

theorem reduction (γ : Path) (K κ m g τ w : ℝ) (P : X) (hr : 0 < γ.r (P 0))
    (dr : ∀ᶠ t in 𝓝 (P 0), HasDerivAt γ.r (γ.l t) t)
    (dl : HasDerivAt γ.l w (P 0)) :
    (∀ i, Geometry.einsteinTensor γ.r P i = κ * source γ K m g τ P i) ↔
      γ.l (P 0)^2 = 4*κ*total γ K m g τ (P 0) ∧ w = 2*κ*m*γ.z (P 0) := by
  unfold source Geometry.total
  rw [Geometry.einstein_iff _ _ _ _ _ hr dr dl]
  have tr := trace γ K m g τ (P 0)
  have he : 3 * γ.l (P 0)^2 = κ * rho γ K m g τ (P 0) ↔
      γ.l (P 0)^2 = 4*κ*total γ K m g τ (P 0) := by
    unfold rho
    constructor <;> intro H <;> linarith
  constructor
  · rintro ⟨e,f⟩
    refine ⟨he.mp e,mul_left_cancel₀ (ne_of_gt hr) ?_⟩
    linarith only [e,f,congrArg (fun x => κ*x) tr]
  · rintro ⟨e,rfl⟩
    exact ⟨he.mpr e,by linarith only [he.mpr e,congrArg (fun x => κ*x) tr]⟩

theorem tensor_iff (i : Init γ Q L) (flow : ∀ᶠ t in 𝓝 (0:ℝ), Flow K κ m g d γ t)
    (hk : κ ≠ 0) (hq : Q ≠ 0) (ht : τ ≠ 0) :
    (∀ᶠ t in 𝓝 (0:ℝ), ∀ P : X, P 0 = t →
      ∀ j, Geometry.einsteinTensor γ.r P j = κ * source γ K m g τ P j) ↔
    g = τ*d ∧ L^2 = 2*κ*τ*(K+Q^2) := by
  have hr : ∀ᶠ t in 𝓝 (0:ℝ), 0 < γ.r t :=
    flow.self_of_nhds.dr.continuousAt.eventually (lt_mem_nhds (by rw [i.r0]; norm_num))
  have eq : (∀ᶠ t in 𝓝 (0:ℝ), ∀ P : X, P 0 = t →
      ∀ j, Geometry.einsteinTensor γ.r P j = κ * source γ K m g τ P j) ↔
      (constraint γ K κ m g (1/τ) =ᶠ[𝓝 0] fun _ => 0) := by
    apply eventually_congr
    filter_upwards [hr,flow.eventually_nhds] with t pos localflow
    have e (P : X) (h : P 0 = t) :
        (∀ j, Geometry.einsteinTensor γ.r P j = κ * source γ K m g τ P j) ↔
        constraint γ K κ m g (1/τ) t = 0 := by
      subst t
      rw [reduction γ K κ m g τ _ P pos (localflow.mono fun _ q => q.dr)
          localflow.self_of_nhds.dl,and_iff_left rfl]
      unfold constraint energy total light
      field_simp
      constructor <;> intro h <;> linarith
    exact ⟨fun p => (e (fun _ => t) rfl).mp (p _ rfl),fun p P h => (e P h).mpr p⟩
  rw [eq,zero_iff i flow _ hk hq]
  field_simp
  constructor <;> rintro ⟨e,f⟩ <;> constructor <;> linarith

end ScaleBalance
