import FreeCoefficients
import Geometry
import TotalStress

/-! Energy exchange, Hilbert response and curvature for arbitrary real
level and interaction coefficients. All twelve independent sectors
have the same amplitudes. Nothing here changes the wave number 3. -/
noncomputable section
namespace FreeBalance
open GravityFlow (Path a b p q ψ u v z scale speed)
open Backreaction (light mass seed constant_on initial)
open FreeCoefficients
open RelEinstein Set
open scoped InnerProductSpace Topology

def matter (m g : ℝ) (γ : Path) (t : ℝ) :=
  m*(scale γ t*z γ t) + g*(a γ t*u γ t + b γ t*v γ t)
def power (g : ℝ) (γ : Path) (t : ℝ) := g*(p γ t*u γ t + q γ t*v γ t)
def constraint (κ m g : ℝ) (γ : Path) (t : ℝ) :=
  (speed γ t)^2 - 4*κ*(light γ t + matter m g γ t)
def rho (m g : ℝ) (γ : Path) (t : ℝ) := 12 * (light γ t + matter m g γ t)
def pressure (_m g : ℝ) (γ : Path) (t : ℝ) :=
  4 * (light γ t + g * (a γ t*u γ t + b γ t*v γ t))
def source (m g : ℝ) (γ : Path) := Geometry.total (scale γ) (rho m g γ) (pressure m g γ)

variable {κ m g : ℝ} (γ : Path) (t : ℝ)

theorem light_rate (h : Flow κ m g γ t) :
    HasDerivAt (light γ) (-power g γ t) t := by
  have hd := (((h.dp.pow 2).add (h.dq.pow 2)).add
    (((h.da.pow 2).add (h.db.pow 2)).const_mul 9)).div_const 2
  convert hd using 1
  all_goals first | rfl | (unfold power; norm_num; ring)

theorem matter_rate (h : Flow κ m g γ t) :
    HasDerivAt (matter m g γ) (power g γ t + m*speed γ t*z γ t) t := by
  obtain ⟨hu,hv,hz⟩ := rotation γ t h
  have hd := ((h.dr.mul hz).const_mul m).add (((h.da.mul hu).add (h.db.mul hv)).const_mul g)
  convert hd using 1
  all_goals first | rfl | (unfold power du dv dz; ring)

theorem total_rate (h : Flow κ m g γ t) :
    HasDerivAt (fun s => light γ s + matter m g γ s) (m*speed γ t*z γ t) t := by
  have hd := (light_rate γ t h).add (matter_rate γ t h)
  rw [← add_assoc,neg_add_cancel,zero_add] at hd
  exact hd

theorem constraint_rate (h : Flow κ m g γ t) : HasDerivAt (constraint κ m g γ) 0 t := by
  convert (h.dl.pow 2).sub ((total_rate γ t h).const_mul (4*κ)) using 1
  all_goals first | rfl | (norm_num; ring)

theorem trace_difference (m g : ℝ) (γ : Path) (t : ℝ) :
    rho m g γ t - 3*pressure m g γ t = 12*m*scale γ t*z γ t := by
  unfold rho pressure matter
  ring

variable (P : X)

theorem reduction (κ m g w : ℝ) (hr : 0 < scale γ (P 0))
    (dr : ∀ᶠ s in 𝓝 (P 0), HasDerivAt (scale γ) (speed γ s) s)
    (dl : HasDerivAt (speed γ) w (P 0)) :
    (∀ i, Geometry.einsteinTensor (scale γ) P i = κ * source m g γ P i) ↔
      constraint κ m g γ (P 0) = 0 ∧ w = 2*κ*m*z γ (P 0) := by
  rw [show source m g γ P = Geometry.source (scale γ) P (rho m g γ (P 0))
      (pressure m g γ (P 0)) from rfl, Geometry.einstein_iff _ _ _ _ _ hr dr dl]
  have tr := trace_difference m g γ (P 0)
  have he : 3 * (speed γ (P 0))^2 = κ * rho m g γ (P 0) ↔
      constraint κ m g γ (P 0) = 0 := by
    unfold constraint rho
    constructor <;> intro H <;> linarith
  constructor
  · rintro ⟨e,f⟩
    refine ⟨he.mp e,mul_left_cancel₀ (ne_of_gt hr) ?_⟩
    linarith only [e,f,congrArg (fun x => κ*x) tr]
  · rintro ⟨c,rfl⟩
    exact ⟨he.mpr c,by linarith only [he.mpr c,congrArg (fun x => κ*x) tr]⟩

theorem conservation (h : Flow κ m g γ (P 0)) (hr : 0 < scale γ (P 0)) :
    ∀ j, Geometry.divergence (scale γ) (source m g γ) P j = 0 := by
  have hd : HasDerivAt (rho m g γ) (12*(m*speed γ (P 0)*z γ (P 0))) (P 0) :=
    (total_rate γ (P 0) h).const_mul 12
  apply (Geometry.conserved_iff _ _ (pressure m g γ) _ _ _ hr h.dr hd).mpr
  rw [trace_difference]
  ring

theorem scalar (hr : 0 < scale γ (P 0))
    (h : ∀ᶠ t in 𝓝 (P 0), Flow κ m g γ t) :
    scale γ (P 0)^3 * Geometry.scalarCurv (scale γ) P = 12*κ*m*z γ (P 0) := by
  rw [Geometry.scalar_eq _ _ _ _ hr (h.mono fun _ hs => hs.dr) h.self_of_nhds.dl]
  field_simp
  ring

/- Vary each sector before summing. The two coefficients enter as
multipliers of local expectations, including when either vanishes. -/
open LocalFields (x y w F electric magnetic)
open TotalStress (Angles bundle pair_add)
open HilbertMatter (kinetic q0)

section Hilbert
variable (m g : ℝ) (γ : Path) (P : X) (d : Fin 3) (σ : Bool) (θ : ℝ)

def level :=
  let s := w γ P d σ θ
  m * (⟪s,Qubit.Z s⟫_ℂ).re

def interaction :=
  let s := w γ P d σ θ
  g * (x γ P d σ θ * (⟪s,Qubit.X s⟫_ℂ).re + y γ P d σ θ * (⟪s,Qubit.Y s⟫_ℂ).re)

def tangent := Rotate.rot (Sectors.phase d σ θ (P 1) (P 2) (P 3)) (vel m g γ (P 0))

theorem velocity (h : Flow κ m g γ (P 0)) :
    HasDerivAt (SectorQuantum.state d σ θ (ψ γ) (P 1) (P 2) (P 3)) (tangent m g γ P d σ θ)
      (P 0) :=
  ((Rotate.rot (Sectors.phase d σ θ (P 1) (P 2) (P 3))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ h.ds

theorem energies :
    level m γ P d σ θ = m * z γ (P 0) ∧
    interaction g γ P d σ θ = g * (a γ (P 0)*u γ (P 0) + b γ (P 0)*v γ (P 0)) := by
  obtain ⟨hl,hi⟩ := TotalStress.energies γ P d σ θ
  unfold HilbertMatter.free at hl
  unfold HilbertMatter.coupling Qubit.j1 Qubit.j2 at hi
  simp only [level,interaction]
  constructor
  · linear_combination m / 2 * hl
  · linear_combination g / 7 * hi

theorem expected :
    (⟪w γ P d σ θ, ham m g (scale γ (P 0)) (x γ P d σ θ) (y γ P d σ θ)
      (w γ P d σ θ)⟫_ℂ).re = matter m g γ (P 0) := by
  obtain ⟨hl,hi⟩ := energies m g γ P d σ θ
  rw [energy]
  simp only [level,interaction] at hl hi
  unfold matter
  linear_combination scale γ (P 0) * hl + hi

def lag (M : Tensor) :=
  HilbertMatter.density (kinetic (w γ P d σ θ) (tangent m g γ P d σ θ))
    (level m γ P d σ θ) (interaction g γ P d σ θ) M +
  HilbertEM.density (F γ P d σ θ) M

def single : Tensor := fun i =>
  HilbertMatter.stress (scale γ (P 0)) (level m γ P d σ θ) (interaction g γ P d σ θ) i +
    Stress.maxwell (F γ P d σ θ) i / (scale γ (P 0))^2

theorem variation (hr : 0 < scale γ (P 0)) {M : ℝ → Tensor} {h : Tensor}
    (hm : M 0 = q0 (scale γ (P 0))) (hd : ∀ i, HasDerivAt (fun t => M t i) (h i) 0) :
    HasDerivAt (fun t => lag m g γ P d σ θ (M t))
      (-(scale γ (P 0))^4/2 * pair (single m g γ P d σ θ) h) 0 := by
  have he : single m g γ P d σ θ =
      HilbertMatter.stress (scale γ (P 0)) (level m γ P d σ θ) (interaction g γ P d σ θ) +
      DynamicMaxwell.stress (scale γ) P (F γ P d σ θ) := by
    funext i
    rw [Pi.add_apply,DynamicMaxwell.stress_eq _ _ hr]
    rfl
  rw [he,pair_add,mul_add]
  exact (HilbertMatter.hilbert _ (kinetic (w γ P d σ θ) (tangent m g γ P d σ θ)) _ _
    hr hm hd).fun_add (HilbertEM.wave_hilbert _ _ (electric γ d σ θ) (magnetic γ d σ θ) hr hm hd)

variable (α : Angles)

def tensor (m g : ℝ) (γ : Path) (α : Angles) (P : X) := bundle α (single m g γ P)
def density (M : Tensor) := bundle α (fun i j r => lag m g γ P i j r M)

theorem tensor_eq :
    tensor m g γ α P = source m g γ P := by
  funext i
  have em := congrFun (SectorStress.isotropy (a γ) (b γ) (p γ) (q γ)
    (P 0) (P 1) (P 2) (P 3) α) i
  have aux (k : Fin 3) (l : Bool) (r : ℝ) :
      single m g γ P k l r i =
      HilbertMatter.stress (scale γ (P 0)) (m*z γ (P 0))
        (g*(a γ (P 0)*u γ (P 0) + b γ (P 0)*v γ (P 0))) i +
      SectorStress.single k l r (a γ) (b γ) (p γ) (q γ) (P 0) (P 1) (P 2) (P 3) i /
        (scale γ (P 0))^2 := by
    rw [single,(energies m g γ P k l r).1,(energies m g γ P k l r).2]
    rfl
  have combine : tensor m g γ α P i =
      12*HilbertMatter.stress (scale γ (P 0)) (m*z γ (P 0))
        (g*(a γ (P 0)*u γ (P 0) + b γ (P 0)*v γ (P 0))) i +
      SectorStress.total (a γ) (b γ) (p γ) (q γ) (P 0) (P 1) (P 2) (P 3) α i /
        (scale γ (P 0))^2 := by
    simp only [tensor,bundle,SectorStress.total,SectorStress.pairStress,Fin.sum_univ_three,
      Pi.add_apply,aux]
    ring
  rw [combine,em]
  simp only [HilbertMatter.stress,Radiation.weight,source,Geometry.total,
    Geometry.source,rho,pressure,matter,light,SectorStress.F]
  split_ifs <;> ring

theorem hilbert (hr : 0 < scale γ (P 0)) {M : ℝ → Tensor} {h : Tensor}
    (hm : M 0 = q0 (scale γ (P 0))) (hd : ∀ i, HasDerivAt (fun t => M t i) (h i) 0) :
    HasDerivAt (fun t => density m g γ P α (M t))
      (-(scale γ (P 0))^4/2 * pair (source m g γ P) h) 0 := by
  rw [← tensor_eq m g γ P α]
  let c := -(scale γ (P 0))^4/2
  have H (i : Fin 3) (j : Bool) (r : ℝ) :
      HasDerivAt (fun t => lag m g γ P i j r (M t)) (c * pair (single m g γ P i j r) h) 0 :=
    variation m g γ P i j r hr hm hd
  have merge : ∀ A B : Tensor, c * pair (A+B) h = c * pair A h + c * pair B h := by
    intro A B
    rw [pair_add,mul_add]
  change HasDerivAt _ (c * pair (tensor m g γ α P) h) _
  simp only [density,tensor,bundle,Fin.sum_univ_three,merge]
  have group (i : Fin 3) (j : Bool) :=
    (H i j (α i j)).fun_add (H i j (α i j + Real.pi/2))
  have axis (i : Fin 3) := (group i true).fun_add (group i false)
  exact ((axis 0).fun_add (axis 1)).fun_add (axis 2)

end Hilbert

/-- The initial velocity appears in the second derivative of the
coherence even though it does not enter the instantaneous Hamiltonian. -/
theorem second {l : ℝ} (hi : γ 0 = seed l) (sol : ∀ᶠ t in 𝓝 (0:ℝ), Flow κ m g γ t) :
    deriv (deriv (u γ)) 0 = (14*g + 28*m*g - 48*m*l)/25 := by
  have H := sol.self_of_nhds
  obtain ⟨_,hv,hz⟩ := rotation γ 0 H
  have hd : HasDerivAt (du m g γ)
      (2*g*q γ 0*z γ 0 + 2*g*b γ 0*dz m g γ 0 -
        (2*m*speed γ 0*v γ 0 + 2*m*scale γ 0*dv m g γ 0)) 0 := by
    exact (((H.db.const_mul (2*g)).mul hz).sub ((H.dr.const_mul (2*m)).mul hv))
  have he : deriv (u γ) =ᶠ[𝓝 (0:ℝ)] du m g γ :=
    sol.mono fun t ht => (rotation γ t ht).1.deriv
  rw [(hd.congr_of_eventuallyEq he).deriv]
  obtain ⟨_,hu,hv0,hz0⟩ := initial γ hi
  simp only [dv,hu,hv0,hz0,scale,speed,a,b,q,hi,seed]
  ring

theorem seed_energy (m g : ℝ) (γ : Path) {l : ℝ} (hi : γ 0 = seed l) :
    light γ 0 + matter m g γ 0 = 5 + 7*m/25 ∧
    power g γ 0 = 24*g/25 ∧ dz m g γ 0 = 48*g/25 := by
  obtain ⟨_,hu,hv,hz⟩ := initial γ hi
  simp only [light,matter,power,dz,hu,hv,hz,scale,a,b,p,q,hi,seed]
  constructor
  · ring
  · constructor <;> ring

structure Solution (κ m g : ℝ) (γ : Path) (ε : ℝ) : Prop where
  positive : 0 < ε
  flow : ∀ t ∈ Ioo (-ε) ε, Flow κ m g γ t
  radius : ∀ t ∈ Ioo (-ε) ε, 0 < scale γ t
  normalized : ∀ t ∈ Ioo (-ε) ε, ‖ψ γ t‖ = 1
  friedmann : ∀ t ∈ Ioo (-ε) ε, constraint κ m g γ t = 0

variable {ε : ℝ}

theorem around (s : Solution κ m g γ ε) (ht : t ∈ Ioo (-ε) ε) :
    ∀ᶠ x in 𝓝 t, Flow κ m g γ x :=
  (show ∀ᶠ x in 𝓝 t, x ∈ Ioo (-ε) ε from isOpen_Ioo.mem_nhds ht).mono
    fun x hx => s.flow x hx

theorem einstein (s : Solution κ m g γ ε) (ht : P 0 ∈ Ioo (-ε) ε) (α : Angles) :
    (∀ i, Geometry.einsteinTensor (scale γ) P i = κ * tensor m g γ α P i) ∧
    (∀ j, Geometry.divergence (scale γ) (tensor m g γ α) P j = 0) ∧
      scale γ (P 0)^3 * Geometry.scalarCurv (scale γ) P = 12*κ*m*z γ (P 0) := by
  have r := s.radius _ ht
  have h := around γ _ s ht
  have same : tensor m g γ α = source m g γ := funext fun Q => tensor_eq m g γ Q α
  rw [same]
  exact ⟨(reduction γ P κ m g _ r (h.mono fun _ f => f.dr)
    h.self_of_nhds.dl).mpr ⟨s.friedmann _ ht,rfl⟩,
    conservation γ P h.self_of_nhds r,scalar γ P r h⟩

theorem branch (κ m g l : ℝ) :
    (∃ (γ : Path) (ε : ℝ), γ 0 = seed l ∧ Solution κ m g γ ε) ↔
      l^2 = 4*κ*(5 + 7*m/25) := by
  constructor
  · rintro ⟨γ,ε,hi,s⟩
    have hc := s.friedmann 0 ⟨neg_lt_zero.mpr s.positive,s.positive⟩
    rw [constraint,(seed_energy m g γ hi).1] at hc
    simpa only [speed,hi,seed,sub_eq_zero] using hc
  · intro hc
    obtain ⟨γ,δ,hδ,hi,h⟩ := local_flow κ m g (seed l)
    have H := h 0 ⟨neg_lt_zero.mpr hδ,hδ⟩
    have hr : 0 < scale γ 0 := by simp [scale,hi,seed]
    have nh : ∀ᶠ t in 𝓝 (0:ℝ), t ∈ Ioo (-δ) δ ∧ 0 < scale γ t :=
      (show ∀ᶠ t in 𝓝 (0:ℝ), t ∈ Ioo (-δ) δ from Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ).and
        (H.dr.continuousAt.eventually (lt_mem_nhds hr))
    obtain ⟨ε,hε,win⟩ := Metric.mem_nhds_iff.mp nh
    have ok (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : t ∈ Ioo (-δ) δ ∧ 0 < scale γ t :=
      win (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ht)
    refine ⟨γ,ε,hi,hε,fun t ht => h t (ok t ht).1,fun t ht => (ok t ht).2,?_,?_⟩
    · intro t ht
      have eq := constant_on t hδ (fun r hs => mass_rate γ r (h r hs)) (ok t ht).1
      rw [(initial γ hi).1] at eq
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [one_pow, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
      exact eq
    · intro t ht
      rw [constant_on t hδ (fun r hs => constraint_rate γ r (h r hs)) (ok t ht).1]
      rw [constraint,(seed_energy m g γ hi).1]
      simp only [speed,hi,seed,hc,sub_self]

theorem exists_iff (κ m g : ℝ) :
    (∃ (l : ℝ) (γ : Path) (ε : ℝ), γ 0 = seed l ∧ Solution κ m g γ ε) ↔
    0 ≤ 4*κ*(5 + 7*m/25) := by
  constructor
  · rintro ⟨l,h⟩
    rw [← (branch κ m g l).mp h]
    exact sq_nonneg _
  · intro h
    exact ⟨Real.sqrt _,(branch κ m g _).mpr (Real.sq_sqrt h)⟩

theorem response (κ m g l : ℝ) (hc : l^2 = 4*κ*(5 + 7*m/25)) :
    ∃ (γ : Path) (ε : ℝ), γ 0 = seed l ∧ Solution κ m g γ ε ∧
    deriv (deriv (u γ)) 0 = (14*g + 28*m*g - 48*m*l)/25 ∧
    deriv (z γ) 0 = 48*g/25 ∧ deriv (light γ) 0 = -(24*g/25) ∧
    (∀ P : X, P 0 = 0 → Geometry.scalarCurv (scale γ) P = 84*κ*m/25) := by
  obtain ⟨γ,ε,hi,s⟩ := (branch κ m g l).mpr hc
  have h := around γ 0 s ⟨neg_lt_zero.mpr s.positive,s.positive⟩
  have H := h.self_of_nhds
  obtain ⟨_,hp,hz⟩ := seed_energy m g γ hi
  refine ⟨γ,ε,hi,s,second γ hi h,(rotation γ 0 H).2.2.deriv.trans hz,?_,?_⟩
  · rw [(light_rate γ 0 H).deriv,hp]
  · intro Q hQ
    have ht : Q 0 ∈ Ioo (-ε) ε := by
      rw [hQ]
      exact ⟨neg_lt_zero.mpr s.positive,s.positive⟩
    have eq := scalar γ Q (s.radius _ ht) (around γ _ s ht)
    have hr : scale γ 0 = 1 := by simp [scale,hi,seed]
    rw [hQ,hr,one_pow,one_mul,(initial γ hi).2.2.2] at eq
    rw [eq]
    ring

end FreeBalance
