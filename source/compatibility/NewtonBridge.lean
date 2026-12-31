import ScaleBalance
import ScaleData
import LocalScale
import NewtonClock
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/- A conditional SI interpretation. None of the unit conversions is
   implicit in Flow. I is a kinetic coefficient per sector, in kg/m. -/
noncomputable section
namespace NewtonBridge
open FreePhase (Path Init Flow)
open scoped Topology
open RelEinstein

variable {γ : Path} {K Q L m g d τ κ a b s c G I M ε : ℝ} {φ : PhaseResponse.Sig}

theorem simultaneous (i : Init γ Q L) (flow : ∀ᶠ t in 𝓝 (0:ℝ), Flow K κ m g d γ t)
    (e : LocalScale.Retime φ a b) (ha : a ≠ 0) (hq : 0 < Q) (hm : m ≠ 0)
    (hg : 0 < g) (hd : 0 < d) (hk : κ ≠ 0) (ht : 0 < τ) (hK : 0 < K)
    (hl : L ≠ 0) (hs : 0 < s) {u : ℝ} (hu : 0 < u)
    (ein : ∀ᶠ t in 𝓝 (0:ℝ), ∀ P : X, P 0 = t →
      ∀ j, Geometry.einsteinTensor γ.r P j = κ * ScaleBalance.source γ K m g τ P j) :
    let obs := LocalScale.observe γ φ
    let recs := ScaleData.model K Q L m g d u s
    LocalScale.chi obs = κ*τ ∧ LocalScale.QT obs = Q*τ ∧
    ScaleData.gravity recs = LocalScale.chi obs ∧
    Real.sqrt (ScaleData.square recs)/ScaleData.factor recs = LocalScale.QT obs := by
  obtain ⟨eq,hL⟩ := (ScaleBalance.tensor_iff i flow hk hq.ne' ht.ne').mp ein
  have t : g/d=τ := (div_eq_iff hd.ne').mpr eq
  have r := LocalScale.ratios i flow e ha hq.ne' hm hg.ne'
  have w : 1/τ ≠ 0 := by positivity
  have hw : 1/τ*L^2=2*κ*(K+Q^2) := by rw [hL]; field_simp
  have ch := LocalScale.gravity r hq.ne' w (by positivity) hw
  rw [one_div,div_inv_eq_mul] at ch
  have qt := LocalScale.scale r hq.ne'
  rw [t] at qt
  have h := ScaleData.internal hs hu hq hl hm hg hd hK (κ:=κ) (by rwa [t])
  dsimp only at h
  rw [t] at h
  exact ⟨ch,qt,h.2.2.2.2.2.2.1.trans ch.symm,h.2.1.trans qt.symm⟩

theorem initial_density (i : Init γ Q L) (K m g ε τ : ℝ) :
    ε*ScaleBalance.rho γ K m g τ 0 = 6*(ε*τ)*(K+Q^2) := by
  simp only [ScaleBalance.rho,ScaleBalance.total,ScaleBalance.light,
    FreePhase.F,FreePhase.A,InternalClock.amp,FreePhase.read,FreePhase.U,
    i.x0,i.y0,i.p0,i.q0,i.u0,i.v0,i.z0]
  ring

def fit (c G I χ : ℝ) : Prop := c^2*χ = 8*Real.pi*G*I
def estimate (c I χ : ℝ) := c^2*χ/(8*Real.pi*I)

theorem friedmann (hK : K+Q^2 ≠ 0) (con : L^2=2*κ*τ*(K+Q^2))
    (c G I : ℝ) :
    3*c^2*L^2=8*Real.pi*G*(6*I*(K+Q^2)) ↔ fit c G I (κ*τ) := by
  rw [con]
  unfold fit
  constructor
  · intro h
    apply mul_right_cancel₀ (show 6*(K+Q^2) ≠ 0 by positivity)
    linarith only [h]
  · intro h
    linear_combination 6*(K+Q^2)*h

variable {χ : ℝ}

theorem calibrated (hi : 0 < I) : fit c G I χ ↔ estimate c I χ = G := by
  rw [estimate,div_eq_iff (by positivity),fit]
  constructor <;> intro h <;> linarith only [h]

theorem shared {ι : Type*} (χ I : ι → ℝ) (o : ι) (hc : 0 < c) (hi : 0 < I o) :
    (∃ G, ∀ i, fit c G (I i) (χ i)) ↔
      ∀ i, χ i*I o = χ o*I i := by
  constructor
  · rintro ⟨G,h⟩ i
    apply mul_left_cancel₀ (show c^2 ≠ 0 by positivity)
    rw [← mul_assoc,h,← mul_assoc (c^2),h]
    ring
  · intro h
    refine ⟨estimate c (I o) (χ o),fun i => ?_⟩
    unfold fit estimate
    field_simp
    linear_combination h i

theorem freedom {ι : Type*} {χ I : ι → ℝ}
    (h : ∀ i, fit c G (I i) (χ i)) (b : ℝ) (hb : 0 < b) :
    ∀ i, fit c (b*G) (I i/b) (χ i) := by
  intro i
  rw [fit,h i]
  field_simp

theorem cross (hc : 0 < c) (hm : 0 < M) (hg : 0 < G)
    (ha : 2*NewtonClock.geo c G M < a) (hb : a < b) :
    fit c G I χ ↔ χ*M = 8*Real.pi*I*NewtonClock.invert a b
        (NewtonClock.reading a b (NewtonClock.geo c G M)) := by
  have hl : 0 < NewtonClock.geo c G M := by unfold NewtonClock.geo; positivity
  rw [NewtonClock.inverse hl ha hb,NewtonClock.geo,fit]
  field_simp

theorem half_gap {ħ n : ℝ} (hc : 0 < c) (ht : 0 < τ) (hh : 0 < ħ) (hn : 0 < n)
    (h : fit c G (ħ*n*τ) χ) (m : ℝ) :
    G*(ħ*m/c^2)^2/(ħ*c) = χ*(m*τ)^2/(8*Real.pi*(n*(c*τ)^3)) := by
  have hG := (calibrated (by positivity)).mp h
  rw [← hG,estimate]
  field_simp

/-- No y acceleration, gains on u and z cancel through logarithmic derivatives. -/
def compact (o : LocalScale.Readings) :=
  (o.u₂/o.u₁-o.z₂/o.z₁)^2/(2*(o.y₁^2-o.x₂))

theorem compact_eq (o : LocalScale.Readings) (hy : o.y₁ ≠ 0) :
    compact o = LocalScale.chi o := by
  unfold LocalScale.chi LocalScale.X LocalScale.H compact
  rw [show 1 + -o.x₂ / o.y₁^2 = (o.y₁^2-o.x₂)/o.y₁^2 by field_simp; ring,
    div_pow,← mul_div_assoc,div_div_div_comm]
  field_simp

theorem gains (o : LocalScale.Readings) (p q : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) :
    compact ⟨o.x₂,o.y₁,o.y₂,p*o.u₁,p*o.u₂,q*o.z₁,q*o.z₂⟩ = compact o := by
  simp only [compact,mul_div_mul_left _ _ hp,mul_div_mul_left _ _ hq]

/-- Joint interpretation of a torsion experiment. The assumed torsion law
    and Newtonian torque are inputs, independent of the FLRW calculation. -/
def torsion (θ B D R β : ℝ) :=
  4*Real.pi^2*θ*B^2*(D^2+2*R^2/5)/(D^4*(1-β))

theorem cavendish {T θ B D R β μ k : ℝ} (hd : 0 < D)
    (hμ : 0 < μ) (hc : β < 1)
    (period : k*T^2=4*Real.pi^2*(2*μ*(D^2+2*R^2/5)))
    (torque : k*θ*B^2=2*D*G*M*μ*(1-β)) :
    G*M*T^2/D^3 = torsion θ B D R β := by
  have hn := sub_pos.mpr hc
  unfold torsion
  field_simp
  apply mul_left_cancel₀ (show 2*μ ≠ 0 by positivity)
  linear_combination 5*θ*B^2*period - 5*T^2*torque

end NewtonBridge
