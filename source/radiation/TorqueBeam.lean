import RadiationScale

/-!
Scalar consistency under three supplied physical laws. The torque law
uses symmetric extrema. The beam law is a near-beam approximation with
a positive inward acceleration. The source of a torsion signal and the
source of a beam signal are distinct. The local measurement uses the mean
of six normalized null contractions in one calibrated frame. All quantities
use SI units with the null convention of RadiationScale.
-/
noncomputable section
namespace TorqueBeam
open RadiationScale
open Real

variable {τ R mₛ mₜ Γ c P b a G ΔH Δu : ℝ}

/-- Effective mass factor. The approximation Γmin = -Γmax is an input. -/
def factor (mₛ mₜ Γ : ℝ) := mₛ * mₜ * Γ

/-- Peak-to-peak torque τ, circle radius R, individual source and test masses. -/
def torqueG (τ R M : ℝ) := τ * R / (16 * M)

/-- P is power during a pulse and b the transverse distance from the beam. -/
def beamG (a b c P : ℝ) := a * c^3 * b / (4 * P)

/-- Δu is a separately calibrated signed change of energy density.
ΔH is the change of the six-direction mean, allowing a constant offset. -/
def localG (ΔH Δu c : ℝ) := 3 * c^4 * ΔH / (32 * π * Δu)

theorem factor_pos (hs : 0 < mₛ) (ht : 0 < mₜ) (hg : 0 < Γ) :
    0 < factor mₛ mₜ Γ := by
  unfold factor
  positivity

variable {M : ℝ}

theorem torque_beam (hm : 0 < M) (hp : 0 < P) :
    torqueG τ R M = beamG a b c P ↔ 4*c^3*b*M*a = P*τ*R := by
  unfold torqueG beamG
  rw [div_eq_div_iff (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith only [h]

theorem forecast (hm : 0 < M) (hp : 0 < P) (hc : 0 < c) (hb : 0 < b) :
    torqueG τ R M = beamG a b c P ↔ a = P*τ*R/(4*c^3*b*M) := by
  rw [torque_beam hm hp, eq_div_iff (by positivity), mul_comm a]

theorem torque_local (hm : 0 < M) (hu : Δu ≠ 0) :
    torqueG τ R M = localG ΔH Δu c ↔ 3*c^4*M*ΔH = 2*π*τ*R*Δu := by
  unfold torqueG localG
  rw [div_eq_div_iff (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith only [h]

theorem beam_local (hp : 0 < P) (hc : 0 < c) (hu : Δu ≠ 0) :
    beamG a b c P = localG ΔH Δu c ↔ 3*c*P*ΔH = 8*π*b*a*Δu := by
  unfold beamG localG
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have pos : 0 < c^3 := by positivity
  constructor
  · intro h
    apply mul_left_cancel₀ pos.ne'
    linarith only [h]
  · intro h
    linear_combination -4*c^3*h

/-- With positive torque, a nonzero density contrast and nondegenerate
calibrations, the two contrasts characterize a single positive scalar.
Sufficiency is only for the three displayed scalar response equations. -/
theorem shared_iff (ht : 0 < τ) (hr : 0 < R) (hm : 0 < M)
    (hp : 0 < P) (hc : 0 < c) (hb : 0 < b) (hu : Δu ≠ 0) :
    (∃! g : ℝ, 0 < g ∧ τ = 16*M*g/R ∧ a = 4*P*g/(c^3*b) ∧
      ΔH = 32*π*g*Δu/(3*c^4)) ↔
    4*c^3*b*M*a = P*τ*R ∧ 3*c^4*M*ΔH = 2*π*τ*R*Δu := by
  rw [← torque_beam hm hp, ← torque_local hm hu]
  have t (g : ℝ) : τ = 16*M*g/R ↔ g = torqueG τ R M := by
    unfold torqueG
    rw [eq_div_iff hr.ne', eq_div_iff (by positivity), mul_comm g, eq_comm]
  have p (g : ℝ) : a = 4*P*g/(c^3*b) ↔ g = beamG a b c P := by
    unfold beamG
    rw [eq_div_iff (by positivity), eq_div_iff (by positivity)]
    constructor <;> intro h <;> linarith only [h]
  have u (g : ℝ) : ΔH = 32*π*g*Δu/(3*c^4) ↔ g = localG ΔH Δu c := by
    unfold localG
    rw [eq_div_iff (by positivity), eq_div_iff (by positivity)]
    constructor <;> intro h <;> linarith only [h]
  simp only [t, p, u]
  constructor
  · rintro ⟨g, ⟨_,gt,gb,gl⟩, _⟩
    exact ⟨gt.symm.trans gb, gt.symm.trans gl⟩
  · rintro ⟨gb,gl⟩
    exact ⟨torqueG τ R M, ⟨by unfold torqueG; positivity, rfl, gb, gl⟩,
      fun _ h => h.2.1⟩

/-- Field-level necessity. Equal stress traces allow a common background.
This implication does not reconstruct tensors from scalar contrasts. -/
theorem field_contrasts {R₁ R₂ T₁ T₂ : Form} {Λ offset : ℝ}
    (hm : 0 < M) (hp : 0 < P) (hc : 0 < c) (hu : T₂.tt-T₁.tt ≠ 0)
    (torque : torqueG τ R M = G) (beam : beamG a b c P = G)
    (f₁ : Einstein R₁ T₁ (8*π*G/c^4) Λ) (f₂ : Einstein R₂ T₂ (8*π*G/c^4) Λ)
    (equalTrace : tr T₂ = tr T₁) :
    let h := (mean R₂ + offset) - (mean R₁ + offset)
    3*c^4*M*h = 2*π*τ*R*(T₂.tt-T₁.tt) ∧
    3*c*P*h = 8*π*b*a*(T₂.tt-T₁.tt) := by
  have measurement : localG ((mean R₂+offset)-(mean R₁+offset)) (T₂.tt-T₁.tt) c = G := by
    unfold localG
    rw [(differences f₁ f₂ equalTrace offset 0).1]
    field_simp
    ring
  exact ⟨(torque_local hm hu).mp (torque.trans measurement.symm),
    (beam_local hp hc hu).mp (beam.trans measurement.symm)⟩

#print axioms factor_pos
#print axioms torque_beam
#print axioms forecast
#print axioms torque_local
#print axioms beam_local
#print axioms shared_iff
#print axioms field_contrasts

end TorqueBeam
