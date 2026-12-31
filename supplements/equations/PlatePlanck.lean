import QuantumScale
import PlanckWindow

/- Two identities typeset on the v4 equation plate for preprint 0.24.
   The first is a conversion of units for one positive coupling.
   The second is restricted to the single-shot protocol of Section 18.9.5.
   In that result f is a localization fraction, b a size ratio and k a path
   multiplier, indexed by design d on the plate. They are separate from
   the frequency, radius ratio and Einstein coefficient on the other lines.
   Requires the compiled joint/ and planck/ modules from the public sources. -/

namespace Plate
noncomputable def planckLength (ħ G c : ℝ) := Real.sqrt (ħ * G / c^3)

theorem planck_bridge {ħ G c f : ℝ} (hh : 0 < ħ) (hG : 0 < G)
    (hc : 0 < c) (hf : 0 < f) :
    let hP := 2 * Real.pi * ħ
    let ℓP := planckLength ħ G c
    let K := QuantumScale.weight hP f c * G
    0 < K ∧ K = (hP * f^2 / c^5) * G ∧ K = 2 * Real.pi * (ℓP * f / c)^2 := by
  dsimp only [QuantumScale.weight,planckLength]
  refine ⟨by positivity, rfl, ?_⟩
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp

theorem probe_bound {k p ħ G c f b ℓ : ℝ} (hk : 0 < k) (hp : 0 < p) (hu : p ≤ 1)
    (hh : 0 < ħ) (hG : 0 < G) (hc : 0 < c) (hf : 0 < f) (hb : 0 < b) (hl : 0 < ℓ) :
    (∃ E, PlanckWindow.succeeds k p ħ G c f b ℓ E) ↔
      planckLength ħ G c * Real.sqrt (2*f*Real.arccos (1-2*p)/(b*k)) < ℓ := by
  have ht : 0 < Real.arccos (1-2*p) := PhaseResolution.threshold_pos hp
  have hlp : 0 < planckLength ħ G c := by unfold planckLength; positivity
  rw [PlanckWindow.exact_window hk hp hu hh hG hc hf hb hl,
      ← sq_lt_sq₀ (mul_nonneg hlp.le (Real.sqrt_nonneg _)) hl.le, mul_pow]
  unfold planckLength PhaseResolution.threshold
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have heq : (2*(Real.arccos (1-2*p)/k)*f/b)*(ħ*G/c^3) =
      (ħ*G/c^3)*(2*f*Real.arccos (1-2*p)/(b*k)) := by field_simp
  rw [heq]

#print axioms planck_bridge
#print axioms probe_bound
end Plate
