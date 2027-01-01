import RadiationScale

/- Physical hypotheses are explicit. Frequencies are in cycles per second.
   L is a population log ratio supplied by thermometry. The radiation law
   and local Einstein equation are inputs, not consequences of the algebra. -/
noncomputable section
namespace ThermalBridge
open RadiationScale
open Real (pi)

def weight (ν L : ℝ) : ℝ := (ν/L)^4
def density (c h w : ℝ) : ℝ := 8*pi^5*h*w/(15*c^3)
def estimate (c h H w : ℝ) : ℝ := 45*c^7*H/(256*pi^6*h*w)

theorem thermal (c h k T ν L : ℝ) (hL : L ≠ 0) (hh : h ≠ 0)
    (probe : k*T*L = h*ν) :
    8*pi^5*(k*T)^4/(15*h^3*c^3) = density c h (weight ν L) := by
  have eq : k*T = h*(ν/L) := by field_simp; exact probe
  rw [eq]
  unfold density weight
  by_cases hc : c = 0
  · simp [hc]
  field_simp

theorem absolute {R₁ R₂ T₁ T₂ : Form} {G c h Λ w₁ w₂ : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hw : w₂-w₁ ≠ 0)
    (f₁ : Einstein R₁ T₁ (8*pi*G/c^4) Λ)
    (f₂ : Einstein R₂ T₂ (8*pi*G/c^4) Λ)
    (stable : tr T₂ = tr T₁)
    (cal : T₂.tt-T₁.tt = density c h w₂ - density c h w₁) (b : ℝ) :
    estimate c h ((mean R₂+b)-(mean R₁+b)) (w₂-w₁) = G := by
  rw [(differences f₁ f₂ stable b 0).1, cal]
  unfold estimate density
  field_simp
  ring

theorem planck (c h H w : ℝ) (hc : 0 < c) (hh : 0 < h) (hw : w ≠ 0) :
    (h/(2*pi))*estimate c h H w/c^3 = 45*c^4*H/(512*pi^7*w) := by
  unfold estimate
  field_simp
  ring

theorem dilution (c h H w f G : ℝ) (hc : 0 < c) (hh : 0 < h) (hw : w ≠ 0)
    (observed : H = 4*(8*pi*G/c^4)*(f*density c h w)/3) :
    estimate c h H w = f*G := by
  rw [observed]
  unfold estimate density
  field_simp
  ring

theorem field_test (c uB k χ H u : ℝ) (hc : 0 < c) (hB : 0 < uB) (hu : u ≠ 0) :
    3*c^4*H/(32*pi*u) = c^4*k^2*χ/(16*pi*uB) ↔
    3*uB*H = 2*k^2*χ*u := by
  field_simp
  constructor
  · intro hyp
    linear_combination hyp / 16
  · intro hyp
    linear_combination 16 * hyp

theorem collectors (c E x y H u : ℝ) (hc : 0 < c) (he : 0 < E) (hu : u ≠ 0) :
    3*c^4*H/(32*pi*u) = c^4*(x+y)/E ↔
    3*H*E = 32*pi*u*(x+y) := by
  field_simp

end ThermalBridge

#print axioms ThermalBridge.thermal
#print axioms ThermalBridge.absolute
#print axioms ThermalBridge.planck
#print axioms ThermalBridge.dilution
#print axioms ThermalBridge.field_test
#print axioms ThermalBridge.collectors
