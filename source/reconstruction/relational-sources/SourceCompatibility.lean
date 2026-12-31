import ThermalStress
import Radiation
import RadiationSolution

/-!
Independent checks on the equation of state. The trace refers to one
isotropic fluid in its rest frame. The spherical test uses a spectral
pairing throughout a neighborhood of one radius.
-/
noncomputable section
namespace SourceCompatibility
open Hydrostatic ThermalStress RadiationSolution Filter

variable {N ρ p T m : ℝ → ℝ} {w c d r : ℝ} {k : ℕ}

theorem pressure_family (h : LocalLaw N ρ k r) (hk : k ≠ 0)
    (dp : DifferentiableAt ℝ p r) :
    Fluid N ρ p r ↔ HasDerivAt (fun y => N y * (k*p y - ρ y)) 0 r := by
  refine ⟨first_integral h,fun flat => ⟨dp,?_⟩⟩
  have e := (h.2.1.hasDerivAt.fun_mul
    ((dp.hasDerivAt.const_mul (k:ℝ)).fun_sub h.2.2.1.hasDerivAt)).unique flat
  have pos := h.1
  field_simp
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hk : (k : ℝ) ≠ 0)
  linear_combination e + differential h

theorem candidate (h : LocalLaw N ρ k r) (hk : k ≠ 0) (C : ℝ) :
    Fluid N ρ (fun y => (ρ y+C/N y)/k) r := by
  have pos := h.1
  have dp := (h.2.2.1.add ((differentiableAt_const C).div h.2.1 pos.ne')).div_const (k:ℝ)
  apply (pressure_family h hk dp).mpr
  apply (hasDerivAt_const r C).congr_of_eventuallyEq
  filter_upwards [h.2.1.continuousAt.eventually (lt_mem_nhds pos)] with y hy
  have nz : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  change N y * ((k:ℝ)*((ρ y + C/N y)/k)-ρ y) = C
  rw [mul_div_cancel₀ _ nz,add_sub_cancel_left,mul_div_cancel₀ _ (ne_of_gt hy)]

theorem traceless (h : LocalLaw N ρ k r) (hr : 0 < ρ r) (gradient : deriv N r ≠ 0)
    (fluid : Fluid N ρ (fun y => w*ρ y) r)
    (trace : Radiation.trace (Radiation.fluid (ρ r) (w*ρ r)) = 0) :
    w = 1/3 ∧ k+1 = 4 := by
  have active := Radiation.fluid_active (ρ r) (w*ρ r)
  rw [Radiation.active,trace,show Radiation.fluid (ρ r) (w*ρ r) 0 0 = ρ r by rfl] at active
  have e := (selection h hr gradient).mp fluid
  have hw : w = 1/3 := by
    apply mul_right_cancel₀ hr.ne'
    linarith
  rw [hw] at e
  have ka : (k:ℝ) = 3 := by linarith
  have kb : k = 3 := by exact_mod_cast ka
  exact ⟨hw, by rw [kb]⟩

/-- Neither w nor the mass profile are supplied. A band of local
spectral comparisons and a density ansatz together with the field
equations select w, the density amplitude and both radial functions. -/
theorem sphere (hd : 0 < d) (ht : 0 < T r)
    (s : ∀ᶠ z in nhds r, Sphere m N (scale d) (fun u => w*scale d u) z)
    (light : ∀ᶠ y in nhds r, 0 < T y ∧ scale d y = c * T y^4 ∧
       RadiativeBalance.Link (T r) (T y) (N y / N r)) :
    w = 1/3 ∧ d = 3/(56*Real.pi) ∧ m r = 3*r/14 ∧ deriv N r / N r = 1/(2*r) := by
  have point := s.self_of_nhds
  have hr := point.positive
  have dr := scale_deriv d hr
  have h := spectrum (k := 3) point.clock ht point.dn dr.differentiableAt light
  have pos : 0 < scale d r := div_pos hd (by positivity)
  have ne : deriv N r ≠ 0 := by
    intro e
    have g := differential h
    rw [dr.deriv, e, mul_zero, add_zero] at g
    have neg : -2*d/r^3 < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
    exact (mul_neg_of_neg_of_pos neg point.clock).ne g
  have val := (photons (w := w) h pos ne).mp ⟨point.dp,point.fluidLaw⟩
  refine ⟨val, forced hd ?_⟩
  rw [show (fun u => w*scale d u) = (fun u => scale d u/3) by
        funext u; rw [val]; ring] at s
  exact s

end SourceCompatibility
