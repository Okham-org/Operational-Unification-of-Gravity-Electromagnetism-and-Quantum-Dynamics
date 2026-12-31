import Arms
import Closure
noncomputable section
namespace Okham.Octahedron
open Filter
open scoped ComplexConjugate

def scaleEnergy (s : ℂ) (d : ℕ) : ℝ :=
  (806 / 9) * ((d : ℝ) / 2 * (radius s d ^ 2 + radius (1 - conj s) d ^ 2))

def UniformEnergy (s : ℂ) : Prop :=
  ∃ B : ℝ, ∀ d : ℕ, 0 < d → scaleEnergy s d ≤ B

theorem axial_readout (s : ℂ) (d : ℕ) :
    2 * axialStep s d = -z s.re * Real.log (d : ℝ) := by
  unfold axialStep z
  ring

theorem energy_formula (s : ℂ) {d : ℕ} (hd : 0 < d) :
    scaleEnergy s d = (806 / 9) * Real.cosh (z s.re * Real.log (d : ℝ)) := by
  rw [scaleEnergy, arms_cosh s hd, axial_readout, neg_mul, Real.cosh_neg]
  have h : (0 : ℝ) < d := by exact_mod_cast hd
  field_simp

theorem energy_unbounded {s : ℂ} (hz : z s.re ≠ 0) :
    Tendsto (scaleEnergy s) atTop atTop := by
  have hl : Tendsto (fun d : ℕ => Real.log (d : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hg := Real.tendsto_exp_atTop.comp (hl.const_mul_atTop (abs_pos.mpr hz))
  have hk := hg.const_mul_atTop (show (0:ℝ) < (806 / 9) / 2 by norm_num)
  apply tendsto_atTop_mono' atTop _ hk
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
  rw [energy_formula s hd, ← Real.cosh_abs, abs_mul,
    abs_of_nonneg (Real.log_nonneg (show (1 : ℝ) ≤ d by exact_mod_cast hd)), Real.cosh_eq]
  simp only [Function.comp_apply]
  linarith [Real.exp_pos (-(|z s.re| * Real.log (d : ℝ)))]

theorem uniform_energy_iff (s : ℂ) : UniformEnergy s ↔ s.re = 1 / 2 := by
  constructor
  · rintro ⟨B,hB⟩
    apply (z_eq_zero_iff s.re).mp
    by_contra hn
    obtain ⟨d,hd,hgt⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      ((energy_unbounded hn).eventually (eventually_gt_atTop B))).exists
    exact (not_lt.mpr (hB d hd)) hgt
  · intro hs
    refine ⟨806 / 9, fun d hd => ?_⟩
    rw [energy_formula s hd, (z_eq_zero_iff _).mpr hs, zero_mul, Real.cosh_zero, mul_one]


end Okham.Octahedron
end
open Lean
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames do
    if m.toString.startsWith "New." || m.toString.startsWith "TauCeti." || m == `WithPendulum then
      throwError "Unexpected import: {m}"
  for n in [`New.primeRemainder, `New.eventually_primeRemainder_le_mul_rpow,
            `New.LFunction_ne_zero_of_primeRemainder_le, `Okham.Octahedron.rh_via_pendulum,
            `Okham.Octahedron.closed_pendulum_budget, `Okham.Octahedron.pendulum_from_prime] do
    if env.contains n then throwError "Unexpected rule {n}"
  logInfo "No external prime modules or prior pendulum application in this environment."
