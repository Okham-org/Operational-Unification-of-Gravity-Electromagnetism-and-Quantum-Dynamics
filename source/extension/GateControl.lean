import ReadoutProtocol
import Mathlib.Tactic.LinearCombination

/-! A finite-angle control for the two-order instrument. This is a separate
experiment using prescribed rotations. It does not model a gravitational source. -/
noncomputable section
namespace GateControl
open Real Filter Topology
def probability (t : ℝ) := sin t ^ 6

-- A rotates about X. The other axis makes angle t with X in the XZ plane.
theorem projected (t : ℝ) :
    (0 * (sin t*cos t) - sin t * (sin t * sin t))^2 = probability t := by
  unfold probability
  ring

theorem finite_halving (t : ℝ) :
    probability t = 64 * probability (t/2) * (cos (t/2))^6 := by
  have ht := sin_two_mul (t/2)
  rw [show 2*(t/2)=t by ring] at ht
  unfold probability
  rw [ht]
  ring

theorem ratio (t : ℝ) (hp : probability t ≠ 0) :
    probability (t/2)/probability t = 1/(64*cos (t/2)^6) := by
  have h : 64*cos (t/2)^6 ≠ 0 := by
    intro he
    apply hp
    rw [finite_halving]
    linear_combination probability (t/2) * he
  rw [div_eq_div_iff hp h,finite_halving t]
  ring

theorem sixth :
    Tendsto (fun t => probability t/t^6) (𝓝[>] 0) (𝓝 (1:ℝ)) := by
  have h := (Real.tendsto_sin_div_nhdsNE_zero.mono_left (nhdsGT_le_nhdsNE _)).pow 6
  simpa only [div_pow,one_pow,probability] using h

-- A fixed angular offset changes even the leading power.
def offset (δ t : ℝ) := sin t^4 * sin (t+δ)^2

theorem fourth (δ : ℝ) :
    Tendsto (fun t => offset δ t/t^4) (𝓝[>] 0) (𝓝 (sin δ ^2)) := by
  have h := (Real.tendsto_sin_div_nhdsNE_zero.mono_left (nhdsGT_le_nhdsNE _)).pow 4
  have u : ContinuousAt (fun t : ℝ => sin (t+δ)^2) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).add_const δ).sin.continuousAt).pow 2
  have v := h.mul (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) u.tendsto)
  simpa only [div_pow,one_pow,offset,zero_add,one_mul,div_mul_eq_mul_div] using v
end GateControl
