import PowerClock
import LinearFluidInvariant

/- The hypotheses of fixedShape are local. Applying the measured exponent
at a central endpoint additionally requires continuation of the same
self-similar solution all the way down to arbitrarily small radii. -/
noncomputable section
namespace ClockInvariant
open PowerClock LinearFluidInvariant Filter Topology

def predicted (g : ℝ) := (15*g^2 - 40*g + 32)/(3*(g-2)^2 + 4)

theorem from_exponent {w : ℝ} (hw : 0 < w) :
    predicted (index w) = (7 + 3*w^2 + 2*w)/(1+3*w^2) := by
  unfold predicted
  rw [div_eq_div_iff (by positivity) (by positivity)]
  unfold index
  field_simp
  ring

theorem comparison {u v : ℝ → ℝ} {w x k : ℝ} (flow : ∀ᶠ t in 𝓝 x, Flow w u v t)
    (flat : ∀ᶠ t in 𝓝 x, Ratio w (u t) (v t) = k) :
    k = predicted (index w) := by
  rw [from_exponent flow.self_of_nhds.pressure]
  exact (fixedShape flow flat).2.2

theorem inverse {w : ℝ} (hw : 0 < w) :
    (4 - index w)/(3*index w - 4) = w := by
  have hp : 0 < 3*index w - 4 := by
    unfold index
    field_simp
    linarith
  rw [div_eq_iff hp.ne']
  unfold index
  field_simp
  ring

theorem static_radial {w c : ℝ} (hw : 0 < w) (hc : 0 < c) :
    let q := 2*w/(1+w)
    Tendsto (fun t : ℝ => Real.log (Real.exp ((4/(1+q))*t)) /
      Real.log (1 / elapsed c (2*q/(1+q)) (Real.exp (-t))))
      atTop (𝓝 (index w)) := by
  dsimp only
  rw [state_law hw]
  exact exponent hc (by positivity) _

/-- The two rows of the published table have distinct infall exponents. -/
theorem branches :
    Ratio (1/30) 1 1 = 303/43 ∧ Ratio (1/13) 1 1 = 303/43 ∧
    index (1/30) = 124/33 ∧ index (1/13) = 7/2 ∧ index (1/3) = 8/3 := by
  norm_num [Ratio, index]

#print axioms branches
#print axioms from_exponent
#print axioms comparison
#print axioms inverse
#print axioms static_radial
end ClockInvariant
