import TidalSurvey

/-! Local proper-time comparisons. The input is a two-sided expansion of the
squared rate ratios. In the 3+1 interpretation this is supplied by a
nonrotating Fermi frame at one instant with neighbors momentarily at rest
in those coordinates. The expansion, orientation, choice of displacement
and identification of the coefficient with a tidal component are premises.
Speeds are in units c = 1, the observer's own frame is used at each speed.
No spacetime existence or physical calibration is proved here. -/
noncomputable section
namespace TidalBlocks
open Filter Topology

/-- Each pair of clocks measures proper time relative to the center.
The offset magnitude is eps and the two directions are opposite. -/
structure Rates where
  eps : ℕ → ℝ
  plus : ℕ → ℝ
  minus : ℕ → ℝ

def avg2 (s : Rates) (n : ℕ) :=
  (s.plus n ^ 2 + s.minus n ^ 2 - 2) / (2 * s.eps n ^ 2)
def slope (s : Rates) (n : ℕ) :=
  (s.plus n ^ 2 - s.minus n ^ 2) / (4 * s.eps n)
def clean (s : Rates) (n : ℕ) := avg2 s n - slope s n ^ 2

/-- The two remainders after subtracting the accelerated flat-space
response converge to the same quadratic coefficient. -/
structure Pair (s : Rates) (a q : ℝ) : Prop where
  pos : ∀ n, 0 < s.eps n
  shrink : Tendsto s.eps atTop (𝓝 0)
  top : Tendsto (fun n => (s.plus n ^ 2 - (1 + a*s.eps n)^2) / s.eps n ^ 2)
    atTop (𝓝 q)
  bot : Tendsto (fun n => (s.minus n ^ 2 - (1 - a*s.eps n)^2) / s.eps n ^ 2)
    atTop (𝓝 q)

theorem mean_law {e : ℝ} (he : 0 < e) (x y a : ℝ) :
    (x^2 + y^2 - 2) / (2*e^2) = a^2 +
    ((x^2 - (1 + a*e)^2)/e^2 + (y^2 - (1 - a*e)^2)/e^2)/2 := by
  field_simp
  ring

theorem slope_law {e : ℝ} (he : 0 < e) (x y a : ℝ) :
    (x^2 - y^2) / (4*e) = a +
    e*((x^2 - (1 + a*e)^2)/e^2 - (y^2 - (1 - a*e)^2)/e^2)/4 := by
  field_simp
  ring

variable {s : Rates} {a q : ℝ}

theorem Pair.mean_limit (h : Pair s a q) :
    Tendsto (avg2 s) atTop (𝓝 (a^2+q)) := by
  have t := (tendsto_const_nhds (x := a^2)).add ((h.top.add h.bot).div_const 2)
  rw [show a^2 + (q + q)/2 = a^2 + q by ring] at t
  exact t.congr (fun n => (mean_law (h.pos n) (s.plus n) (s.minus n) a).symm)

theorem Pair.slope_limit (h : Pair s a q) :
    Tendsto (slope s) atTop (𝓝 a) := by
  have t := (tendsto_const_nhds (x := a)).add ((h.shrink.mul (h.top.sub h.bot)).div_const 4)
  rw [show a + 0*(q - q)/4 = a by ring] at t
  exact t.congr (fun n => (slope_law (h.pos n) (s.plus n) (s.minus n) a).symm)

/-- Neither acceleration nor its calibration is an input of clean. -/
theorem Pair.cleaned (h : Pair s a q) :
    Tendsto (clean s) atTop (𝓝 q) := by
  have t := h.mean_limit.sub (h.slope_limit.pow 2)
  rw [show a^2 + q - a^2 = q by ring] at t
  exact t

theorem Pair.boost {v A H D : ℝ} (hv : v^2 < 1)
    (h : Pair s a ((A+2*v*H+v^2*D)/(1-v^2))) :
    Tendsto (fun n => (1-v^2)*clean s n) atTop (𝓝 (sample v A H D).pos) := by
  have t := h.cleaned.const_mul (1-v^2)
  rw [mul_div_cancel₀ _ (sub_pos.mpr hv).ne'] at t
  exact t

/-- Conditional pressure trace from six neighboring clocks relative to a
central one, in three orthogonal directions in the fluid frame. -/
theorem pressure_trace {m : Data} {rho p ax ay az : ℝ} {x y z : Rates}
    (f : Fluid m rho p)
    (hx : Pair x ax m.a.x) (hy : Pair y ay m.a.y) (hz : Pair z az m.a.z) :
    Tendsto (fun n => clean x n + clean y n + clean z n)
      atTop (𝓝 ((rho+3*p)/2)) := by
  rw [← f.time]
  exact (hx.cleaned.add hy.cleaned).add hz.cleaned

end TidalBlocks
#print axioms TidalBlocks.mean_law
#print axioms TidalBlocks.slope_law
#print axioms TidalBlocks.Pair.mean_limit
#print axioms TidalBlocks.Pair.slope_limit
#print axioms TidalBlocks.Pair.cleaned
#print axioms TidalBlocks.Pair.boost
#print axioms TidalBlocks.pressure_trace
