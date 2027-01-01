import Modelos
import ClockSimilarity
import Rigidity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Static endpoints in reference units. The response is chosen. -/
noncomputable section
namespace Exchange
open DimensionModels Filter
open scoped Topology
abbrev UnitRange := Set.Icc (0:ℝ) 1
def W (d E r : ℝ) := 1 - E/r + d*E/r^2
def gain (d r : ℝ) := (r-d)/(2*r^2)
def cost (k q : ℝ) := q - k*q^2/2

def book (d r : ℝ) : Account UnitRange where
  step _ _ := True
  energy _ := 1
  source s := s.val
  observer s := 1-s.val
  memory s := W d s.val r
  detected s t := s.val ≠ t.val
  tick s t := s.val < t.val

variable {d r E : ℝ}

theorem gain_pos (hd : d ∈ UnitRange) (hr : 2 < r) : 0 < gain d r := by
  have h : 0 < r-d := by linarith [hd.2]
  have : 0 < r := by linarith
  unfold gain
  positivity

theorem affine (hr : 2 < r) (d E : ℝ) : W d E r = 1 - 2*gain d r*E := by
  have : 0 < r := by linarith
  unfold W gain
  field_simp
  ring

theorem bounds (hd : d ∈ UnitRange) (hr : 2 < r) (hE : E ∈ UnitRange) :
    0 < W d E r ∧ W d E r ≤ 1 := by
  have a : 0 < r := by linarith
  have b := hE.1
  have c := hd.1
  constructor
  · have f : E/r < 1 := (div_lt_iff₀ a).mpr (by linarith [hE.2])
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr f) (by positivity)
  · rw [affine hr]
    exact sub_le_self _ (by have := gain_pos hd hr; positivity)

theorem normalized (d E : ℝ) : Tendsto (W d E) atTop (𝓝 1) := by
  have f : Tendsto (fun r : ℝ => E/r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have g : Tendsto (fun r : ℝ => d*E/r^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  unfold W
  simpa only [W,sub_zero,add_zero] using
    ((tendsto_const_nhds (x:=(1:ℝ))).sub f).add g

theorem operational (hd : d ∈ UnitRange) (hr : 2 < r) : Laws (book d r) := by
  constructor
  · intro s t h
    refine ⟨trivial, rfl, ?_⟩
    change s.val ≠ t.val at h
    change W d s.val r ≠ W d t.val r
    rw [affine hr,affine hr]
    intro e
    have := gain_pos hd hr
    exact h (mul_left_cancel₀ (by positivity : 2*gain d r ≠ 0) (sub_right_inj.mp e))
  · exact fun _ => zero_lt_one
  · exact fun s => ⟨s.property.1,sub_nonneg.mpr s.property.2,add_sub_cancel _ _⟩
  · exact fun _ _ _ => rfl
  · exact fun _ _ t => LT.lt.ne t

theorem split_test (hr : 2 < r) (d : ℝ) :
    ResponseLaw.test (fun E => W d E r) 1 0 := by
  have h : (fun E => W d E r) = (fun E => 1 + (-(2*gain d r))*E) := by
    funext E
    rw [affine hr]
    ring
  rw [h]
  exact ResponseLaw.free zero_lt_one _ _

theorem marginal (k q : ℝ) : HasDerivAt (cost k) (1-k*q) q := by
  have f := hasDerivAt_id' q
  exact (f.sub (((f.fun_pow 2).const_mul k).div_const 2)).congr_deriv (by ring)

theorem pair_cost (k q a b : ℝ) :
    cost k (q+a+b) - cost k (q+a) - (cost k (q+b) - cost k q) = -k*a*b := by
  unfold cost
  ring

theorem square (hr : 2 < r) (d q : ℝ) :
    W d (cost (gain d r) q) r = (1-gain d r*q)^2 := by
  rw [affine hr]
  unfold cost
  ring

theorem reachable (hd : d ∈ UnitRange) (hr : 2 < r) (hE : E ∈ UnitRange) :
    ∃ q : ℝ, 0 ≤ q ∧ cost (gain d r) q = E ∧
      0 < 1-gain d r*q ∧ HasDerivAt (cost (gain d r)) (Real.sqrt (W d E r)) q := by
  obtain ⟨hp,hu⟩ := bounds hd hr hE
  have hg := gain_pos hd hr
  let q := (1-Real.sqrt (W d E r))/gain d r
  have eq : 1 - gain d r*q = Real.sqrt (W d E r) := by
    dsimp [q]
    field_simp
    ring
  have sq := square hr d q
  rw [eq,Real.sq_sqrt hp.le,affine hr,affine hr] at sq
  refine ⟨q,div_nonneg (sub_nonneg.mpr (Real.sqrt_le_one.mpr hu)) hg.le,
    mul_left_cancel₀ (by positivity : 2*gain d r ≠ 0) (sub_right_inj.mp sq),?_,?_⟩
  · rw [eq]
    exact Real.sqrt_pos.mpr hp
  · exact (marginal _ _).congr_deriv eq

end Exchange
