import Cases

/-! Stress tests of the surface hypothesis and the surviving scale. -/
noncomputable section
namespace Tests
open Exchange Komar Filter
open scoped Topology

def model (j : ℝ) : Family := fun E => W 0 (j*E)
def unitRatio : Family := fun _ _ => 1

variable {j r : ℝ}

theorem derivative (hr : 2 < r) (j E : ℝ) :
    deriv (model j E) r = j*E/r^2 := by
  rw [model,(ExteriorField.derivative hr _ _).deriv]
  simp [ExteriorField.first]

theorem continuum (hj : 0 < j) : Setup 2 (model j) unitRatio := by
  constructor
  · norm_num
  · intros; simp [model,W]
  · intro r hr
    refine ⟨|1| + |j/r|,?_⟩
    intro e he
    have eq : model j e r = 1 - j/r*e := by unfold model W; ring
    rw [eq]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg he.1]
    exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) he.2)
  · intro r hr
    have eq : (fun e => model j e r) = (fun e => 1 + (-j/r)*e) := by
      funext e
      unfold model W
      ring
    rw [eq]
    exact ResponseLaw.free zero_lt_one _ _
  · intro r hr
    exact (ExteriorField.derivative hr 0 (j*1)).differentiableAt
  · exact normalized _ _
  · exact fun _ _ => tendsto_const_nhds
  · exact fun _ _ => tendsto_const_nhds
  · intro e _ r hr s hs
    have : 0 < r := by linarith
    have : 0 < s := by linarith
    unfold charge unitRatio
    rw [derivative hr,derivative hs]
    field_simp
  · refine ⟨3,by norm_num,?_⟩
    rw [derivative (by norm_num)]
    positivity

def ledger (j r : ℝ) : DimensionModels.Account UnitRange :=
  { book 0 r with memory := fun x => model j x.val r }

theorem free_scale (hj : j ∈ Set.Ioc (0:ℝ) 1) (hr : 2 < r) :
    Setup 2 (model j) unitRatio ∧ DimensionModels.Laws (ledger j r) ∧
    (∀ e ∈ UnitRange, 0 < model j e r) ∧ charge (model j) unitRatio 1 r = j := by
  have hp : 0 < r := by linarith
  refine ⟨continuum hj.1,?_,?_,?_⟩
  · have h := operational (by norm_num [UnitRange] : (0:ℝ) ∈ UnitRange) hr
    refine ⟨?_,h.positive,h.shares,h.conservation,h.relational⟩
    intro x y he
    refine ⟨trivial,rfl,?_⟩
    change x.val ≠ y.val at he
    change W 0 (j*x.val) r ≠ W 0 (j*y.val) r
    simp only [W,zero_mul,zero_div,add_zero]
    intro eq
    exact he (mul_left_cancel₀ hj.1.ne' ((div_left_inj₀ hp.ne').mp (sub_right_inj.mp eq)))
  · intro e he
    exact (bounds (E:=j*e) (by norm_num [UnitRange] : (0:ℝ) ∈ UnitRange) hr
      ⟨mul_nonneg hj.1.le he.1,(mul_le_of_le_one_left he.1 hj.2).trans he.2⟩).1
  · unfold charge unitRatio
    rw [derivative hr]
    field_simp

def trial : Family := fun E => W (1/4) E
def conversion : Family := fun e t => (1 - e/(2*t))⁻¹

theorem limits :
    (∀ r > 2, Tendsto (fun e => conversion e r) (𝓝[>] 0) (𝓝 1)) ∧
    (∀ e, Tendsto (conversion e) atTop (𝓝 1)) := by
  constructor
  · intro r hr
    have h : ContinuousAt (fun e => conversion e r) 0 := by
      unfold conversion
      have : 0 < r := by linarith
      fun_prop (disch := norm_num)
    simpa [conversion] using (h.continuousWithinAt (s:=Set.Ioi 0)).tendsto
  · intro e
    have h : Tendsto (fun t : ℝ => e/2/t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have g := ((tendsto_const_nhds (x:=(1:ℝ))).sub h).inv₀ (by norm_num)
    unfold conversion
    simpa only [sub_zero,inv_one,div_div] using g

theorem one_load :
    (∀ r > 2, DimensionModels.Laws (book (1/4) r) ∧
      ResponseLaw.test (fun e => trial e r) 1 0 ∧
      charge trial conversion 1 r = 1 ∧ trial 1 r * (conversion 1 r)^2 = 1) ∧
    ¬ Shell.Exterior 2 (trial 1) ∧
    charge trial conversion (1/2) 3 = 5/11 ∧
    charge trial conversion (1/2) 6 = 11/23 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro r hr
    have pos : 0 < r := by linarith
    have ne : 0 < 2*r - 1 := by linarith
    have sn : 0 < 1 - 1/(2*r) := by
      apply sub_pos.mpr
      exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
    refine ⟨operational (by norm_num [UnitRange]) hr,split_test hr _,?_,?_⟩
    · unfold charge trial conversion
      rw [(ExteriorField.derivative hr _ _).deriv]
      unfold ExteriorField.first
      field_simp
      ring
    · unfold trial conversion W
      rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ sn.ne')]
      ring
  · rw [trial,Cases.layers]
    norm_num
  · unfold charge trial conversion
    rw [(ExteriorField.derivative (by norm_num : (2:ℝ) < 3) _ _).deriv]
    norm_num [ExteriorField.first]
  · unfold charge trial conversion
    rw [(ExteriorField.derivative (by norm_num : (2:ℝ) < 6) _ _).deriv]
    norm_num [ExteriorField.first]

end Tests
