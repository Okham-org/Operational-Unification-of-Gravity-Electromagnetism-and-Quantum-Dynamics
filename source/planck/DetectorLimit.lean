import ResolutionAccount
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-! A single halving step, with an absolute threshold on the energy gained
by the observer. The compactness condition is an additional physical input.
The length x is the initial reading. The model applies the condition there. -/
noncomputable section
namespace DetectorLimit
open ResolutionAccount

def factor : ℝ := 3+2*Real.sqrt 2
def optimum (x : Length) : ℝ := x.val / Real.sqrt 2

theorem factor_pos : 0 < factor := by unfold factor; positivity

theorem optimum_pos (x : Length) : 0 < optimum x :=
  div_pos x.property (by positivity)

theorem split_denominator (L : ℝ) (x : Length) :
    (L+x.val)*(2*L+x.val) = factor*L*x.val + (Real.sqrt 2*L-x.val)^2 := by
  unfold factor
  linear_combination -(L^2) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem maximum {E L : ℝ} (he : 0 < E) (hl : 0 < L) (x : Length) :
    gain E L x ≤ E/factor := by
  have hx := x.property
  rw [exchange hl,div_le_div_iff₀ (by positivity) factor_pos,split_denominator]
  have h := mul_nonneg he.le (sq_nonneg (Real.sqrt 2*L-x.val))
  linarith

theorem reached (E : ℝ) (x : Length) : gain E (optimum x) x = E/factor := by
  have hl := optimum_pos x
  have hx := x.property
  have hs : Real.sqrt 2 * optimum x = x.val := by
    unfold optimum
    exact mul_div_cancel₀ _ (by positivity)
  rw [exchange hl,div_eq_div_iff (by positivity) factor_pos.ne',split_denominator,hs,sub_self]
  ring

theorem visible_iff {E ε : ℝ} (he : 0 < E) (x : Length) :
    (∃ L : ℝ, 0 < L ∧ (book E L ε).detected x (half x)) ↔ factor*ε ≤ E := by
  constructor
  · rintro ⟨L,hl,h⟩
    exact (le_div_iff₀' factor_pos).mp (le_trans h.2 (maximum he hl x))
  · intro h
    exact ⟨_,optimum_pos x,rfl,by rw [reached]; exact (le_div_iff₀' factor_pos).mpr h⟩

def feasible (G f c b ε : ℝ) (x : Length) : Prop :=
  ∃ E L : ℝ, 0 < E ∧ 0 < L ∧ 2*G*f*E < c^4*b*x.val ∧
    DimensionModels.Laws (book E L ε) ∧ (book E L ε).detected x (half x)

theorem criterion {G f c b ε : ℝ} (hg : 0 < G) (hf : 0 < f) (ht : 0 < ε)
    (x : Length) :
    feasible G f c b ε x ↔ factor*2*G*f*ε < c^4*b*x.val := by
  have h : factor*2*G*f*ε = 2*G*f*(factor*ε) := by ring
  rw [h]
  constructor
  · rintro ⟨E,L,he,hl,ha,_,hd⟩
    have low := (visible_iff (ε := ε) he x).mp ⟨L,hl,hd⟩
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left low (by positivity)) ha
  · intro ha
    have he := mul_pos factor_pos ht
    obtain ⟨L,hl,hd⟩ := (visible_iff (ε := ε) he x).mpr le_rfl
    exact ⟨_,L,he,hl,ha,laws he hl ε,hd⟩

theorem cutoff {G f c b ε : ℝ} (hg : 0 < G) (hf : 0 < f) (hc : 0 < c)
    (hb : 0 < b) (ht : 0 < ε) (x : Length) :
    feasible G f c b ε x ↔ (3+2*Real.sqrt 2)*2*G*f*ε/(c^4*b) < x.val := by
  rw [criterion hg hf ht,div_lt_iff₀' (by positivity)]
  rfl

/-- If the threshold is allowed to vary across instruments, the same
compactness test permits some positive threshold at every initial length. -/
theorem variable_threshold {G f c b : ℝ} (hg : 0 < G) (hf : 0 < f)
    (hc : 0 < c) (hb : 0 < b) (x : Length) :
    ∃ ε : ℝ, 0 < ε ∧ feasible G f c b ε x := by
  have hx := x.property
  have hp := factor_pos
  let R := c^4*b*x.val
  let ε := R/(2*(factor*2*G*f))
  have hr : 0 < R := by unfold R; positivity
  have ht : 0 < ε := by unfold ε; positivity
  refine ⟨ε,ht,(criterion hg hf ht x).mpr ?_⟩
  have h : factor*2*G*f*ε = R/2 := by unfold ε; field_simp
  rw [h]
  exact div_lt_self hr one_lt_two

/-- An inverse-length requirement on the *gained* energy changes a
threshold-dependent length into a multiple of the Planck scale squared.
It is an extra requirement, distinct from a phase cost on the total energy. -/
theorem inverse_cost {G f c b h κ : ℝ} (hg : 0 < G) (hf : 0 < f) (hc : 0 < c)
    (hb : 0 < b) (hh : 0 < h) (hk : 0 < κ) (x : Length) :
    feasible G f c b (κ*h*c/x.val) x ↔
      (2*factor*f*κ/b)*(h*G/c^3) < x.val^2 := by
  have hx := x.property
  rw [criterion hg hf (by positivity)]
  field_simp

end DetectorLimit
