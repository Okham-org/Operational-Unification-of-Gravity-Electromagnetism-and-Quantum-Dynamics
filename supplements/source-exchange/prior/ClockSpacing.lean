import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Visibility of a coherent balanced two-level clock with constant offset.
    The input rate at radius ratio b is ω(√b - 1). The lapse law itself
    and the physical preparation are assumptions of this module. -/
noncomputable section
namespace ClockSpacing
open Real

def V (a δ T : ℝ) := |cos ((a*T + δ)/2)|
def P (a : ℝ) := 2*π/a
def rate (ω b : ℝ) := ω*(√b - 1)

/-- A spacing measured from a zero to the very next zero. -/
def Gap (f : ℝ → ℝ) (T p : ℝ) : Prop :=
  f T = 0 ∧ 0 < p ∧ f (T+p) = 0 ∧ ∀ s, 0 < s → s < p → f (T+s) ≠ 0

variable {a δ T p : ℝ}

theorem visibility_period (ha : 0 < a) (δ : ℝ) :
    Function.Periodic (V a δ) (P a) := by
  intro t
  have shift : (a*(t+P a)+δ)/2 = (a*t+δ)/2 + π := by
    unfold P
    field_simp
    ring
  unfold V
  rw [shift,cos_add_pi,abs_neg]

theorem zeros_after (ha : 0 < a) (δ start : ℝ) :
    ∃ t, start < t ∧ V a δ t = 0 := by
  let t₀ := (π-δ)/a
  have z : V a δ t₀ = 0 := by
    unfold V
    have e : (a*t₀+δ)/2 = π/2 := by
      dsimp [t₀]
      field_simp
      ring
    rw [e,cos_pi_div_two,abs_zero]
  have hp : 0 < P a := by unfold P; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt ((start-t₀)/P a)
  exact ⟨t₀ + n * P a, by linarith [(div_lt_iff₀ hp).mp hn],
    ((visibility_period ha δ).nat_mul n t₀).trans z⟩

theorem next_zero (ha : 0 < a) (z : V a δ T = 0) : Gap (V a δ) T (P a) := by
  refine ⟨z, by unfold P; positivity, (visibility_period ha δ T).trans z, ?_⟩
  intro s h0 hP
  unfold P at hP
  have hπ : a*s/2 < π := by linarith [(lt_div_iff₀ ha).mp hP]
  have hs := sin_pos_of_pos_of_lt_pi (by positivity) hπ
  unfold V at z ⊢
  have c := abs_eq_zero.mp z
  have nz : sin ((a*T+δ)/2) ≠ 0 := by
    intro h
    have one := sin_sq_add_cos_sq ((a*T+δ)/2)
    rw [h,c] at one
    norm_num at one
  rw [show (a*(T+s)+δ)/2 = (a*T+δ)/2 + a*s/2 by ring,cos_add,c,
    zero_mul,zero_sub,abs_neg]
  exact fun h => mul_ne_zero nz hs.ne' (abs_eq_zero.mp h)

theorem measured_gap (ha : 0 < a) (g : Gap (V a δ) T p) : p = P a := by
  have h := next_zero ha g.1
  rcases lt_trichotomy p (P a) with e|e|e
  · exact (h.2.2.2 _ g.2.1 e g.2.2.1).elim
  · exact e
  · exact (g.2.2.2 _ h.2.1 e h.2.2.1).elim

theorem rate_pos {ω b : ℝ} (hω : 0 < ω) (hb : 1 < b) : 0 < rate ω b := by
  apply mul_pos hω
  have hb' : 0 ≤ b := by linarith
  nlinarith [sq_sqrt hb',sqrt_nonneg b]

theorem ratio {ω δ₄ δ₉ t₄ t₉ p₄ p₉ : ℝ} (hω : 0 < ω)
    (g₄ : Gap (V (rate ω 4) δ₄) t₄ p₄)
    (g₉ : Gap (V (rate ω 9) δ₉) t₉ p₉) : p₄ / p₉ = 2 := by
  rw [measured_gap (rate_pos hω (by norm_num : (1:ℝ) < 4)) g₄,
      measured_gap (rate_pos hω (by norm_num : (1:ℝ) < 9)) g₉]
  have f : √4 = (2:ℝ) := (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have n : √9 = (3:ℝ) := (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  unfold P rate
  rw [f,n]
  norm_num
  field_simp

end ClockSpacing
#print axioms ClockSpacing.zeros_after
#print axioms ClockSpacing.ratio
