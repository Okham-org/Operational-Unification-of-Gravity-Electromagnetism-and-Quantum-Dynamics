import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Lectura de fase, contador discreto y muestreo. Los ángulos están en radianes.
La variable de recorrido u es un número real. -/
namespace Principios
open Real
noncomputable section

def clock (n : ℤ) (φ : ℝ) : ℝ := n + φ / (2 * π)
def wrap (φ : ℝ) : ℝ := 2 * π * Int.fract (φ / (2 * π))

/-- La cuenta de ciclos se recupera incluso en la frontera φ = 0. -/
theorem clock_floor (n : ℤ) {φ : ℝ} (h : 0 ≤ φ) (k : φ < 2 * π) :
    ⌊clock n φ⌋ = n := by
  have hp : 0 < 2 * π := by positivity
  have h₁ := div_nonneg h hp.le
  have h₂ : φ / (2 * π) < 1 := (div_lt_one hp).mpr k
  unfold clock
  rw [Int.floor_eq_iff]
  exact ⟨le_add_of_nonneg_right h₁, add_lt_add_right h₂ _⟩

theorem clock_phase (n : ℤ) {φ : ℝ} (h : 0 ≤ φ) (k : φ < 2 * π) :
    2 * π * Int.fract (clock n φ) = φ := by
  rw [Int.fract, clock_floor n h k, clock, add_sub_cancel_left]
  exact mul_div_cancel₀ _ (by positivity)

/-- Una escala constante convierte diferencias de ciclos en diferencias de lecturas. -/
theorem calibration (T offset a b : ℝ) :
    (offset + T * b) - (offset + T * a) = T * (b - a) := by ring

theorem pulses_per_cycle : (10 : ℝ) / 1 = 20 / 2 := by norm_num

theorem counter_example :
    ⌊(99 : ℝ) / 100⌋ = 0 ∧ ⌊(101 : ℝ) / 100⌋ = 1 := by
  constructor <;> rw [Int.floor_eq_iff] <;> norm_num

/-- La entrada identidad es continua. El contador tiene un salto en cada entero. -/
theorem counter_discontinuous (n : ℤ) :
    ¬ ContinuousAt (fun x : ℝ => (⌊x⌋ : ℝ)) (n : ℝ) := by
  intro hc
  obtain ⟨δ, hd, h⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
  let x : ℝ := n - δ / 2
  have hx : dist x (n : ℝ) < δ := by
    rw [Real.dist_eq, abs_lt]
    unfold x
    constructor <;> linarith
  have ht := h hx
  simp only [Int.floor_intCast, Real.dist_eq, abs_lt] at ht
  have lt : ⌊x⌋ < n := by
    rw [Int.floor_lt]
    unfold x
    linarith
  have le : (⌊x⌋ : ℝ) + 1 ≤ n := by exact_mod_cast (Int.add_one_le_of_lt lt)
  linarith [ht.1]

theorem wrap_principal {φ : ℝ} (h : 0 ≤ φ) (k : φ < 2 * π) : wrap φ = φ := by
  have hp : 0 < 2 * π := by positivity
  rw [wrap, Int.fract_eq_self.mpr ⟨div_nonneg h hp.le, (div_lt_one hp).mpr k⟩]
  exact mul_div_cancel₀ _ hp.ne'

theorem wrap_periodic (φ : ℝ) (n : ℤ) :
    wrap (φ + 2 * π * n) = wrap φ := by
  have h : (φ + 2 * π * n) / (2 * π) = φ / (2 * π) + n := by
    field_simp
  rw [wrap, h, Int.fract_add_intCast, wrap]

def turn (u : ℝ) : ℝ := 2 * π * u
def still (_ : ℝ) : ℝ := 0
def endpoints (γ : ℝ → ℝ) : ℝ × ℝ := (wrap (γ 0), wrap (γ 1))
def middle (γ : ℝ → ℝ) : ℝ := wrap (γ (1 / 2))

theorem continuous_pair : Continuous still ∧ Continuous turn :=
  ⟨continuous_const, continuous_const.mul continuous_id⟩

theorem endpoint_collision :
    endpoints still = (0,0) ∧ endpoints turn = (0,0) := by
  simp [endpoints, still, turn, wrap, Real.pi_ne_zero]

theorem middle_separates : middle still = 0 ∧ middle turn = π := by
  have ht : turn (1 / 2) = π := by unfold turn; ring
  unfold middle
  rw [ht, wrap_principal pi_pos.le (by linarith [pi_pos])]
  simp [still, wrap]

end
end Principios
