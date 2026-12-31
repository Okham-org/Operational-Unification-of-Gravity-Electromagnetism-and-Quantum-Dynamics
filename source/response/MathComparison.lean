import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
Conditional comparison of real leading coefficients and arithmetic volumes.
No existence of curves, comparison of L-functions or identification of
canonical heights is asserted by these algebraic tests.
-/
noncomputable section
namespace MathComparison
open Matrix

/-- In rank two the same mixed difference used in the response tests
recovers twice the off-diagonal entry of the symmetric pairing. -/
def height (a b c x y : ℝ) := a*x^2 + 2*b*x*y + c*y^2

def mixed (a b c x y : ℝ) :=
  height a b c (x+1) (y+1) - height a b c (x+1) y -
    height a b c x (y+1) + height a b c x y

theorem polarization (a b c x y : ℝ) :
    mixed a b c x y = 2*b ∧
    height a b c 1 0 * height a b c 0 1 - (mixed a b c x y / 2)^2 =
      (!![a,b;b,c] : Matrix (Fin 2) (Fin 2) ℝ).det := by
  simp [mixed,height,Matrix.det_fin_two]
  constructor <;> ring

/-- Determinant-one up to sign preserves the regulator. A determinant
of absolute value d instead multiplies it by d squared. -/
theorem coordinate {r : ℕ} (H M : Matrix (Fin r) (Fin r) ℝ) :
    (M.transpose * H * M).det = M.det^2 * H.det := by
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  ring

theorem same_basis {r : ℕ} (H M : Matrix (Fin r) (Fin r) ℝ) (u : M.det^2 = 1) :
    (M.transpose * H * M).det = H.det := by
  rw [coordinate,u,one_mul]

theorem scale {r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ) (t : ℝ) :
    (t • H).det = t^r * H.det := by
  rw [Matrix.det_smul,Fintype.card_fin]

/-- At fixed dimension and total rank the two calibration factors cancel.
Both lists refer to elliptic factors. -/
theorem cancel (A t : ℝ) (ranks : List ℕ) :
    (ranks.map (fun r => A*t^r)).prod = A^ranks.length * t^ranks.sum := by
  induction ranks with
  | nil => simp
  | cons r rs ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,List.sum_cons,ih,pow_succ,pow_add]
    ring

theorem balanced (A t : ℝ) (xs ys : List ℕ)
    (dim : xs.length = ys.length) (rank : xs.sum = ys.sum) :
    (xs.map (fun r => A*t^r)).prod = (ys.map (fun r => A*t^r)).prod := by
  rw [cancel,cancel,dim,rank]

/-- Ratios of leading coefficients to arithmetic predictions. For a
compatible triple of ranks r,0,1 the balanced comparison has the form
d * d₀^r = d₀ * d₁^r. It cannot itself set either anchor. -/
theorem relative_iff (d d₀ d₁ : ℝ) (r : ℕ) (nz : d₀ ≠ 0) :
    d * d₀^r = d₀ * d₁^r ↔ d = d₀ * (d₁/d₀)^r := by
  rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero _ nz)]

theorem anchors {d d₀ d₁ : ℝ} (r : ℕ)
    (comparison : d * d₀^r = d₀ * d₁^r) (low : d₀ = 1) (one : d₁ = 1) :
    d = 1 := by
  simpa only [low,one,one_pow,mul_one] using comparison

/-- Every equal-length, equal-rank product test passes. Rank zero is
also normalized correctly, but rank two has a fourfold error. -/
theorem counterexample :
    let d := fun r : ℕ => (2 : ℝ)^r
    (∀ xs ys : List ℕ, xs.length = ys.length → xs.sum = ys.sum →
      (xs.map d).prod = (ys.map d).prod) ∧ d 0 = 1 ∧ d 2 = 4 ∧ d 2 ≠ 1 := by
  intro d
  refine ⟨?_,by norm_num [d],by norm_num [d],by norm_num [d]⟩
  intro xs ys dim rank
  simpa only [d,one_mul] using balanced 1 2 xs ys dim rank

/-- The conductor-389 pattern. The leading-term quotient comparison
is a separate premise, beyond cancellation of the orders at the centre. -/
theorem rank_two {L L₀ L₁ B B₀ B₁ : ℝ}
    (h₀ : B₀ ≠ 0) (h₁ : B₁ ≠ 0)
    (comparison : L * L₀ / L₁^2 = B * B₀ / B₁^2)
    (zero : L₀ = B₀) (one : L₁ = B₁) : L = B := by
  rw [zero,one,div_left_inj₀ (pow_ne_zero _ h₁),mul_left_inj' h₀] at comparison
  exact comparison

/-- Absolute error in log units under separately bounded anchor and
comparison errors. Here n+1 is the target rank. -/
theorem error_bound (n : ℕ) (d a b ε η₀ η₁ : ℝ)
    (com : |d + n*a - (n+1)*b| ≤ ε) (u : |a| ≤ η₀) (v : |b| ≤ η₁) :
    |d| ≤ ε + n*η₀ + (n+1)*η₁ := by
  have x := mul_le_mul_of_nonneg_left u (show (0:ℝ) ≤ n by positivity)
  have y := mul_le_mul_of_nonneg_left v (show (0:ℝ) ≤ n+1 by positivity)
  rw [← abs_of_nonneg (show (0:ℝ) ≤ n by positivity),← abs_mul] at x
  rw [← abs_of_nonneg (show (0:ℝ) ≤ n+1 by positivity),← abs_mul] at y
  rw [abs_of_nonneg (show (0:ℝ) ≤ n by positivity)] at x
  rw [abs_of_nonneg (show (0:ℝ) ≤ n+1 by positivity)] at y
  simp only [abs_le] at *
  constructor <;> linarith

/-- Height intervals from the proof of Proposition 22.1, p. 168
    of the 25 December elliptic-curve preprint. The intervals, basis
    and arithmetic meaning are inputs. Only the enclosure is proved. -/
def reg (a c d : ℝ) := a*c - (a+c-d)^2 / 4

theorem enclosure {a c d : ℝ}
    (la : 0.324 < a) (ha : a < 0.36) (lc : 0.468 < c) (hc : c < 0.52)
    (ld : 0.677 < d) (hd : d < 0.74) :
    0.14832575 < reg a c d ∧ reg a c d < 0.1823 := by
  have monotone {x y z u v w : ℝ} (a : x < u) (b : y < v) (c : z < w)
      (i : x+u < 2*(y+z)) (j : y+v < 2*(u+z)) (k : z+w < 2*(u+v)) :
      reg x y z < reg u v w := by
    have h₁ := mul_pos (sub_pos.mpr a) (sub_pos.mpr i)
    have h₂ := mul_pos (sub_pos.mpr b) (sub_pos.mpr j)
    have h₃ := mul_pos (sub_pos.mpr c) (sub_pos.mpr k)
    unfold reg
    linarith only [h₁,h₂,h₃]
  have lower := monotone la lc ld (by linarith) (by linarith) (by linarith)
  have upper := monotone ha hc hd (by linarith) (by linarith) (by linarith)
  norm_num [reg] at lower upper ⊢
  exact ⟨lower, upper⟩

end MathComparison
