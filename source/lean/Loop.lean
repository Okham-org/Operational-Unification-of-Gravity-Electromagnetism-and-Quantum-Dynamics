import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# An exact obstruction to a work potential on a loading rectangle

For the symmetric two-site linear response with diagonal entries 1 and
off-diagonal entries p in K, the field at the site being loaded is
u = -t - p y. Here t is its own load and y is the other load.
Assume that the marginal interaction work is exp(u) - 1. This is a separate
physical assumption. The proof uses only the four edges of the rectangle.
-/

namespace LoopStudy
noncomputable section

open Real Set

/-- At fixed load y on the other site, vary the present load t. -/
def marginal (p y t : ℝ) : ℝ := exp (-t - p * y) - 1

/-- Interaction work on a single edge, obtained by integration. -/
def edge (p y x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, marginal p y t

/-- Deposit x on the first site, then y on the other. Swapping the arguments
reverses the loading order since K is symmetric with equal diagonal entries. -/
def path (p x y : ℝ) : ℝ := edge p 0 x + edge p x y

theorem primitive (p y t : ℝ) :
    HasDerivAt (fun z : ℝ => -exp (-z - p * y) - z) (marginal p y t) t := by
  have h := ((((hasDerivAt_id' t).neg.sub_const (p*y)).exp).neg).sub (hasDerivAt_id' t)
  simpa only [marginal, mul_neg, mul_one, neg_neg] using! h

theorem marginal_continuous (p y : ℝ) : Continuous (marginal p y) := by
  unfold marginal
  fun_prop

theorem edge_formula (p y x : ℝ) :
    edge p y x = exp (-(p*y)) * (1 - exp (-x)) - x := by
  unfold edge
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => primitive p y t) ((marginal_continuous p y).intervalIntegrable 0 x)]
  rw [neg_zero, zero_sub, sub_zero, sub_eq_add_neg (-x), exp_add]
  ring

/-- Including the common local energy gives the total cited in the text. -/
theorem total_formula (p x y : ℝ) :
    path p x y + (x+y) = (1 - exp (-x)) + exp (-(p*x)) * (1 - exp (-y)) := by
  rw [path, edge_formula, edge_formula, mul_zero, neg_zero, exp_zero]
  ring

theorem diagonal_paths (x y : ℝ) : path 0 x y = path 0 y x := by
  simp only [path, edge_formula, zero_mul, neg_zero, exp_zero]
  ring

/-- A potential on the rectangle needs only continuous coordinate sections
and the specified derivatives in the interiors of those sections. -/
def HasMarginals (p x y : ℝ) (W : ℝ → ℝ → ℝ) : Prop :=
  (∀ v ∈ Icc 0 y, ContinuousOn (fun t => W t v) (Icc 0 x) ∧
    ∀ t ∈ Ioo 0 x, HasDerivAt (fun z => W z v) (marginal p v t) t) ∧
  (∀ u ∈ Icc 0 x, ContinuousOn (W u) (Icc 0 y) ∧
    ∀ t ∈ Ioo 0 y, HasDerivAt (W u) (marginal p u t) t)

theorem edge_from_potential {p y x : ℝ} {w : ℝ → ℝ} (hx : 0 ≤ x)
    (h : ContinuousOn w (Icc 0 x) ∧
      ∀ t ∈ Ioo 0 x, HasDerivAt w (marginal p y t) t) :
    edge p y x = w x - w 0 := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx h.1 h.2
    ((marginal_continuous p y).intervalIntegrable 0 x)

theorem path_independent {p x y : ℝ} {W : ℝ → ℝ → ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : HasMarginals p x y W) : path p x y = path p y x := by
  have first := edge_from_potential hx (h.1 0 (left_mem_Icc.mpr hy))
  have second := edge_from_potential hy (h.2 x (right_mem_Icc.mpr hx))
  have third := edge_from_potential hy (h.2 0 (left_mem_Icc.mpr hx))
  have fourth := edge_from_potential hx (h.1 y (right_mem_Icc.mpr hy))
  unfold path
  rw [first, second, third, fourth]
  ring

def a : ℝ := 2 * log 2
def b : ℝ := 4 * log 2

theorem exact_totals :
    path (1/2) a b + (a+b) = 39/32 ∧ path (1/2) b a + (b+a) = 36/32 := by
  have ha : exp (-a) = 1/4 := by
    rw [a, two_mul, exp_neg, exp_add, exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hb : exp (-b) = 1/16 := by
    rw [show -b = -a + -a by unfold a b; ring, exp_add, ha]
    norm_num
  have hpa : exp (-(1/2*a)) = 1/2 := by
    rw [show -(1/2*a) = -log 2 by unfold a; ring, exp_neg,
      exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hpb : exp (-(1/2*b)) = 1/4 := by
    rw [show -(1/2*b) = -a by unfold a b; ring, ha]
  rw [total_formula, total_formula, ha, hb, hpa, hpb]
  norm_num

/-- The oriented loop follows the first loading order and returns along
the reverse of the second. The local energy increments cancel. -/
theorem exact_gap : path (1/2) a b - path (1/2) b a = 3/32 := by
  linarith only [exact_totals.1, exact_totals.2]

theorem no_work_potential : ¬∃ W : ℝ → ℝ → ℝ, HasMarginals (1/2) a b W := by
  rintro ⟨W, h⟩
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have heq := path_independent (by unfold a; linarith) (by unfold b; linarith) h
  have gap := exact_gap
  rw [heq, sub_self] at gap
  norm_num at gap

end
end LoopStudy
