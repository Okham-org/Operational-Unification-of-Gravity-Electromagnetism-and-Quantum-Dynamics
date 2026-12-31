import Thermal
import Mathlib.Tactic.LinearCombination

/-! A scalar midpoint exchange. The capacity, state variable and physical
meaning of the two balances must be specified for each application. -/
namespace TwoStore
variable {A B a x y u v r s d : ℝ}

theorem balances
    (left : A * (u-x) = -a * ((x-y + (u-v))/2))
    (right : B * (v-y) = a * ((x-y + (u-v))/2)) :
    A*u+B*v = A*x+B*y ∧
    (A*x^2+B*y^2)/2 - (A*u^2+B*v^2)/2 = a*((x-y + (u-v))/2)^2 := by
  constructor
  · linear_combination left + right
  · linear_combination -(u+x)/2 * left - (v+y)/2 * right

theorem contrast (p : 0 < A) (q : 0 < B) (t : 0 ≤ a)
    (rate : r = a * (1/A + 1/B))
    (left : A * (u-x) = -a * ((x-y + (u-v))/2))
    (right : B * (v-y) = a * ((x-y + (u-v))/2)) :
    u-v = (2-r)/(2+r) * (x-y) := by
  have hr : 0 ≤ r := rate.symm ▸ mul_nonneg t (by positivity)
  rw [div_mul_eq_mul_div, eq_div_iff (by linarith : 2+r ≠ 0),rate]
  field_simp
  linear_combination 2*B * left - 2*A * right

theorem order_iff (hr : 0 ≤ r) (hd : d ≠ 0) :
    0 ≤ d * ((2-r)/(2+r)*d) ↔ r ≤ 2 := by
  rw [show d * ((2-r)/(2+r)*d) = (2-r) * (d^2 / (2+r)) by ring,
    mul_nonneg_iff_of_pos_right (by positivity)]
  exact sub_nonneg

/-- The factor left after dividing the loss by the reduced capacity
and by the squared initial contrast. -/
theorem loss_formula (p : 0 < A) (q : 0 < B) (t : 0 ≤ a)
    (rate : r = a * (1/A + 1/B))
    (left : A * (u-x) = -a * ((x-y + (u-v))/2))
    (right : B * (v-y) = a * ((x-y + (u-v))/2)) :
    (A*x^2+B*y^2)/2 - (A*u^2+B*v^2)/2 =
      (A*B/(A+B)) * (x-y)^2 * (4*r/(2+r)^2) := by
  have hr : 0 ≤ r := rate.symm ▸ mul_nonneg t (by positivity)
  have link : a*(A+B) = A*B*r := by rw [rate]; field_simp; ring
  rw [(balances left right).2, contrast p q t rate left right]
  field_simp
  linear_combination 16*(x-y)^2 * link

theorem same_loss_iff (p : 0 ≤ r) (q : 0 ≤ s) :
    4*r/(2+r)^2 = 4*s/(2+s)^2 ↔ r = s ∨ r*s = 4 := by
  rw [div_eq_div_iff (by positivity) (by positivity), ← sub_eq_zero,
    show 4*r*(2+s)^2 - 4*s*(2+r)^2 = 4*(r-s)*(4-r*s) by ring,
    mul_eq_zero, mul_eq_zero]
  simp [sub_eq_zero, eq_comm (a := (4 : ℝ))]

/-- At fixed coupling and capacities, repeat from the same initial state.
The second observation is made with half the time step. -/
theorem half_step_identifies (p : 0 ≤ r) (q : 0 ≤ s)
    (full : 4*r/(2+r)^2 = 4*s/(2+s)^2)
    (half : 4*(r/2)/(2+r/2)^2 = 4*(s/2)/(2+s/2)^2) : r = s := by
  rcases (same_loss_iff p q).mp full with e | e
  · exact e
  rcases (same_loss_iff (by positivity : 0 ≤ r/2) (by positivity : 0 ≤ s/2)).mp half with h | h
  · linarith
  · exfalso
    linarith

theorem order_identifies (p : 0 ≤ r) (q : 0 ≤ s)
    (loss : 4*r/(2+r)^2 = 4*s/(2+s)^2)
    (sign : r ≤ 2 ↔ s ≤ 2) : r = s := by
  rcases (same_loss_iff p q).mp loss with e | e
  · exact e
  by_cases hr : r ≤ 2
  · have hs := sign.mp hr
    have rr : 2 ≤ r := by nlinarith
    have ss : 2 ≤ s := by nlinarith
    linarith
  · have hs := mt sign.mpr hr
    nlinarith

theorem two_runs :
    (2-1:ℝ)/(2+1)*3 = 1 ∧ (2-4:ℝ)/(2+4)*3 = -1 ∧
    (9:ℝ)/2*(4*1/(2+1)^2) = 2 ∧ (9:ℝ)/2*(4*4/(2+4)^2) = 2 ∧
    (9:ℝ)/2*(4*(1/2)/(2+1/2)^2) = 36/25 ∧
    (9:ℝ)/2*(4*2/(2+2)^2) = 9/4 := by norm_num

/-- Repeating at the original rate cannot distinguish the two branches
using any of the successive quadratic losses. -/
theorem repeated_loss (p : 0 ≤ r) (q : 0 ≤ s)
    (loss : 4*r/(2+r)^2 = 4*s/(2+s)^2) (n : ℕ) :
    (((2-r)/(2+r))^2)^n * (4*r/(2+r)^2) =
    (((2-s)/(2+s))^2)^n * (4*s/(2+s)^2) := by
  have iden (t : ℝ) (h : 0 ≤ t) :
      ((2-t)/(2+t))^2 = 1 - 2*(4*t/(2+t)^2) := by
    field_simp
    ring
  rw [iden r p, iden s q, loss]

/-- Every input has a midpoint step. This makes the loss predictions
available for all nonnegative rates, on either side of the threshold. -/
theorem exists_step (p : 0 < A) (q : 0 < B) (t : 0 ≤ a) (x y : ℝ) :
    ∃ u v : ℝ, A * (u-x) = -a * ((x-y + (u-v))/2) ∧
                B * (v-y) = a * ((x-y + (u-v))/2) := by
  let m := (x-y) / (1 + a/2 * (1/A + 1/B))
  have h : m * (1 + a/2 * (1/A + 1/B)) = x-y :=
    div_mul_cancel₀ _ (by positivity)
  have mid : (x-y + (x-a*m/A-(y+a*m/B)))/2 = m := by
    simp only [div_eq_mul_inv] at h ⊢
    linear_combination -h
  refine ⟨x-a*m/A, y+a*m/B, ?_⟩
  rw [mid]
  constructor <;> field_simp <;> ring

end TwoStore
