import LedgerBalance

/-!
Conserved nonnegative shares always admit a transport plan if all pairs are
available. The diagonal is retained energy. Such a plan need not describe the
physical route or respect a prescribed interaction graph.
-/
noncomputable section
namespace LedgerBalance
open Finset
variable {X I : Type*} [Fintype I] [DecidableEq I]

def plan (E : X → I → ℝ) (x y : X) (i j : I) : ℝ :=
  E x i * E y j / energy E univ x

omit [DecidableEq I] in
theorem plan_margins {E : X → I → ℝ} {x y : X}
    (h : energy E univ y = energy E univ x) (hp : 0 < energy E univ x) (i : I) :
    (∑ j, plan E x y i j) = E x i ∧ (∑ j, plan E x y j i) = E y i := by
  unfold plan
  simp only [div_eq_mul_inv]
  rw [← sum_mul, ← sum_mul, ← mul_sum, ← sum_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]
  change E x i * energy E univ y / energy E univ x = E x i ∧
    energy E univ x * E y i / energy E univ x = E y i
  rw [h, div_eq_iff hp.ne', div_eq_iff hp.ne']
  exact ⟨rfl, mul_comm _ _⟩

theorem admits_plan {E : X → I → ℝ} {x y : X}
    (hx : ∀ i, 0 ≤ E x i) (hy : ∀ i, 0 ≤ E y i) (hp : 0 < energy E univ x) :
    energy E univ y = energy E univ x ↔
      ∃ J : I → I → ℝ, (∀ i j, 0 ≤ J i j) ∧ Balanced E J x y := by
  constructor
  · intro h
    refine ⟨plan E x y, fun i j => div_nonneg (mul_nonneg (hx i) (hy j)) hp.le, ?_⟩
    intro i
    rw [sum_sub_distrib, (plan_margins h hp i).1, (plan_margins h hp i).2]
  · rintro ⟨J, _, h⟩
    exact isolated h

/-- An arbitrary finite nonempty family of channels, with all nonnegative
splits of the same positive budget available. A known total determines a
linear reading on the full simplex exactly when all channel gains coincide. -/
theorem finite_channels {B : ℝ} (hb : 0 < B) (w : I → ℝ) (o : I) :
    (∃ z : ℝ, ∀ c : I → ℝ, (∀ i, 0 ≤ c i) → (∑ i, c i) = B →
      (∑ i, w i * c i) = z) ↔ ∀ i, w i = w o := by
  constructor
  · rintro ⟨z, hz⟩
    have H (j : I) : w j * B = z := by
      have g := hz (fun i => if i = j then B else 0)
        (fun i => by split <;> first | exact hb.le | exact le_rfl) (by simp)
      simpa [mul_ite] using g
    intro i
    exact mul_right_cancel₀ hb.ne' ((H i).trans (H o).symm)
  · intro hw
    refine ⟨w o * B, ?_⟩
    intro c _ he
    rw [← he, mul_sum]
    exact sum_congr rfl fun i _ => congrArg (· * c i) (hw i)

end LedgerBalance
