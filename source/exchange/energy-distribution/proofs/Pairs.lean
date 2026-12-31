import RouteGrouping

/-! Two genuine nonnegative recipients, each promised half a unit.
Binary splits always pass, while three equal sources miss both budgets. -/
noncomputable section
namespace Pairs
open Set

def first (x : ℝ) : ℝ := x^2*(3-2*x)/2
def other (x : ℝ) : ℝ := x - first x

theorem feasible {x : ℝ} (hx : x ∈ Icc 0 1) :
    0 ≤ first x ∧ 0 ≤ other x ∧ first x+other x=x := by
  have g : 0 ≤ 3-2*x := by linarith [hx.2]
  have p := hx.1
  refine ⟨by unfold first; positivity, ?_, by unfold other; ring⟩
  have eq : other x = x*((x-3/4)^2+7/16) := by unfold other first; ring
  rw [eq]
  positivity

theorem binary (x : ℝ) :
    first x + first (1-x) = 1/2 ∧ other x + other (1-x) = 1/2 := by
  unfold other first
  constructor <;> ring

theorem thirds :
    3*first (1/3)=7/18 ∧ 3*other (1/3)=11/18 ∧
    ¬ RouteGrouping.Tests 1 (1/2) first := by
  refine ⟨by norm_num [first],by norm_num [other,first],?_⟩
  intro t
  have e := t.three (1/3) (1/3) (1/3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [first] at e
end Pairs
