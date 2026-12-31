import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Basic.Real.Basic

/-! A deliberately inconsistent data set. Two equatorial preparations share
P = -56 and 1 + k² + p² = 14. They differ in p and k². The same signed
initial scale slope is a testable restriction, not an operational axiom. -/
noncomputable section
namespace JointConflict

def first (L : ℝ) := 196*(2-L)^2
def second (L : ℝ) := 196*(-1-L)^2
def traceSlope (L : ℝ) := 12*L^2
def admissible (L κ : ℝ) := 0 < κ ∧ L^2=28*κ ∧ traceSlope L=336*κ

theorem predict (L : ℝ) : (second L - first L + 588) / 1176 = L := by
  unfold first second
  ring

theorem all_pairs :
    (∃ L κ, admissible L κ ∧ first L=196 ∧ second L=784) ∧
    (∃ L κ, admissible L κ ∧ first L=196 ∧ traceSlope L=108) ∧
    (∃ L κ, admissible L κ ∧ second L=784 ∧ traceSlope L=108) := by
  refine ⟨⟨1,1/28,?_⟩,⟨3,9/28,?_⟩,⟨-3,9/28,?_⟩⟩ <;>
    norm_num [admissible,first,second,traceSlope]

theorem no_triple : ¬ ∃ L, first L=196 ∧ second L=784 ∧ traceSlope L=108 := by
  rintro ⟨L,ha,hb,hc⟩
  have he := predict L
  rw [ha,hb] at he
  rw [← he] at hc
  norm_num [traceSlope] at hc

theorem robust (L : ℝ) (ha : |first L-196| ≤ 98) (hb : |second L-784| ≤ 98) :
    5/6 ≤ L ∧ L ≤ 7/6 ∧ traceSlope L ≤ 49/3 := by
  obtain ⟨ha1,ha2⟩ := abs_le.mp ha
  obtain ⟨hb1,hb2⟩ := abs_le.mp hb
  have hl : 5/6 ≤ L := by linarith [predict L]
  have hu : L ≤ 7/6 := by linarith [predict L]
  refine ⟨hl,hu,?_⟩
  unfold traceSlope
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 7/6+L by linarith)]

theorem inconsistent (L : ℝ) (ha : |first L-196| ≤ 98) (hb : |second L-784| ≤ 98)
    (hc : |traceSlope L-108| ≤ 10) : False := by
  linarith [(robust L ha hb).2.2,(abs_le.mp hc).1]

theorem release_branch :
    ∃ La Lb κ, admissible La κ ∧ admissible Lb κ ∧ first La = 196 ∧ second Lb = 784 ∧
    traceSlope La = 108 ∧ traceSlope Lb = 108 ∧ La ≠ Lb := by
  exact ⟨3,-3,9/28,by norm_num [first,second,traceSlope,admissible]⟩

theorem positive_control :
    ∃ L κ, admissible L κ ∧ first L = 196 ∧ second L = 784 ∧ traceSlope L = 12 :=
  ⟨1,1/28,by norm_num [admissible,first,second,traceSlope]⟩
end JointConflict
