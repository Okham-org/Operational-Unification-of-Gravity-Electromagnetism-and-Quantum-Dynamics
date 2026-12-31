import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Preparation i initially feeds only channel i. Off-diagonal outputs use a
common vector of relative receiver weights with a separate scale per row.
The converse normalizes the positive weights. The additional physical bound
on each row scale must be checked independently for a given energy budget.
-/
noncomputable section
namespace Cycle

variable {y12 y13 y21 y23 y31 y32 k1 k2 k3 p1 p2 p3 : ℝ}

theorem product (h12 : y12 = k1*p2) (h13 : y13 = k1*p3)
    (h21 : y21 = k2*p1) (h23 : y23 = k2*p3)
    (h31 : y31 = k3*p1) (h32 : y32 = k3*p2) :
    y12*y23*y31 = y13*y21*y32 := by
  rw [h12,h13,h21,h23,h31,h32]
  ring

theorem predict_iff (h : y13*y21 ≠ 0) :
    y12*y23*y31 = y13*y21*y32 ↔ y32 = y12*y23*y31 / (y13*y21) := by
  rw [eq_div_iff h, mul_comm y32, eq_comm]

theorem held_out (h : y13*y21 ≠ 0)
    (h12 : y12 = k1*p2) (h13 : y13 = k1*p3) (h21 : y21 = k2*p1)
    (h23 : y23 = k2*p3) (h31 : y31 = k3*p1) :
    k3*p2 = y12*y23*y31 / (y13*y21) :=
  (predict_iff h).mp (product h12 h13 h21 h23 h31 rfl)

def PositiveFit (y12 y13 y21 y23 y31 y32 : ℝ) : Prop :=
  ∃ k1 k2 k3 p1 p2 p3 : ℝ,
    0 < k1 ∧ 0 < k2 ∧ 0 < k3 ∧ 0 < p1 ∧ 0 < p2 ∧ 0 < p3 ∧
    p1+p2+p3 = 1 ∧
    y12 = k1*p2 ∧ y13 = k1*p3 ∧ y21 = k2*p1 ∧
    y23 = k2*p3 ∧ y31 = k3*p1 ∧ y32 = k3*p2

/-- All factors are reconstructed from the first five readings. -/
theorem positive_iff (h12 : 0 < y12) (h13 : 0 < y13) (h21 : 0 < y21)
    (h23 : 0 < y23) (h31 : 0 < y31) :
    PositiveFit y12 y13 y21 y23 y31 y32 ↔ y12*y23*y31 = y13*y21*y32 := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,a,b,c,d,e,f⟩
    exact product a b c d e f
  · intro test
    let D := y21*y13 + y12*y23 + y13*y23
    have hD : 0 < D := by unfold D; positivity
    let a := D/y23
    let b := D/y13
    let c := y31*D/(y21*y13)
    let u := y21*y13/D
    let v := y12*y23/D
    let w := y13*y23/D
    have hsum : u+v+w = 1 := by
      unfold u v w
      rw [← add_div, ← add_div]
      exact div_self hD.ne'
    have ea : y12 = a*v := by unfold a v; field_simp
    have eb : y13 = a*w := by unfold a w; field_simp
    have ec : y21 = b*u := by unfold b u; field_simp
    have ed : y23 = b*w := by unfold b w; field_simp
    have ee : y31 = c*u := by unfold c u; field_simp
    have hn := (mul_pos h13 h21).ne'
    have ef : y32 = c*v :=
      ((predict_iff hn).mp test).trans (held_out hn ea eb ec ed ee).symm
    exact ⟨a,b,c,u,v,w,div_pos hD h23,div_pos hD h13,
      div_pos (mul_pos h31 hD) (mul_pos h21 h13),
      div_pos (mul_pos h21 h13) hD,div_pos (mul_pos h12 h23) hD,
      div_pos (mul_pos h13 h23) hD,hsum,ea,eb,ec,ed,ee,ef⟩

end Cycle
