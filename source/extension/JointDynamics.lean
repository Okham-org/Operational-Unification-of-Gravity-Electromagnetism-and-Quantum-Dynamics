import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Scalar consistency of a joint preparation, in the (u,z) area orientation.
Inputs: P = u' z' = -4mg, p = p₀, C = 1+k²+p², L = ℓ and R = dℛ/dβ at zero.
This file eliminates L and κ. It does not construct an Einstein solution or
establish that the local quantities can be measured independently.
-/
namespace JointDynamics
noncomputable section

def Data (P p C M J R L κ : ℝ) : Prop :=
  L^2 = 2*κ*C ∧ M = P*(p-L) ∧ 16*J = M^2 ∧ R = -6*κ*P

def Signed (P p C M J R : ℝ) : Prop :=
  ∃ L κ : ℝ, 0 ≤ κ ∧ Data P p C M J R L κ

def Unsigned (P p C J R : ℝ) : Prop :=
  ∃ M : ℝ, Signed P p C M J R

def A (P p C J R : ℝ) : ℝ := 3*(p*P)^2 + 48*J + C*P*R

variable {P p C M J R L κ : ℝ}

theorem scalePositive (p k : ℝ) : 0 < 1+k^2+p^2 := by positivity

theorem signedCriterion (hp : P ≠ 0) (hc : 0 < C) :
    Signed P p C M J R ↔ 3*(p*P-M)^2 + C*P*R = 0 ∧ 16*J = M^2 := by
  constructor
  · rintro ⟨l,c,_,hl,hm,hj,hr⟩
    refine ⟨?_,hj⟩
    rw [hm,hr]
    linear_combination 3*P^2 * hl
  · rintro ⟨hr,hj⟩
    let l := (p*P-M)/P
    have hl : l*P = p*P-M := div_mul_cancel₀ _ hp
    let c := l^2/(2*C)
    have hcl : l^2 = 2*c*C := by
      unfold c
      field_simp
    refine ⟨l,c,by unfold c; positivity, hcl, ?_, hj, ?_⟩
    · linear_combination hl
    · apply mul_left_cancel₀ (mul_ne_zero hc.ne' hp)
      rw [← hl] at hr
      linear_combination hr - 3*P^2 * hcl

theorem reconstructed (d : Data P p C M J R L κ) (hp : P ≠ 0) :
    L = (p*P-M)/P ∧ κ = -R/(6*P) := by
  obtain ⟨_,hm,_,hr⟩ := d
  rw [hm,hr]
  constructor <;> field_simp; ring

theorem linearCriterion (hp : P ≠ 0) (hc : 0 < C) :
    Signed P p C M J R ↔ A P p C J R = 6*(p*P)*M ∧ 16*J = M^2 := by
  rw [signedCriterion hp hc]
  unfold A
  constructor
  · rintro ⟨hr,hj⟩
    exact ⟨by linear_combination hr + 3*hj,hj⟩
  · rintro ⟨hr,hj⟩
    exact ⟨by linear_combination hr - 3*hj,hj⟩

theorem recoverArea (h : Signed P p C M J R) (hc : 0 < C) (hx : p*P ≠ 0) :
    M = A P p C J R / (6*(p*P)) := by
  have hp := right_ne_zero_of_mul hx
  rw [((linearCriterion hp hc).mp h).1]
  exact (mul_div_cancel_left₀ M (mul_ne_zero (by norm_num) hx)).symm

theorem unsignedCriterion (hp : P ≠ 0) (hc : 0 < C) :
    Unsigned P p C J R ↔ 0 ≤ J ∧ (A P p C J R)^2 = 576*(p*P)^2*J := by
  constructor
  · rintro ⟨m,hm⟩
    obtain ⟨he,hj⟩ := (linearCriterion hp hc).mp hm
    refine ⟨by nlinarith [sq_nonneg m], ?_⟩
    rw [he]
    linear_combination -36*(p*P)^2 * hj
  · rintro ⟨hj,he⟩
    by_cases hx : p*P = 0
    · rw [hx] at he
      have ha : A P p C J R = 0 := by nlinarith
      refine ⟨Real.sqrt (16*J),(linearCriterion hp hc).mpr ⟨?_,?_⟩⟩
      · rw [ha,hx]
        ring
      · exact (Real.sq_sqrt (by positivity)).symm
    · refine ⟨A P p C J R/(6*(p*P)),(linearCriterion hp hc).mpr ⟨?_,?_⟩⟩
      · rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hx)]
      · rw [div_pow,he]
        generalize hx' : p*P = d at *
        field_simp
        ring


theorem positiveCriterion (hp : P ≠ 0) (hc : 0 < C) :
    (∃ l c : ℝ, 0 < c ∧ Data P p C M J R l c) ↔
    P*R < 0 ∧ 3*(p*P-M)^2 + C*P*R = 0 ∧ 16*J = M^2 := by
  constructor
  · rintro ⟨l,c,hc',d⟩
    refine ⟨?_,(signedCriterion hp hc).mp ⟨l,c,hc'.le,d⟩⟩
    rw [d.2.2.2,show P*(-6*c*P) = -(6*c*P^2) by ring]
    exact neg_neg_of_pos (by positivity)
  · rintro ⟨hpr,h⟩
    obtain ⟨l,c,hc',d⟩ := (signedCriterion hp hc).mpr h
    refine ⟨l,c,lt_of_le_of_ne hc' ?_,d⟩
    rintro rfl
    simp [d.2.2.2] at hpr

theorem positiveUnsigned (hp : P ≠ 0) (hc : 0 < C) :
    (∃ m l c : ℝ, 0 < c ∧ Data P p C m J R l c) ↔
    P*R < 0 ∧ 0 ≤ J ∧ (A P p C J R)^2 = 576*(p*P)^2*J := by
  rw [← unsignedCriterion hp hc]
  simp only [Unsigned, signedCriterion hp hc, positiveCriterion hp hc, exists_and_left]

theorem zeroVelocity (hp : P ≠ 0) (hc : 0 < C) :
    Unsigned P 0 C J R ↔ 0 ≤ J ∧ 48*J + C*P*R = 0 := by
  rw [unsignedCriterion hp hc]
  simp [A]

theorem zeroProduct :
    Signed 0 p C M J R ↔ M = 0 ∧ J = 0 ∧ R = 0 := by
  constructor
  · rintro ⟨l,c,_,_,hm,hj,hr⟩
    simp at hm hr
    rw [hm] at hj
    exact ⟨hm,by nlinarith,hr⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨0,0,by norm_num,by simp [Data]⟩

theorem zeroProductUnsigned :
    Unsigned 0 p C J R ↔ J = 0 ∧ R = 0 := by
  simp [Unsigned,zeroProduct]

theorem paired {h Mpos Mneg Jpos Jneg : ℝ}
    (plus : Data P h C Mpos Jpos R L κ) (minus : Data P (-h) C Mneg Jneg R L κ)
    (hp : P ≠ 0) (hh : h ≠ 0) :
    L = 4*(Jneg-Jpos)/(P^2*h) ∧ Jpos+Jneg = P^2*(h^2+L^2)/8 ∧ Mpos-Mneg = 2*P*h := by
  obtain ⟨_,hmpos,hjpos,_⟩ := plus
  obtain ⟨_,hmneg,hjneg,_⟩ := minus
  rw [hmpos] at hjpos
  rw [hmneg] at hjneg
  refine ⟨?_,?_,?_⟩
  · rw [eq_div_iff (by positivity : P^2*h ≠ 0)]
    linear_combination hjpos/4 - hjneg/4
  · linear_combination hjpos/16 + hjneg/16
  · rw [hmpos,hmneg]
    ring

theorem twoBranches :
    Data (-56) 1 11 (-112) 784 (168/11) (-1) (1/22) ∧
    Data (-56) 1 11 112 784 (1512/11) 3 (9/22) := by
  norm_num [Data]

theorem pairedExample :
    Data (-56) 1 11 56 196 (672/11) 2 (2/11) ∧
    Data (-56) (-1) 11 168 1764 (672/11) 2 (2/11) := by
  norm_num [Data]


def slope (P h Jpos Jneg : ℝ) : ℝ := 4*(Jneg-Jpos)/(P^2*h)

/-- An intensity pair must use the same geometric branch. Eliminating that
    branch leaves a sum test and a curvature test, both entirely in readings. -/
theorem pairedCriterion {h Jpos Jneg : ℝ} (hp : P ≠ 0) (hh : h ≠ 0) (hc : 0 < C) :
    (∃ l c mpos mneg : ℝ, 0 ≤ c ∧ Data P h C mpos Jpos R l c ∧
                               Data P (-h) C mneg Jneg R l c) ↔
    Jpos+Jneg = P^2*(h^2+(slope P h Jpos Jneg)^2)/8 ∧
    3*P*(slope P h Jpos Jneg)^2+C*R = 0 := by
  constructor
  · rintro ⟨l,c,mpos,mneg,_,dpos,dneg⟩
    obtain ⟨hl,hs,_⟩ := paired dpos dneg hp hh
    change l = slope P h Jpos Jneg at hl
    rw [← hl]
    refine ⟨hs,?_⟩
    rw [dpos.1,dpos.2.2.2]
    ring
  · rintro ⟨hs,hr⟩
    let l := slope P h Jpos Jneg
    let c := l^2/(2*C)
    have hcl : l^2 = 2*c*C := by
      unfold c
      field_simp
    have hl : l*(P^2*h) = 4*(Jneg-Jpos) := div_mul_cancel₀ _ (by positivity)
    change Jpos+Jneg = P^2*(h^2+l^2)/8 at hs
    change 3*P*l^2+C*R = 0 at hr
    have hcr : R = -6*c*P := by
      apply mul_left_cancel₀ hc.ne'
      linear_combination hr - 3*P * hcl
    refine ⟨l,c,P*(h-l),P*(-h-l),by unfold c; positivity,⟨hcl,rfl,?_,hcr⟩,⟨hcl,rfl,?_,hcr⟩⟩
    · linear_combination 8*hs + 2*hl
    · linear_combination 8*hs - 2*hl

end
end JointDynamics

#print axioms JointDynamics.signedCriterion
#print axioms JointDynamics.unsignedCriterion
#print axioms JointDynamics.positiveUnsigned
#print axioms JointDynamics.zeroVelocity
#print axioms JointDynamics.zeroProduct
#print axioms JointDynamics.recoverArea
#print axioms JointDynamics.paired
#print axioms JointDynamics.pairedCriterion
#print axioms JointDynamics.pairedExample

