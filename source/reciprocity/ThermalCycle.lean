import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Three-terminal linear response. Currents are positive out of reservoirs.
The quadratic supply is a passivity test, not an identification of entropy. -/
namespace ThermalCycle

structure Coeff where
  A : ℝ
  B : ℝ
  C : ℝ
  D : ℝ
  E : ℝ
  F : ℝ
  G : ℝ
  H : ℝ
  I : ℝ

def balanced (L : Coeff) : Prop :=
  L.A + L.B + L.C = 0 ∧ L.D + L.E + L.F = 0 ∧ L.G + L.H + L.I = 0 ∧
  L.A + L.D + L.G = 0 ∧ L.B + L.E + L.H = 0 ∧ L.C + L.F + L.I = 0

def symmetric (L : Coeff) : Prop := L.B = L.D ∧ L.C = L.G ∧ L.F = L.H

def model (a b c k : ℝ) : Coeff :=
  ⟨a+c,-a-k,-c+k,-a+k,a+b,-b-k,-c-k,-b+k,b+c⟩

variable (a b c k : ℝ)

theorem balanced_model : balanced (model a b c k) := by
  simp only [balanced, model]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

theorem restore (L : Coeff) (h : balanced L) :
    L = model (-(L.B+L.D)/2) (-(L.F+L.H)/2) (-(L.C+L.G)/2) ((L.D-L.B)/2) := by
  cases L
  simp only [balanced, model, Coeff.mk.injEq] at *
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem model_injective (a' b' c' k' : ℝ) (h : model a b c k = model a' b' c' k') :
    a = a' ∧ b = b' ∧ c = c' ∧ k = k' := by
  simp only [model, Coeff.mk.injEq] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem symmetric_iff : symmetric (model a b c k) ↔ k = 0 := by
  simp only [symmetric, model]
  constructor
  · intro h
    linarith [h.1]
  · intro h
    refine ⟨?_,?_,?_⟩ <;> linarith

theorem one_pair (L : Coeff) (h : balanced L) : symmetric L ↔ L.B = L.D := by
  refine ⟨fun s => s.1, fun p => ?_⟩
  rw [restore L h, symmetric_iff, p, sub_self, zero_div]

def J1 (L : Coeff) (x y z : ℝ) := L.A*x + L.B*y + L.C*z
def J2 (L : Coeff) (x y z : ℝ) := L.D*x + L.E*y + L.F*z
def J3 (L : Coeff) (x y z : ℝ) := L.G*x + L.H*y + L.I*z

theorem total (L : Coeff) (h : balanced L) (x y z : ℝ) :
    J1 L x y z + J2 L x y z + J3 L x y z = 0 := by
  obtain ⟨_,_,_,u,v,w⟩ := h
  unfold J1 J2 J3
  linear_combination x*u + y*v + z*w

theorem uniform (L : Coeff) (h : balanced L) (t : ℝ) :
    J1 L t t t = 0 ∧ J2 L t t t = 0 ∧ J3 L t t t = 0 := by
  obtain ⟨u,v,w,_⟩ := h
  unfold J1 J2 J3
  exact ⟨by linear_combination t*u,by linear_combination t*v,by linear_combination t*w⟩

theorem dissipation (x y z : ℝ) :
    x*J1 (model a b c k) x y z + y*J2 (model a b c k) x y z +
      z*J3 (model a b c k) x y z = a*(x-y)^2 + b*(y-z)^2 + c*(z-x)^2 := by
  simp only [J1,J2,J3,model]
  ring

theorem passive (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (x y z : ℝ) :
    0 ≤ x*J1 (model a b c k) x y z + y*J2 (model a b c k) x y z +
      z*J3 (model a b c k) x y z := by
  rw [dissipation]
  positivity

def hottest (L : Coeff) : Prop :=
  ∀ x y z : ℝ, (y ≤ x → z ≤ x → 0 ≤ J1 L x y z) ∧
    (x ≤ y → z ≤ y → 0 ≤ J2 L x y z) ∧ (x ≤ z → y ≤ z → 0 ≤ J3 L x y z)

theorem max_iff : hottest (model a b c k) ↔ |k| ≤ a ∧ |k| ≤ b ∧ |k| ≤ c := by
  simp only [hottest, J1,J2,J3,model,abs_le]
  constructor
  · intro h
    have p := (h 1 0 1).1 zero_le_one le_rfl
    have q := (h 0 1 1).2.1 zero_le_one le_rfl
    have r := (h 1 1 0).2.1 le_rfl zero_le_one
    have s := (h 1 0 1).2.2 le_rfl zero_le_one
    have t := (h 0 1 1).2.2 zero_le_one le_rfl
    have u := (h 1 1 0).1 le_rfl zero_le_one
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
  · rintro ⟨⟨pa,qa⟩,⟨pb,qb⟩,⟨pc,qc⟩⟩ x y z
    refine ⟨?_,?_,?_⟩ <;> intro u v
    · linarith only [mul_nonneg (show 0 ≤ a+k by linarith) (sub_nonneg.mpr u),
        mul_nonneg (sub_nonneg.mpr qc) (sub_nonneg.mpr v)]
    · linarith only [mul_nonneg (sub_nonneg.mpr qa) (sub_nonneg.mpr u),
        mul_nonneg (show 0 ≤ b+k by linarith) (sub_nonneg.mpr v)]
    · linarith only [mul_nonneg (show 0 ≤ c+k by linarith) (sub_nonneg.mpr u),
        mul_nonneg (sub_nonneg.mpr qb) (sub_nonneg.mpr v)]

noncomputable def cycle := model (1/2) (1/2) (1/2) (1/2)

theorem cycle_counterexample :
    balanced cycle ∧ hottest cycle ∧ ¬ symmetric cycle ∧
    ∀ x y z : ℝ, J1 cycle x y z = x-y ∧ J2 cycle x y z = y-z ∧
      J3 cycle x y z = z-x ∧ 0 ≤ x*J1 cycle x y z + y*J2 cycle x y z + z*J3 cycle x y z := by
  unfold cycle
  refine ⟨balanced_model .., (max_iff ..).2 ?_, ?_, fun x y z => ?_⟩
  · norm_num
  · rw [symmetric_iff]
    norm_num
  · refine ⟨?_,?_,?_,passive _ _ _ _ (by norm_num) (by norm_num) (by norm_num) x y z⟩ <;>
      simp only [J1,J2,J3,model] <;> ring

/-- Two swaps about any common baseline, with the third reservoir clamped. -/
theorem anchored (t d : ℝ) :
    J1 (model a b c k) t (t+d) t - J2 (model a b c k) (t+d) t t = -2*k*d := by
  simp only [J1,J2,model]
  ring

noncomputable def conductance := a + (b*c+k^2)/(b+c)

/-- The two-terminal experiment loses the sign of the circulation. -/
theorem floating (x y z : ℝ) (hp : b+c ≠ 0) (h : J3 (model a b c k) x y z = 0) :
    z = ((c+k)*x+(b-k)*y)/(b+c) ∧
    J1 (model a b c k) x y z = conductance a b c k * (x-y) ∧
    J2 (model a b c k) x y z = conductance a b c k * (y-x) := by
  simp only [J3,model] at h
  simp only [J1,J2,model,conductance]
  refine ⟨?_,?_,?_⟩
  · apply (eq_div_iff hp).2
    linear_combination h
  · field_simp
    linear_combination (k-c)*h
  · field_simp
    linear_combination (-b-k)*h

theorem disconnected (hm : hottest (model a b c k)) (hp : b+c = 0) :
    b = 0 ∧ c = 0 ∧ k = 0 := by
  obtain ⟨_,u,v⟩ := (max_iff ..).1 hm
  simp only [abs_le] at u v
  obtain ⟨i,j⟩ := u
  obtain ⟨l,m⟩ := v
  refine ⟨?_,?_,?_⟩ <;> linarith

/-- Reciprocal relations glue across shared internal data. The common current
is oriented out of the first component and into the second. Pairings may be
dot products over several terminals. No unique internal solution is assumed. -/
theorem glue {X I Y J Z K : Type*}
    (p : X → I → ℝ) (q : Y → J → ℝ) (r : Z → K → ℝ)
    (A : X → I → Z → K → Prop) (B : Y → J → Z → K → Prop)
    (ha : ∀ x i z k x' i' z' k', A x i z k → A x' i' z' k' →
      p x i' + r z k' = p x' i + r z' k)
    (hb : ∀ y j z k y' j' z' k', B y j z k → B y' j' z' k' →
      q y j' - r z k' = q y' j - r z' k)
    (x x' : X) (i i' : I) (y y' : Y) (j j' : J)
    (h : ∃ z k, A x i z k ∧ B y j z k)
    (h' : ∃ z k, A x' i' z k ∧ B y' j' z k) :
    p x i' + q y j' = p x' i + q y' j := by
  obtain ⟨z,k,u,v⟩ := h
  obtain ⟨z',k',u',v'⟩ := h'
  linear_combination (ha _ _ _ _ _ _ _ _ u u') + (hb _ _ _ _ _ _ _ _ v v')

end ThermalCycle
