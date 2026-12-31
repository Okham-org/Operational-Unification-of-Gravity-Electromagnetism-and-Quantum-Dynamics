import TidalReadout
import Gravity
import Mathlib.Tactic.FinCases

/-!
Static pointwise analogue of the tensor equation in two directional records.
Units c=1, signature (-+++), spatial axes orthonormal at the event.
H is the clock tide and C is the curvature of spatial two-planes, written
in the basis (23,31,12). Mixed time-space bivector blocks vanish by the
static hypothesis. These inputs are independent of the matter equation.
No global spacetime existence is claimed.
-/
noncomputable section
namespace TensorLaw
open StaticTides

abbrev Four := Index → Index → ℝ
def δ (i j : I) : ℝ := if i=j then 1 else 0
def tr (M : Tensor) : ℝ := ∑ i, M i i

/-- Components of e_i ∧ e_j in the oriented cyclic plane basis. -/
def blade (i j k : I) : ℝ :=
  if i = j then 0 else
    if k = i ∨ k = j then 0 else
      if j = i + 1 then 1 else -1

/-- The spatial Riemann tensor viewed as a bilinear form on bivectors. -/
def space (C : Tensor) (i j k l : I) :=
  ∑ a, ∑ b, blade i j a * C a b * blade k l b

def spatialRic (C : Tensor) (i j : I) := ∑ k, space C k i k j

theorem space_trace (C : Tensor) (hc : ∀ i j, C i j = C j i) (i j : I) :
    spatialRic C i j = δ i j * tr C - C i j := by
  have a := hc 0 1
  have b := hc 0 2
  have c := hc 1 2
  fin_cases i <;> fin_cases j <;>
    norm_num [spatialRic, space, blade, tr, δ, Fin.sum_univ_succ, Fin.reduceFinMk,
      show (2:I)+1 = 0 by decide] <;> linarith

/-- Algebraic curvature components expressed on the two static blocks. -/
def riemann (C H : Tensor) : Index → Index → Index → Index → ℝ
  | none, some i, none, some j => H i j
  | some i, none, some j, none => H i j
  | none, some i, some j, none => - H i j
  | some i, none, none, some j => - H i j
  | some i, some j, some k, some l => space C i j k l
  | _, _, _, _ => 0

def ricci (C H : Tensor) (a b : Index) :=
  -riemann C H none a none b + ∑ i, riemann C H (some i) a (some i) b

def scalar (C H : Tensor) := -ricci C H none none + ∑ i, ricci C H (some i) (some i)

def metric : Four
  | none, none => -1
  | some i, some j => δ i j
  | _, _ => 0

def response (C H : Tensor) (α Λ : ℝ) (a b : Index) :=
  ricci C H a b + (α * scalar C H + Λ) * metric a b

theorem time (C H : Tensor) : ricci C H none none = tr H := by
  simp [ricci, riemann, tr]

theorem spatial (C H : Tensor) (hc : ∀ i j, C i j = C j i) (i j : I) :
    ricci C H (some i) (some j) = δ i j * tr C - C i j - H i j := by
  rw [← space_trace C hc]
  simp [ricci, riemann, spatialRic, sub_eq_add_neg, add_comm]

theorem trace (C H : Tensor) (hc : ∀ i j, C i j = C j i) :
    scalar C H = 2*(tr C - tr H) := by
  unfold scalar
  rw [time]
  simp_rw [spatial C H hc]
  simp [δ,tr,Fin.sum_univ_succ]
  ring

/-- A direct law for the two observed symmetric forms. -/
def law (C H : Tensor) (Λ : ℝ) : Four
  | none, none => tr C - Λ
  | some i, some j => (tr H + Λ) * δ i j - H i j - C i j
  | _, _ => 0

def conserved (α : ℝ) :=
  ∀ D, Gravity.MetricThird D → ∀ b,
    Gravity.div (Gravity.einstein (Gravity.normal D) α) b = 0

/-- The tensor family and universal divergence test are extra hypotheses.
The claim is pointwise and does not assume the field equation. -/
theorem classified (C H : Tensor) (hc : ∀ i j, C i j = C j i) (α Λ : ℝ)
    (divfree : conserved α) : response C H α Λ = law C H Λ := by
  have e := (Gravity.normal_coefficient_iff α).mp divfree
  funext a b
  unfold response
  rw [e,trace C H hc]
  cases a <;> cases b
  · rw [time,metric,law]; ring
  · simp [law,ricci,metric,riemann]
  · simp [law,ricci,metric,riemann]
  · rw [spatial C H hc,metric,law]; ring


def polar (f : Vec → ℝ) (i j : I) := (f (axis i + axis j) - f (axis i) - f (axis j))/2

/-- Only three axis directions and three pair sums are needed.
A pair sum has squared length two in this frame. -/
def decode (f : Vec → ℝ) (i j : I) :=
  if i=j then f (axis i) else polar f i j

theorem six (B : Tensor) (sym : ∀ i j, B i j = B j i) :
    decode (along B) = B := by
  funext i j
  by_cases e : i = j
  · subst j
    simp [decode, along, axis, mul_ite]
  · rw [decode, ite_eq_right e]
    exact (StaticTides.recover B sym i j).symm

/-- Independent spatial geodesic-deviation data must be calibrated in
the orthonormal frame of the static clock measurements. -/
structure Matched (J : Jet) (f : Vec → ℝ) (C : Tensor) : Prop where
  frame : ∀ i j, J.γ i j = δ i j
  sym : ∀ i j, C i j = C j i
  geometric : ∀ v, f v = along C v

variable {J : Jet} {C : Tensor} {f : Vec → ℝ} (S : TidalReadout.Survey J) (a ω T : ℝ)

/-- The clock channel uses a selective quarter-turn pulse. Spatial readings
are signed quadratic readings on the dual planes, supplied independently. -/
def fromRecords (f : Vec → ℝ) (Λ : ℝ) :=
  law (decode f) (decode (TidalReadout.observation S a ω T)) Λ

theorem reconstruct (matchData : Matched J f C) (gain : ω*T ≠ 0)
    {α : ℝ} (h : conserved α) (Λ : ℝ) :
    fromRecords S a ω T f Λ = response C (tide J) α Λ := by
  have clock : TidalReadout.observation S a ω T = along (tide J) :=
    funext fun v => TidalReadout.direction S a ω T v gain
  rw [fromRecords,funext matchData.geometric,clock,six C matchData.sym,
    six _ (tide_symm J),classified C _ matchData.sym _ _ h]

/-- The measured source test is equivalent component by component to
the static equation for the declared curvature blocks. -/
theorem tensor_iff (matchData : Matched J f C) (gain : ω*T ≠ 0)
    (κ Λ : ℝ) (M : Four) :
    (∀ i j, fromRecords S a ω T f Λ i j = κ*M i j) ↔
      ∀ i j, ricci C (tide J) i j - scalar C (tide J)/2 * metric i j +
        Λ * metric i j = κ*M i j := by
  rw [reconstruct S a ω T matchData gain ((Gravity.normal_coefficient_iff (-1/2)).mpr rfl) Λ]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  unfold response
  apply Iff.of_eq
  apply congrArg (fun x : ℝ => x = κ*M i j)
  ring

def pressure (M : Four) := ∑ i, M (some i) (some i)

/-- Local trace, flux constraints and all spatial components.
C and the matter data now specify each individual clock tide. -/
theorem components_iff (C H : Tensor) {κ Λ : ℝ} (hk : κ ≠ 0) (M : Four) :
    (∀ i j, law C H Λ i j = κ*M i j) ↔
    tr C = κ*M none none + Λ ∧
    (∀ i, M none (some i) = 0 ∧ M (some i) none = 0) ∧
    tr H = κ*(M none none + pressure M)/2 - Λ ∧
    ∀ i j, H i j = (κ*(M none none + pressure M)/2)*δ i j -
      C i j - κ*M (some i) (some j) := by
  constructor
  · intro h
    have t := h none none
    rw [law] at t
    have eq (i j : I) := h (some i) (some j)
    simp only [law] at eq
    have s := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => eq i i)
    simp only [δ, ite_true, mul_one, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at s
    have r : tr H = κ*(M none none + pressure M)/2 - Λ := by
      unfold pressure tr at *
      norm_num at s
      linarith
    refine ⟨by linarith,?_,r,?_⟩
    · intro i
      exact ⟨(mul_eq_zero.mp (h none (some i)).symm).resolve_left hk,
             (mul_eq_zero.mp (h (some i) none).symm).resolve_left hk⟩
    · intro i j
      have u := eq i j
      rw [r, sub_add_cancel] at u
      linarith
  · rintro ⟨timeEq, flux, rate, stresses⟩ i j
    cases i <;> cases j
    · rw [law,timeEq,add_sub_cancel_right]
    · simp [law,(flux _).1]
    · simp [law,(flux _).2]
    · rw [law,rate,sub_add_cancel,stresses]
      ring

end TensorLaw
