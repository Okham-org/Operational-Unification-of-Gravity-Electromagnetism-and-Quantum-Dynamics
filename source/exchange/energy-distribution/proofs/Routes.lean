import TransferExistence
import Mathlib.Tactic.FieldSimp

/-!
Prescribed row and column sums carry more information than net local balance.
The product plan is selected by an additional independence condition. Neither
that condition nor the quadratic criterion below is a transport law.
-/
noncomputable section
namespace Routes
open Finset
variable {I K : Type*} [Fintype I] [Fintype K]

structure Delivery (r : I → ℝ) (c : K → ℝ) (J : I → K → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ J i j
  rows : ∀ i, ∑ j, J i j = r i
  cols : ∀ j, ∑ i, J i j = c j

def ProductPlan (r : I → ℝ) (c : K → ℝ) (B : ℝ) (i : I) (j : K) : ℝ :=
  r i * c j / B

def Independent (J : I → K → ℝ) : Prop :=
  ∀ i k j l, J i j * J k l = J i l * J k j

variable {r : I → ℝ} {c : K → ℝ} {J : I → K → ℝ} {B : ℝ}

theorem distinct_routes :
    ∃ P Q : Bool → Bool → ℝ, P ≠ Q ∧
      Delivery (fun _ => 1) (fun _ => 1) P ∧
      Delivery (fun _ => 1) (fun _ => 1) Q ∧ ¬ Independent P := by
  refine ⟨fun i j => if i = j then 1 else 0, fun i j => if i = j then 0 else 1,
    ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrFun (congrFun h false) false
    norm_num at this
  · constructor
    · intro i j
      split <;> norm_num
    · intro i
      cases i <;> norm_num [Fintype.sum_bool]
    · intro j
      cases j <;> norm_num [Fintype.sum_bool]
  · constructor
    · intro i j
      split <;> norm_num
    · intro i
      cases i <;> norm_num [Fintype.sum_bool]
    · intro j
      cases j <;> norm_num [Fintype.sum_bool]
  · intro h
    have := h true false true false
    norm_num at this

theorem product_delivery (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j)
    (sr : ∑ i, r i = B) (sc : ∑ j, c j = B) (hb : 0 < B) :
    Delivery r c (ProductPlan r c B) := by
  constructor
  · exact fun i j => div_nonneg (mul_nonneg (hr i) (hc j)) hb.le
  · intro i
    simp only [ProductPlan, div_eq_mul_inv]
    rw [← sum_mul, ← mul_sum, sc, ← div_eq_mul_inv, div_eq_iff hb.ne']
  · intro j
    simp only [ProductPlan, div_eq_mul_inv]
    rw [← sum_mul, ← sum_mul, sr, ← div_eq_mul_inv, div_eq_iff hb.ne', mul_comm]

/-- Summing all minors containing (i,j) gives B Jᵢⱼ = rᵢ cⱼ.
No division by an individual marginal is required. -/
theorem independent_iff_product (p : Delivery r c J)
    (sr : ∑ i, r i = B) (hb : 0 < B) :
    Independent J ↔ J = ProductPlan r c B := by
  constructor
  · intro hi
    funext i j
    apply (eq_div_iff hb.ne').mpr
    calc
      J i j * B = ∑ k, ∑ l, J i j * J k l := by
        simp_rw [← mul_sum, p.rows, sr]
      _ = ∑ k, ∑ l, J i l * J k j :=
        sum_congr rfl fun k _ => sum_congr rfl fun l _ => hi i k j l
      _ = r i * c j := by simp_rw [← sum_mul, p.rows, ← mul_sum, p.cols]
  · rintro rfl i k j l
    unfold ProductPlan
    ring

theorem unique_independent (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j)
    (sr : ∑ i, r i = B) (sc : ∑ j, c j = B) (hb : 0 < B) :
    ∃! J, Delivery r c J ∧ Independent J := by
  have hp := product_delivery hr hc sr sc hb
  exact ⟨_, ⟨hp, (independent_iff_product hp sr hb).mpr rfl⟩,
    fun _ h => (independent_iff_product h.1 sr hb).mp h.2⟩

/-- Aggregate A versus its complement and D versus its complement.
The four entries are z, a-z, d-z and B-a-d+z. -/
def BinaryTests (r : I → ℝ) (c : K → ℝ) (B : ℝ) (J : I → K → ℝ) : Prop :=
  ∀ (A : Finset I) (D : Finset K),
    let a := ∑ i ∈ A, r i
    let d := ∑ j ∈ D, c j
    let z := ∑ i ∈ A, ∑ j ∈ D, J i j
    z * (B - a - d + z) = (a - z) * (d - z)

omit [Fintype I] [Fintype K] in
theorem binary_iff_product (hb : 0 < B) :
    BinaryTests r c B J ↔ J = ProductPlan r c B := by
  classical
  constructor
  · intro h
    funext i j
    have e := h {i} {j}
    simp only [sum_singleton] at e
    apply (eq_div_iff hb.ne').mpr
    linarith
  · rintro rfl A D
    dsimp only [ProductPlan]
    simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum]
    field_simp
    ring

/-- Connection to the earlier existence witness, under fixed margins. -/
theorem ledger_iff {X : Type*} {E : X → I → ℝ} {x y : X} {M : I → I → ℝ}
    (p : Delivery (E x) (E y) M) (h : 0 < LedgerBalance.energy E univ x) :
    Independent M ↔ M = LedgerBalance.plan E x y :=
  independent_iff_product p rfl h

/-- A tick supplies the equality of totals and positivity via the original
laws. The two partitions, access to all routes, and independence are extra. -/
theorem tick_plan {X : Type*} {a : DimensionModels.Account X} {x y : X}
    (laws : DimensionModels.Laws a) (tick : a.tick x y)
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j)
    (sr : ∑ i, r i = a.energy x) (sc : ∑ j, c j = a.energy y) :
    ∃! J, Delivery r c J ∧ Independent J :=
  unique_independent hr hc sr
    (sc.trans (laws.identification x y (laws.relational x y tick)).2.1.symm)
    (laws.positive x)

/-- A zero margin removes its entire row or column from the support. -/
theorem forced_zero (p : Delivery r c J) (i : I) (j : K) (h : r i * c j = 0) :
    J i j = 0 := by
  rcases mul_eq_zero.mp h with e | e
  · exact (sum_eq_zero_iff_of_nonneg (fun j _ => p.nonneg i j)).mp
      ((p.rows i).trans e) j (mem_univ _)
  · exact (sum_eq_zero_iff_of_nonneg (fun i _ => p.nonneg i j)).mp
      ((p.cols j).trans e) i (mem_univ _)

/-- Quadratic concentration weighted by the two margins. Zero-weight cells
contribute zero, consistent with forced_zero and real division in Lean. -/
def concentration (r : I → ℝ) (c : K → ℝ) (J : I → K → ℝ) : ℝ :=
  ∑ i, ∑ j, J i j ^ 2 / (r i * c j)

theorem quadratic_identity (p : Delivery r c J)
    (sr : ∑ i, r i = B) (sc : ∑ j, c j = B) (hb : 0 < B) :
    concentration r c (fun i j => J i j - ProductPlan r c B i j)
      = concentration r c J - 1 := by
  have cell (i : I) (j : K) :
      (J i j - r i * c j / B)^2 / (r i * c j) =
        J i j ^ 2 / (r i * c j) - J i j * (2 / B) + r i * c j * (1 / B^2) := by
    by_cases hz : r i * c j = 0
    · simp [forced_zero p i j hz, hz]
    · have hi : r i ≠ 0 := left_ne_zero_of_mul hz
      have hj : c j ≠ 0 := right_ne_zero_of_mul hz
      field_simp
      ring
  unfold concentration ProductPlan
  simp_rw [cell, sum_add_distrib, sum_sub_distrib]
  have mass : (∑ i, ∑ j, J i j) = B := by simp_rw [p.rows, sr]
  have both : (∑ i, ∑ j, r i * c j) = B * B := by simp_rw [← mul_sum, sc, ← sum_mul, sr]
  simp_rw [← sum_mul, mass, both]
  field_simp
  ring

theorem quadratic_minimum (p : Delivery r c J)
    (sr : ∑ i, r i = B) (sc : ∑ j, c j = B) (hb : 0 < B) :
    1 ≤ concentration r c J ∧
    (concentration r c J = 1 ↔ J = ProductPlan r c B) := by
  let f (i : I) (j : K) := (J i j - ProductPlan r c B i j)^2 / (r i * c j)
  have nn (i : I) (j : K) : 0 ≤ f i j := by
    have hr : 0 ≤ r i := (p.rows i) ▸ sum_nonneg fun j _ => p.nonneg i j
    have hc : 0 ≤ c j := (p.cols j) ▸ sum_nonneg fun i _ => p.nonneg i j
    exact div_nonneg (sq_nonneg _) (mul_nonneg hr hc)
  have rows (i : I) : 0 ≤ ∑ j, f i j := sum_nonneg fun j _ => nn i j
  have e : (∑ i, ∑ j, f i j) = concentration r c J - 1 := quadratic_identity p sr sc hb
  constructor
  · exact sub_nonneg.mp (e ▸ (sum_nonneg fun i _ => rows i : 0 ≤ ∑ i, ∑ j, f i j))
  rw [← sub_eq_zero, ← e, sum_eq_zero_iff_of_nonneg fun i _ => rows i]
  constructor
  · intro h
    funext i j
    have z := (sum_eq_zero_iff_of_nonneg (fun j _ => nn i j)).mp
      (h i (mem_univ _)) j (mem_univ _)
    rcases div_eq_zero_iff.mp z with hz | hz
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    · simp [forced_zero p i j hz, ProductPlan, hz]
  · intro h
    simp [f, h]

end Routes
