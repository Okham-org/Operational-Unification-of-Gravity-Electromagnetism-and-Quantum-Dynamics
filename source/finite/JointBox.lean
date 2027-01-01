import Mathlib

/-! Exact simultaneous feasibility for a finite set of real readings with
coordinatewise error budgets. This is a finite-dimensional application of
convex separation. No statistical independence or gravitational law enters. -/
noncomputable section
namespace JointBox
open Set
variable {ι : Type} [Fintype ι]

def Fits (V : Submodule ℝ (ι → ℝ)) (y e : ι → ℝ) : Prop :=
  ∃ x ∈ V, ∀ i, |y i - x i| ≤ e i

def price (w e : ι → ℝ) := ∑ i, |w i| * e i
def readout (w y : ι → ℝ) := ∑ i, w i * y i

theorem necessary {V : Submodule ℝ (ι → ℝ)} {y e : ι → ℝ} (h : Fits V y e)
    (w : ι → ℝ) (hw : ∀ x ∈ V, readout w x = 0) :
    |readout w y| ≤ price w e := by
  obtain ⟨x,hx,b⟩ := h
  have r := hw x hx
  unfold readout at r ⊢
  rw [← sub_zero (∑ i, w i * y i), ← r, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (b i) (abs_nonneg _)

theorem simultaneous (V : Submodule ℝ (ι → ℝ)) (y e : ι → ℝ) (he : ∀ i, 0 ≤ e i) :
    Fits V y e ↔ ∀ w, (∀ x ∈ V, readout w x = 0) → |readout w y| ≤ price w e := by
  classical
  refine ⟨fun h => necessary h, fun all => ?_⟩
  by_contra hn
  have dis : Disjoint (Icc (y-e) (y+e)) (V : Set (ι → ℝ)) := by
    refine Set.disjoint_left.mpr ?_
    intro x h hx
    apply hn
    refine ⟨x,hx,fun i => ?_⟩
    have low : y i - e i ≤ x i := h.1 i
    have up : x i ≤ y i + e i := h.2 i
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨f,u,v,box,gap,bound⟩ := geometric_hahn_banach_compact_closed
    (convex_Icc _ _) isCompact_Icc V.convex V.isClosed_of_finiteDimensional dis
  have van : ∀ x ∈ V, f x = 0 := by
    intro x hx
    by_contra h
    have imp := bound _ (V.smul_mem (v / f x) hx)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h] at imp
    exact (lt_irrefl _ imp)
  let w : ι → ℝ := fun i => f (Pi.single i (1 : ℝ))
  have eval : ∀ x : ι → ℝ, f x = readout w x := by
    intro x
    have decomp : (∑ i, x i • (Pi.single i (1 : ℝ) : ι → ℝ)) = x := by
      simp_rw [← Pi.single_smul, smul_eq_mul, mul_one]
      exact Finset.univ_sum_single x
    calc
      f x = f (∑ i, x i • (Pi.single i (1 : ℝ) : ι → ℝ)) := congrArg f decomp.symm
      _ = readout w x := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, smul_eq_mul, mul_comm]
  have lim := all w (fun x hx => (eval x).symm.trans (van x hx))
  let z : ι → ℝ := fun i => if 0 ≤ w i then e i else -e i
  have top : y+z ∈ Icc (y-e) (y+e) := by
    constructor <;> intro i <;> simp only [Pi.add_apply, Pi.sub_apply,z] <;>
      split <;> linarith [he i]
  have support : f z = price w e := by
    rw [eval]
    apply Finset.sum_congr rfl
    intro i _
    by_cases c : 0 ≤ w i
    · simp [z,c,abs_of_nonneg c]
    · simp [z,c,abs_of_neg (lt_of_not_ge c)]
  have lo := box _ top
  have hi := bound _ V.zero_mem
  rw [map_zero] at hi
  rw [map_add, support, eval] at lo
  linarith [(abs_le.mp lim).1]

#print axioms necessary
#print axioms simultaneous
end JointBox
