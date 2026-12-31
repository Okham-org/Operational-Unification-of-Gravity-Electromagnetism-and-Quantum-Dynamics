import SingleShape
import SingleLoad
import Obstruction

/-!
# Rigidity from centered response columns

The sign of the off-diagonal entries of the operator is unrestricted.
A constant load enforces a common row sum. Single-site tests then give
at most two levels per column of the inverse. Centering separates the
positive diagonal from the other level by positive definiteness.
-/

namespace CenteredColumnsStudy
noncomputable section

open Finset SingleLoadStudy ObservableStudy ObstructionStudy

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
variable (sy : ∀ a b : ι → ℝ, (∑ i, a i * L b i) = ∑ i, b i * L a i)
variable (pos : ∀ w : ι → ℝ, w ≠ 0 → 0 < ∑ i, w i * L w i)
variable (law : Checks L)

def average (j : ι) := (∑ k, column L j k) / (Fintype.card ι : ℝ)
def centered (j k : ι) := column L j k - average L j

include sy pos

theorem symmetry (i j : ι) : column L i j = column L j i := by
  have h := sy (column L i) (column L j)
  rw [unloaded_column L sy pos, unloaded_column L sy pos] at h
  simpa [Pi.single_apply] using h

/-- Distinct source probes cannot have zero squared separation. -/
theorem separation (i j : ι) (ne : i ≠ j) :
    0 < column L i i - column L j i - (column L i j - column L j j) := by
  have hn : column L i - column L j ≠ 0 := by
    intro h
    have e := congrArg L (sub_eq_zero.mp h)
    rw [unloaded_column L sy pos, unloaded_column L sy pos] at e
    simpa [ne] using congrFun e i
  have h := pos _ hn
  rw [map_sub, unloaded_column L sy pos, unloaded_column L sy pos] at h
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] at h
  simpa [Pi.single_apply] using h

include law

/-- Single-site loads test at most two nonnegative load levels. The
resulting field levels themselves may have either sign. -/
theorem two_values (j r s t : ι) (rs : column L j r ≠ column L j s)
    (rt : column L j r ≠ column L j t) : column L j s = column L j t := by
  have hr := law.2 j
  have hk : 1 / (1 + column L j j) ≠ 0 :=
    one_div_ne_zero (by linarith [diagonal L sy pos j])
  exact SingleShapeStudy.pair _ _ _ hk (first L sy pos j) (third L sy pos j)
    j hr r s t rs rt

theorem common_average (i j : ι) : average L i = average L j := by
  have eq (a : ι) : (∑ k, column L a k) * ground L i = 1 := by
    calc
      _ = ∑ k, column L a k * L (fun _ => 1) k := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        rw [test_rows L sy pos law i k, ground]
      _ = _ := by
        rw [sy, unloaded_column L sy pos]
        simp [Pi.single_apply]
  have ne : ground L i ≠ 0 := by
    intro z
    have bad := eq i
    simp [z] at bad
  unfold average
  rw [mul_right_cancel₀ ne ((eq i).trans (eq j).symm)]

variable [Nontrivial ι]

omit sy pos law in
theorem zero_sum (j : ι) : ∑ k, centered L j k = 0 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp only [centered, average, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn, sub_self]

omit law [Nontrivial ι] in
theorem centered_image (j : ι) :
    L (centered L j) = Pi.single j 1 - average L j • ground L := by
  have e : centered L j = column L j - average L j • (fun _ : ι => (1:ℝ)) := by
    funext k
    simp [centered]
  rw [e, map_sub, map_smul, unloaded_column L sy pos, ground]

/-- On the centered column the quadratic form of L equals its diagonal
entry, since the constant part of the image contributes zero. -/
theorem above_mean (j : ι) : average L j < column L j j := by
  have hn : centered L j ≠ 0 := by
    obtain ⟨i, hi⟩ := exists_ne j
    intro h
    have e := centered_image L sy pos j
    rw [h, map_zero] at e
    have ei := congrFun e i
    have ej := congrFun e j
    simp [hi, test_rows L sy pos law i j] at ei
    rcases ei with ei | ei <;> simp [ei] at ej
  have h := pos _ hn
  rw [centered_image L sy pos] at h
  have const : ground L = fun _ => ground L j :=
    funext fun k => test_rows L sy pos law k j
  rw [const] at h
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, zero_sum, zero_mul, sub_zero] at h
  have d : 0 < centered L j j := by simpa [Pi.single_apply] using h
  exact sub_pos.mp d

theorem upper_level (j i : ι) (h : average L j ≤ column L j i) :
    column L j i = column L j j := by
  have hj := above_mean L sy pos law j
  have ex : ∃ k, column L j k < average L j := by
    by_contra! no
    have posSum : 0 < ∑ k, centered L j k :=
      Finset.sum_pos' (fun k _ => sub_nonneg.mpr (no k))
        ⟨j, mem_univ _, sub_pos.mpr hj⟩
    rw [zero_sum] at posSum
    exact lt_irrefl _ posSum
  obtain ⟨k, hk⟩ := ex
  exact two_values L sy pos law j k i j (hk.trans_le h).ne (hk.trans hj).ne

theorem peak (j i : ι) (hi : i ≠ j) : column L j i < column L j j := by
  by_contra! h
  have above := above_mean L sy pos law j
  have hj := upper_level L sy pos law j i (above.le.trans h)
  have he := symmetry L sy pos i j
  have hi' := upper_level L sy pos law i j (by
    rw [he, common_average L sy pos law i j]
    exact above.le.trans h)
  linarith only [hj, he, hi', separation L sy pos i j hi]

theorem flat (j i k : ι) (hi : i ≠ j) (hk : k ≠ j) :
    column L j i = column L j k :=
  two_values L sy pos law j j i k (peak L sy pos law j i hi).ne'
    (peak L sy pos law j k hk).ne'

end
end CenteredColumnsStudy
