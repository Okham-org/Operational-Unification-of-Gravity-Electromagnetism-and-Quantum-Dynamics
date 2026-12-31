import SingleLoad
import Obstruction

/-!
# What the dimension law requires of a grounded operator

Assume a symmetric positive definite operator with nonpositive
off-diagonal entries. The first test uses constant loads, which force
a common row sum. Then the unloaded Green columns have a strict maximum
at their source, even without any transitivity assumption.
-/

namespace RigidityStudy
noncomputable section
open Finset GeometryStudy SingleLoadStudy ObstructionStudy

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))

def Diffusive : Prop := ∀ i j : ι, i ≠ j → L (Pi.single j 1) i ≤ 0

theorem diffusion_of_coupled (p r : ℝ) (hp : 0 < p) (hr : 0 ≤ r) {α : Type}
    [Fintype α] [DecidableEq α] :
    Diffusive (p • CouplingStudy.coupled α r) := by
  intro i j h
  simp [CouplingStudy.coupled_apply,Pi.single_apply,h]
  exact mul_nonneg hp.le hr

theorem expand (v : ι → ℝ) : v = ∑ j, v j • (Pi.single j 1 : ι → ℝ) := by
  funext i
  simp [Finset.sum_apply,Pi.single_apply]

theorem maximum (off : Diffusive L) (v : ι → ℝ) (i : ι) (h : ∀ j, v j ≤ v i) :
    v i * ground L i ≤ L v i := by
  have cmp (w : ι → ℝ) : L w i = ∑ j, w j * L (Pi.single j 1) i := by
    conv_lhs => rw [expand w]
    simp [map_sum,Finset.sum_apply]
  rw [ground,cmp,cmp]
  simp only [one_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases eq : i = j
  · rw [eq]
  · exact mul_le_mul_of_nonpos_right (h j) (off i j eq)

variable (sy : ∀ a b : ι → ℝ, (∑ i, a i * L b i) = ∑ i, b i * L a i)
variable (pos : ∀ w : ι → ℝ, w ≠ 0 → 0 < ∑ i, w i * L w i)
variable (law : Checks L)
include sy pos

theorem reciprocal (i j : ι) : column L i j = column L j i := by
  have h := sy (column L i) (column L j)
  rw [unloaded_column L sy pos,unloaded_column L sy pos] at h
  simpa [Pi.single_apply] using h

include law

theorem grounded (i : ι) : 0 < ground L i := by
  have hn : (fun _ : ι => (1:ℝ)) ≠ 0 := fun h => one_ne_zero (congrFun h i)
  have he := pos _ hn
  by_contra! h
  apply he.not_ge
  apply Finset.sum_nonpos
  intro j _
  rw [one_mul]
  exact (test_rows L sy pos law j i).le.trans h

variable (off : Diffusive L)
include off

theorem peak (j i : ι) (ne : i ≠ j) : column L j i < column L j j := by
  let v := column L j
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ v ⟨j,mem_univ j⟩
  have strict (a : ι) (ha : ∀ b, v b ≤ v a) : a = j := by
    by_contra hn
    have hh := maximum L off v a ha
    have hp := mul_pos ((diagonal L sy pos j).trans_le (ha j)) (grounded L sy pos law a)
    unfold v at hh
    rw [unloaded_column L sy pos,Pi.single_eq_of_ne hn] at hh
    exact hp.not_ge hh
  have eq := strict k (fun b => hk b (mem_univ b))
  subst k
  refine lt_of_le_of_ne (hk i (mem_univ _)) ?_
  intro he
  exact ne (strict i (fun b => (hk b (mem_univ b)).trans he.ge))

theorem nonnegative (j i : ι) : 0 ≤ column L j i := by
  let v := -(column L j)
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ v ⟨j,mem_univ j⟩
  have hh := maximum L off v k (fun b => hk b (mem_univ b))
  have hi : L v k ≤ 0 := by
    rw [show v = -(column L j) from rfl, map_neg, unloaded_column L sy pos]
    simp [Pi.single_apply]
    split <;> norm_num
  have hz : v k ≤ 0 := by
    by_contra! h
    exact (mul_pos h (grounded L sy pos law k)).not_ge (hh.trans hi)
  exact neg_nonpos.mp ((hk i (mem_univ _)).trans hz)

end
end RigidityStudy
