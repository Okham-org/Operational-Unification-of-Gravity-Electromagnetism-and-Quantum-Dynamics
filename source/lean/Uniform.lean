import Rigidity
import Scale

/-!
# Recovering the operator from its Green columns

If each column has a strict peak at its source and is constant elsewhere,
symmetry gives a single common off-diagonal entry. The common row sum
then fixes the height of every peak. Inverting these columns recovers the
operator up to the two scalar parameters displayed below.
-/

namespace UniformStudy
noncomputable section
open Real GeometryStudy ObstructionStudy RigidityStudy SingleLoadStudy CouplingStudy

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
variable (sy : ∀ a b : ι → ℝ, (∑ i, a i * L b i) = ∑ i, b i * L a i)
variable (pos : ∀ w : ι → ℝ, w ≠ 0 → 0 < ∑ i, w i * L w i)
variable (law : Checks L)

theorem one_column (j : ι) (k : ℝ) (off : ∀ i, i ≠ j → column L j i = k) :
    column L j = (column L j j - k) • (Pi.single j 1 : ι → ℝ) + k • (fun _ => 1) := by
  funext i
  by_cases h : i = j
  · subst i
    simp
  · simp [h, off i h]

include sy pos law

theorem height (j a : ι) (k : ℝ) (off : ∀ i, i ≠ j → column L j i = k) :
    (column L j j - k + (Fintype.card ι : ℝ) * k) * ground L a = 1 := by
  have h := sy (column L j) (fun _ => 1)
  rw [unloaded_column L sy pos] at h
  have common : L (fun _ => 1) = fun _ => ground L a :=
    funext fun i => test_rows L sy pos law i a
  rw [common, ← Finset.sum_mul, one_column L j k off] at h
  simpa [Pi.single_apply, Finset.sum_add_distrib] using h

theorem reconstruct (a b : ι) (ne : b ≠ a)
    (strict : column L a b < column L a a)
    (flat : ∀ j i k, i ≠ j → k ≠ j → column L j i = column L j k) :
    ∃ p : ℝ, 0 < p ∧ column L a b * ground L a * Fintype.card ι < 1 ∧
      L = p • coupled ι (column L a b * ground L a) := by
  let k := column L a b
  let d := column L a a - k
  let c := ground L a
  have hc : 0 < c := grounded L sy pos law a
  have hd : 0 < d := sub_pos.mpr strict
  have off (j i : ι) (h : i ≠ j) : column L j i = k := by
    by_cases hj : j = a
    · subst j
      exact flat a i b h ne
    · exact (flat j i a h (Ne.symm hj)).trans
        ((reciprocal L sy pos j a).trans (flat a j b hj ne))
  have eq : (d + (Fintype.card ι : ℝ) * k) * c = 1 := height L sy pos law a a k (off a)
  have he (j : ι) : column L j j - k = d := by
    have q := height L sy pos law j a k (off j)
    exact add_right_cancel (mul_right_cancel₀ hc.ne' (q.trans eq.symm))
  refine ⟨d⁻¹, inv_pos.mpr hd, ?_, ?_⟩
  · change k * c * (Fintype.card ι : ℝ) < 1
    linarith only [eq,mul_pos hd hc]
  have base (j : ι) :
      L (Pi.single j 1) = (d⁻¹ • coupled ι (k * c)) (Pi.single j 1) := by
    have col := unloaded_column L sy pos j
    rw [one_column L j k (off j), he j, map_add, map_smul, map_smul] at col
    funext i
    have hi := congrFun col i
    have ci : L (fun _ => 1) i = c := test_rows L sy pos law i a
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,ci] at hi
    rw [LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,coupled_apply,
      ← div_eq_inv_mul, eq_div_iff hd.ne']
    have total : (∑ t : ι, (Pi.single j 1 : ι → ℝ) t) = 1 := by simp [Pi.single_apply]
    rw [total,mul_one]
    linarith only [hi]
  apply LinearMap.ext
  intro v
  rw [expand v,map_sum,map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,map_smul,base]

end
end UniformStudy
