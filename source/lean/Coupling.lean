import Reading
import Mathlib.Algebra.Order.Chebyshev

/-!
# Uniformly coupled sites

For r ≥ 0 all pairs have conductance r. Each site has conductance 1-rn to the
reference, with n the number of free sites. The operator is positive
definite for every rn < 1, including signed couplings. The nonlinear equilibrium then
shifts every field coordinate by the same amount. At any one equilibrium
the shifted levels distinguish precisely the distinct local loads.
-/
namespace CouplingStudy
noncomputable section
open Real Finset PathWorkStudy

def coupled (ι : Type) [Fintype ι] (r : ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun u i := u i - r * ∑ j, u j
  map_add' u v := by
    funext i
    simp only [Pi.add_apply, sum_add_distrib]
    ring
  map_smul' k u := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, ← mul_sum]
    ring

variable {ι : Type} [Fintype ι]

theorem coupled_apply (r : ℝ) (u : ι → ℝ) (i : ι) :
    coupled ι r u i = u i - r * ∑ j, u j := rfl

theorem form (r : ℝ) (a b : ι → ℝ) :
    (∑ i, a i * coupled ι r b i) =
      (∑ i, a i * b i) - r * ((∑ i, a i) * (∑ i, b i)) := by
  simp only [coupled_apply, mul_sub, sum_sub_distrib, ← sum_mul]
  ring

theorem symm (r : ℝ) (a b : ι → ℝ) :
    (∑ i, a i * coupled ι r b i) = ∑ i, b i * coupled ι r a i := by
  simp only [form, mul_comm]

theorem positive {r : ℝ} (cap : r * Fintype.card ι < 1)
    (a : ι → ℝ) (ha : a ≠ 0) : 0 < ∑ i, a i * coupled ι r a i := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  have pos : 0 < ∑ j, (a j)^2 :=
    sum_pos' (fun j _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
  have bound := sq_sum_le_card_mul_sum_sq (s := univ) (f := a)
  rw [card_univ] at bound
  rw [form]
  simp only [← sq]
  apply sub_pos.mpr
  rcases le_total r 0 with h | hr
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)) pos
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound hr) ?_
  rw [← mul_assoc]
  exact mul_lt_of_lt_one_left pos cap

def offset (r : ℝ) (u : ι → ℝ) := r * ∑ j, u j

def level (r : ℝ) (E : ι → ℝ) (i : ι) :=
  offset r (state (coupled ι r) E) - state (coupled ι r) E i

theorem rate_factor (r : ℝ) (E : ι → ℝ) (i : ι) :
    exp (state (coupled ι r) E i) =
      exp (offset r (state (coupled ι r) E)) * exp (-level r E i) := by
  rw [← exp_add,level,← sub_eq_add_neg,sub_sub_cancel]

variable [DecidableEq ι] {r : ℝ}

theorem level_eq (cap : r * Fintype.card ι < 1)
    (E : ι → ℝ) (loads : ∀ i, 0 ≤ E i) (i : ι) :
    level r E i = E i * exp (state (coupled ι r) E i) := by
  have h := state_equilibrium (coupled ι r) (symm r) (positive cap) E loads i
  rw [coupled_apply] at h
  unfold level offset
  linarith only [h]

theorem nonnegative (cap : r * Fintype.card ι < 1)
    (E : ι → ℝ) (loads : ∀ i, 0 ≤ E i) (i : ι) : 0 ≤ level r E i := by
  rw [level_eq cap E loads]
  exact mul_nonneg (loads _) (exp_pos _).le

theorem scaled_load (cap : r * Fintype.card ι < 1)
    (E : ι → ℝ) (loads : ∀ i, 0 ≤ E i) (i : ι) :
    E i = ReadingStudy.load (level r E i) / exp (offset r (state (coupled ι r) E)) := by
  rw [eq_div_iff (exp_pos _).ne', ReadingStudy.load]
  conv_rhs => lhs; rw [level_eq cap E loads]
  rw [mul_assoc, ← exp_add, level, add_sub_cancel]

/-- At fixed load vector the common shift cancels from the comparison
of distinct levels. The shift may change in a different experiment. -/
theorem distinct (cap : r * Fintype.card ι < 1)
    (E : ι → ℝ) (loads : ∀ i, 0 ≤ E i) :
    (Finset.univ.image (level r E)).card = (Finset.univ.image E).card := by
  let scale := exp (offset r (state (coupled ι r) E))
  let f (z : ℝ) := ReadingStudy.load z / scale
  have eq : f ∘ level r E = E := funext fun i => (scaled_load cap E loads i).symm
  have mono : StrictMonoOn f (Set.Ici 0) := by
    intro x hx y _ h
    exact div_lt_div_of_pos_right (ReadingStudy.load_strict hx h) (exp_pos _)
  have incl : ↑(univ.image (level r E)) ⊆ Set.Ici (0 : ℝ) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact nonnegative cap E loads i
  have count := card_image_of_injOn (mono.injOn.mono incl)
  rw [image_image,eq] at count
  exact count.symm

end
end CouplingStudy
