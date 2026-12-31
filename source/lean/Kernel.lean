import Response

/-!
# A positive kernel from the measured rates

Writing D = diag(exp u), the negative differential of the rates is
D (L + diag(E * exp u))⁻¹ D. The proofs use the linearized balance
instead of assuming any properties of a matrix inverse.
-/

noncomputable section
namespace KernelStudy
open Real ResponseStudy

variable {ι : Type} [Fintype ι]
variable (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (E u : ι → ℝ)

def gram : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := -(susceptibility L E u).toLinearMap

theorem gram_apply (v : ι → ℝ) : gram L E u v = -(susceptibility L E u v) := rfl

variable (positive : ∀ w : ι → ℝ, w ≠ 0 → 0 < ∑ i, w i * L w i)
variable (loads : ∀ i, 0 ≤ E i)
include positive loads

theorem gram_symm (symm : ∀ a b : ι → ℝ, (∑ i, a i * L b i) = ∑ i, b i * L a i)
    (v w : ι → ℝ) :
    (∑ i, v i * gram L E u w i) = ∑ i, w i * gram L E u v i := by
  simp only [gram_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib,
    reciprocal L E u symm positive loads v w]

theorem gram_positive (v : ι → ℝ) (ne : v ≠ 0) :
    0 < ∑ i, v i * gram L E u v i := by
  have hn : response L E u v ≠ 0 := by
    intro h
    apply ne
    funext i
    have q := congrFun (linearized L E u positive loads v) i
    rw [h, map_zero, Pi.zero_apply, Pi.neg_apply, source_apply] at q
    exact (mul_eq_zero.mp (neg_eq_zero.mp q.symm)).resolve_left (exp_pos _).ne'
  apply lt_of_lt_of_eq (hessian_positive L E u positive loads _ hn)
  apply Finset.sum_congr rfl
  intro i _
  rw [linearized L E u positive loads, Pi.neg_apply, source_apply, gram_apply,
      Pi.neg_apply, susceptibility_apply]
  ring

theorem gram_bijective : Function.Bijective (gram L E u) := by
  have inj : Function.Injective (gram L E u) := by
    intro a b h
    by_contra hn
    have z := gram_positive L E u positive loads (a-b) (sub_ne_zero.mpr hn)
    rw [map_sub,h,sub_self] at z
    simp at z
  exact ⟨inj,(LinearMap.injective_iff_surjective (f := gram L E u)).mp inj⟩

/-- An inverse-free reconstruction equation. -/
theorem recover_action (v : ι → ℝ) :
    L (fun i => gram L E u v i / exp (u i)) =
      fun i => exp (u i) * v i - E i * gram L E u v i := by
  have h : (fun i => gram L E u v i / exp (u i)) = -(response L E u v) := by
    funext i
    rw [gram_apply, Pi.neg_apply, susceptibility_apply, neg_div,
        mul_div_cancel_left₀ _ (exp_pos _).ne']
    rfl
  rw [h,map_neg]
  funext i
  have z := congrFun (linearized L E u positive loads v) i
  rw [hessian_apply, Pi.neg_apply, source_apply] at z
  simp only [Pi.neg_apply, gram_apply, susceptibility_apply]
  linarith

/-- The measured rates, their full response, and the known loads identify L. -/
theorem identify (M : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (w : ι → ℝ)
    (posM : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, x i * M x i)
    (same : rates u = rates w) (data : gram L E u = gram M E w) : L = M := by
  have uw : u = w := funext fun i => exp_injective (congrFun same i)
  subst w
  apply LinearMap.ext
  intro x
  obtain ⟨v,hv⟩ := (gram_bijective L E u positive loads).2 (fun i => exp (u i) * x i)
  have ex : (fun i => gram L E u v i / exp (u i)) = x := by
    funext i
    rw [hv]
    exact mul_div_cancel_left₀ _ (exp_pos _).ne'
  have a := recover_action L E u positive loads v
  have b := recover_action M E u posM loads v
  rw [← data] at b
  rw [ex] at a b
  exact a.trans b.symm

omit loads in
theorem unloaded_inverse (v : ι → ℝ) : L (gram L 0 0 v) = v := by
  simpa using recover_action L 0 0 positive (fun _ => le_rfl) v

end KernelStudy
end
