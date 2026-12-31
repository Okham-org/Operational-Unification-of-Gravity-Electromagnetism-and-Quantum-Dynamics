import Minimum
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

/-!
# Response of a finite, pinned, nonlinear source model

The field lives on the sites left after removing the reservoir.
Its linear operator is fixed, symmetric and strictly positive.
Only the prescribed action uses an exponential. All derivative and
invertibility assertions for this action are proved below.
-/
noncomputable section
namespace ResponseStudy
open Filter Topology Real MinimumStudy
open scoped ContDiff

variable {ι : Type} [Fintype ι]
variable (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (E u : ι → ℝ)

def balance (p : (ι → ℝ) × (ι → ℝ)) (i : ι) : ℝ :=
  L p.2 i + p.1 i * exp (p.2 i)

def jac : ((ι → ℝ) × (ι → ℝ)) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ) ∘L L.toContinuousLinearMap ∘L
      ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)) +
    (E i • (exp (u i) • ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ) ∘L
       ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ))) +
    exp (u i) • ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ) ∘L ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)))

theorem jacobian :
    HasStrictFDerivAt (balance L) (jac L E u) (E,u) := by
  apply hasStrictFDerivAt_pi.mpr
  intro i
  have hp := hasStrictFDerivAt_fst (𝕜 := ℝ) (p := (E,u))
  have hq := hasStrictFDerivAt_snd (𝕜 := ℝ) (p := (E,u))
  have hl := L.toContinuousLinearMap.hasStrictFDerivAt.comp (E,u) hq
  have a := (hasStrictFDerivAt_apply (𝕜 := ℝ) i E).comp (E,u) hp
  have b := (hasStrictFDerivAt_apply (𝕜 := ℝ) i u).comp (E,u) hq
  have d := (hasStrictFDerivAt_apply (𝕜 := ℝ) i (L u)).comp (E,u) hl
  exact d.add (a.mul b.exp)

def hessian : (ι → ℝ) →L[ℝ] (ι → ℝ) := jac L E u ∘L ContinuousLinearMap.inr ℝ (ι → ℝ) (ι → ℝ)

theorem hessian_apply (w : ι → ℝ) (i : ι) :
    hessian L E u w i = L w i + E i * (exp (u i) * w i) := by
  change L w i + (E i * (exp (u i)*w i) + exp (u i)*(0 : ℝ)) = _
  ring

theorem hessian_positive
    (positive : ∀ w : ι → ℝ, w ≠ 0 → 0 < ∑ i, w i * L w i)
    (loads : ∀ i, 0 ≤ E i) (w : ι → ℝ) (ne : w ≠ 0) :
    0 < ∑ i, w i * hessian L E u w i := by
  apply lt_of_lt_of_le (positive w ne)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hessian_apply, mul_add]
  apply le_add_of_nonneg_right
  rw [show w i * (E i * (exp (u i) * w i)) = E i * exp (u i) * (w i)^2 by ring]
  exact mul_nonneg (mul_nonneg (loads i) (exp_pos _).le) (sq_nonneg _)

theorem nonsingular
    (positive : ∀ w : ι → ℝ, w ≠ 0 → 0 < ∑ i, w i * L w i)
    (loads : ∀ i, 0 ≤ E i) :
    (hessian L E u).IsInvertible := by
  let H := hessian L E u
  have inj : Function.Injective H := by
    intro x y heq
    by_contra hn
    have z := hessian_positive L E u positive loads (x-y) (sub_ne_zero.mpr hn)
    have h : hessian L E u (x-y) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr heq
    simp [h] at z
  have bij : Function.Bijective H.toLinearMap :=
    ⟨inj, (LinearMap.injective_iff_surjective (f := H.toLinearMap)).mp inj⟩
  exact ⟨(LinearEquiv.ofBijective H.toLinearMap bij).toContinuousLinearEquiv, rfl⟩

def sourceDerivative : (ι → ℝ) →L[ℝ] (ι → ℝ) := jac L E u ∘L ContinuousLinearMap.inl ℝ (ι → ℝ) (ι → ℝ)

theorem source_apply (w : ι → ℝ) (i : ι) :
    sourceDerivative L E u w i = exp (u i) * w i := by
  change L 0 i + (E i * (exp (u i) * 0) + exp (u i) * w i) = _
  simp

/-- Linear response of the potential to a change of the local loads. -/
def response : (ι → ℝ) →L[ℝ] (ι → ℝ) := -(hessian L E u).inverse ∘L sourceDerivative L E u

theorem linearized
    (positive : ∀ w : ι → ℝ, w ≠ 0 → 0 < ∑ i, w i * L w i)
    (loads : ∀ i, 0 ≤ E i) (w : ι → ℝ) :
    hessian L E u (response L E u w) = -(sourceDerivative L E u w) := by
  change hessian L E u (-((hessian L E u).inverse (sourceDerivative L E u w))) = _
  rw [map_neg, (nonsingular L E u positive loads).self_apply_inverse]

theorem local_branch
    (positive : ∀ w : ι → ℝ, w ≠ 0 → 0 < ∑ i, w i * L w i)
    (loads : ∀ i, 0 ≤ E i) (eq : ∀ i, L u i + E i * exp (u i) = 0) :
    ∃ U : (ι → ℝ) → (ι → ℝ), U E = u ∧ HasStrictFDerivAt U (response L E u) E ∧
        ∀ᶠ B in 𝓝 E, ∀ i, L (U B) i + B i * exp (U B i) = 0 := by
  have j := jacobian L E u
  have hi := nonsingular L E u positive loads
  refine ⟨j.implicitFunctionOfProdDomain hi, ?_, j.hasStrictFDerivAt_implicitFunctionOfProdDomain hi, ?_⟩
  · exact (j.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi).self_of_nhds.mp rfl
  · filter_upwards [j.eventually_apply_implicitFunctionOfProdDomain hi] with B he
    intro i
    exact (congrFun he i).trans (eq i)

theorem symmetric
    (symm : ∀ a b : ι → ℝ, (∑ i, a i * L b i) = ∑ i, b i * L a i)
    (v w : ι → ℝ) :
    (∑ i, v i * hessian L E u w i) = ∑ i, w i * hessian L E u v i := by
  simp only [hessian_apply, mul_add, Finset.sum_add_distrib, symm v w]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

def rates (v : ι → ℝ) (i : ι) := exp (v i)

theorem rates_jacobian (v : ι → ℝ) :
    HasStrictFDerivAt rates (sourceDerivative L E v) v := by
  have eq : sourceDerivative L E v = ContinuousLinearMap.pi
      (fun i => exp (v i) • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) := by
    ext w i
    exact source_apply L E v w i
  rw [eq]
  apply hasStrictFDerivAt_pi.mpr
  intro i
  exact (hasStrictFDerivAt_apply (𝕜 := ℝ) i v).exp

/-- Derivative of rates, not log rates. -/
def susceptibility : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  sourceDerivative L E u ∘L response L E u

theorem susceptibility_apply (v : ι → ℝ) (i : ι) :
    susceptibility L E u v i = exp (u i) * response L E u v i :=
  source_apply L E u (response L E u v) i

theorem reciprocal
    (symm : ∀ a b : ι → ℝ, (∑ i, a i * L b i) = ∑ i, b i * L a i)
    (positive : ∀ w : ι → ℝ, w ≠ 0 → 0 < ∑ i, w i * L w i)
    (loads : ∀ i, 0 ≤ E i) (v w : ι → ℝ) :
    (∑ i, v i * susceptibility L E u w i) = ∑ i, w i * susceptibility L E u v i := by
  have h := symmetric L E u symm (response L E u v) (response L E u w)
  rw [linearized L E u positive loads, linearized L E u positive loads] at h
  simp only [Pi.neg_apply, source_apply, mul_neg, Finset.sum_neg_distrib, neg_inj] at h
  simp only [susceptibility_apply]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using h.symm

/-- Actual local equilibria, with the rate derivative and reciprocity.
For a load at the boundary, the branch extends to a neighbourhood.
Only its nonnegative loads are asserted to give global minima. -/
theorem equilibrium_response
    (symm : ∀ a b : ι → ℝ, (∑ i, a i * L b i) = ∑ i, b i * L a i)
    (positive : ∀ w : ι → ℝ, w ≠ 0 → 0 < ∑ i, w i * L w i)
    (loads : ∀ i, 0 ≤ E i) (eq : ∀ i, L u i + E i * exp (u i) = 0) :
    ∃ U : (ι → ℝ) → (ι → ℝ), U E = u ∧
        (∀ᶠ B in 𝓝 E, ∀ i, L (U B) i + B i * exp (U B i) = 0) ∧
        HasStrictFDerivAt (rates ∘ U) (susceptibility L E u) E ∧
        ∀ v w : ι → ℝ, (∑ i, v i * susceptibility L E u w i) =
                        ∑ i, w i * susceptibility L E u v i := by
  obtain ⟨U,h0,hd,he⟩ := local_branch L E u positive loads eq
  refine ⟨U,h0,he,?_,reciprocal L E u symm positive loads⟩
  have d := (rates_jacobian L E (U E)).comp E hd
  rw [h0] at d
  exact d

theorem branch
    (symm : ∀ a b : ι → ℝ, (∑ i, a i * L b i) = ∑ i, b i * L a i)
    (positive : ∀ w : ι → ℝ, w ≠ 0 → 0 < ∑ i, w i * L w i) :
    ∀ B : ι → ℝ, (∀ i, 0 ≤ B i) →
      ∃ U : (ι → ℝ) → (ι → ℝ), DifferentiableAt ℝ U B ∧
        ∀ᶠ C in 𝓝 B, ∀ i, L (U C) i + C i * exp (U C i) = 0 := by
  classical
  intro B pos
  obtain ⟨v, _, h⟩ := minimum L B symm positive pos
  obtain ⟨U, _, d, e⟩ := local_branch L B v positive pos h
  exact ⟨U, d.hasFDerivAt.differentiableAt, e⟩
end ResponseStudy
end
