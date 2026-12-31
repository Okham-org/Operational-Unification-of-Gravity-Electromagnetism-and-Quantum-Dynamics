import Observable

/-!
# Rescaling stiffness and the unit of load

Multiplying both the operator and the load by p > 0 preserves equilibrium.
A fixed additive probe then sees 1/p of its former response while a
fractional probe sees the same response. The change of profile coordinates
is invertible, so the exact affine dimension is unchanged.
-/
namespace ScaleStudy
noncomputable section
open Real Matrix PathWorkStudy GeometryStudy ResponseStudy ReadingStudy ObservableStudy

variable {ι : Type} [Fintype ι] {p : ℝ} (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))

theorem symmetry (sy : ∀ a b : ι → ℝ, (∑ i, a i * L b i) = ∑ i, b i * L a i)
    (a b : ι → ℝ) :
    (∑ i, a i * (p • L) b i) = ∑ i, b i * (p • L) a i := by
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm _ p,
    ← Finset.mul_sum, sy a b]

theorem positive (hp : 0 < p) (pos : ∀ a : ι → ℝ, a ≠ 0 → 0 < ∑ i, a i * L a i)
    (a : ι → ℝ) (ha : a ≠ 0) : 0 < ∑ i, a i * (p • L) a i := by
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm _ p, ← Finset.mul_sum]
  exact mul_pos hp (pos _ ha)

omit [Fintype ι] in
theorem scaled_loads (hp : 0 < p) {E : ι → ℝ} (loads : ∀ i, 0 ≤ E i) (i : ι) :
    0 ≤ (p • E) i := mul_nonneg hp.le (loads i)

theorem motion (hp : 0 < p) (pos : ∀ a : ι → ℝ, a ≠ 0 → 0 < ∑ i, a i * L a i)
    (E : ι → ℝ) (loads : ∀ i, 0 ≤ E i) (u v : ι → ℝ) :
    response (p • L) (p • E) u (p • v) = response L E u v := by
  let H := hessian L E u
  have inj : Function.Injective H := by
    intro a b eq
    by_contra ne
    have strict := hessian_positive L E u pos loads (a-b) (sub_ne_zero.mpr ne)
    have z : H (a-b) = 0 := by rw [map_sub,eq,sub_self]
    change 0 < ∑ i, (a-b) i * H (a-b) i at strict
    simp [z] at strict
  apply inj
  unfold H
  rw [linearized L E u pos loads v]
  funext i
  have h := congrFun (linearized (p • L) (p • E) u (positive L hp pos) (scaled_loads hp loads) (p • v)) i
  rw [hessian_apply,Pi.neg_apply,source_apply] at h ⊢
  simp only [LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul] at h
  apply mul_left_cancel₀ hp.ne'
  linarith only [h]

variable [DecidableEq ι] (hp : 0 < p)
variable (sy : ∀ a b : ι → ℝ, (∑ i, a i * L b i) = ∑ i, b i * L a i)
variable (pos : ∀ a : ι → ℝ, a ≠ 0 → 0 < ∑ i, a i * L a i)
variable (E : ι → ℝ) (loads : ∀ i, 0 ≤ E i)
include hp sy pos loads

theorem fixed_state : state (p • L) (p • E) = state L E := by
  apply EnvelopeStudy.unique _ _ _ _ (symmetry L sy) (positive L hp pos) (scaled_loads hp loads)
    (state_equilibrium _ (symmetry L sy) (positive L hp pos) _ (scaled_loads hp loads))
  intro i
  simp only [LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_add,
    state_equilibrium L sy pos E loads i,mul_zero]

theorem fixed_fraction (v : ι → ℝ) :
    responseGram (p • L) (p • E) (p • v) = responseGram L E v := by
  funext i
  simp only [responseGram, fixed_state L hp sy pos E loads, KernelStudy.gram_apply,
    Pi.neg_apply,susceptibility_apply,motion L hp pos E loads]

theorem fixed_amount (v : ι → ℝ) :
    responseGram (p • L) (p • E) v = p⁻¹ • responseGram L E v := by
  rw [← fixed_fraction L hp sy pos E loads v, map_smul, inv_smul_smul₀ hp.ne']

def change (p : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, p⁻¹, 0; 0, 0, 1]

theorem row (i : ι) :
    signal (p • L) (p • E) i = signal L E i ᵥ* change p := by
  have h : clocks (p • L) (p • E) = clocks L E := by
    rw [clocks,clocks,fixed_state L hp sy pos E loads]
  simp only [signal,h,fixed_fraction L hp sy pos E loads]
  rw [fixed_amount L hp sy pos E loads]
  funext k
  fin_cases k <;> simp [change, Matrix.vecMul, dotProduct, Fin.sum_univ_three, mul_comm]

theorem same_rank (a : ι) :
    (displacements (signal (p • L) (p • E)) a).rank =
      (displacements (signal L E) a).rank := by
  have eq : displacements (signal (p • L) (p • E)) a =
      displacements (signal L E) a * change p := by
    apply Matrix.ext
    intro i j
    rw [mul_apply_eq_vecMul]
    change (signal (p • L) (p • E) i - signal (p • L) (p • E) a) j =
      ((signal L E i - signal L E a) ᵥ* change p) j
    rw [sub_vecMul, row L hp sy pos E loads, row L hp sy pos E loads]
  rw [eq]
  apply Matrix.rank_mul_eq_left_of_det_ne_zero
  norm_num [change,Matrix.det_fin_three,hp.ne']

omit hp sy pos loads in
theorem scaled_law [Nonempty ι] {p r : ℝ} (hp : 0 < p)
    (cap : r * Fintype.card ι < 1) (E : ι → ℝ) (loads : ∀ i, 0 ≤ E i) :
    IsLeast {k : ℕ | ∃ v : ι → EuclideanSpace ℝ (Fin k),
      ObservableStudy.records (ReadingStudy.signal (p • CouplingStudy.coupled ι r) E) v}
      (min 3 ((Finset.univ.image E).card - 1)) := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  let F : ι → ℝ := p⁻¹ • E
  have nn : ∀ i, 0 ≤ F i := scaled_loads (inv_pos.mpr hp) loads
  have rank := same_rank (CouplingStudy.coupled ι r) hp (CouplingStudy.symm r)
    (CouplingStudy.positive cap) F nn a
  have recov : p • F = E := smul_inv_smul₀ hp.ne' E
  have card : (Finset.univ.image F).card = (Finset.univ.image E).card := by
    let f : ℝ → ℝ := fun x => p⁻¹ * x
    have inj : Function.Injective f := fun _ _ h => mul_left_cancel₀ (inv_ne_zero hp.ne') h
    change (Finset.univ.image (f ∘ E)).card = _
    rw [← Finset.image_image, Finset.card_image_of_injective _ inj]
  rw [recov, rank_formula cap F nn, card] at rank
  rw [← rank]
  exact exact_dimension _ a

end
end ScaleStudy
