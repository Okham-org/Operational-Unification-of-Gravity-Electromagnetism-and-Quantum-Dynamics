import DynamicMaxwell
import HilbertMatter

/-!
Electromagnetic Hilbert variation at a conformal metric. We hold the
covariant two-form fixed and vary every entry of the inverse metric.
Only the base point of the curve is required to be diagonal. No symmetry
of its tangent is used.
-/
noncomputable section
namespace HilbertEM
open RelEinstein
open HilbertMatter (q0 g)

/-- √|det g| in terms of the inverse metric q. -/
def volume (q : Tensor) : ℝ := absDet q ^ (-(1:ℝ)/2)

/-- The contraction qᵏˡ Fᵢₖ Fⱼₗ, without the trace term. -/
def partialStress (F q : Tensor) : Tensor := fun i =>
  ∑ x : Index, q x * F (i.1,x.1) * F (i.2,x.2)

/-- The contraction qⁱʲ qᵏˡ Fᵢₖ Fⱼₗ. -/
def invariant (F q : Tensor) := pair (partialStress F q) q

def density (F q : Tensor) := -volume q * invariant F q / 4

theorem volume_eq (a : ℝ) (ha : 0 < a) : volume (q0 a) = a^4 := by
  have he : absDet (q0 a) = a^(-(8:ℝ)) := by
    rw [HilbertMatter.determinant a ha, Real.rpow_neg ha.le]
    norm_num
  rw [volume, he, ← Real.rpow_mul ha.le]
  norm_num

theorem volume_deriv (a : ℝ) (ha : 0 < a) {q : ℝ → Tensor} {h : Tensor}
    (hq : q 0 = q0 a) (hd : ∀ i, HasDerivAt (fun t => q t i) (h i) 0) :
    HasDerivAt (fun t => volume (q t)) (-(a^4)/2 * pair (g a) h) 0 := by
  have dj := jacobi (show mat (g a) * mat (q 0) = 1 by rw [hq]; exact HilbertMatter.inverse a ha)
    (HilbertMatter.symmetric a) hd
  have hn : absDet (q 0) ≠ 0 := by rw [hq, HilbertMatter.determinant a ha]; positivity
  have D := HilbertMatter.free_pow (-(1:ℝ)/2) dj hn
  change HasDerivAt (fun t => volume (q t))
    (absDet (q 0) * pair (g a) h * (-(1:ℝ)/2) * (volume (q 0) / absDet (q 0))) _ at D
  rw [hq,volume_eq a ha,HilbertMatter.determinant a ha] at D
  convert D using 1
  field_simp

theorem partial_deriv (F : Tensor) {q : ℝ → Tensor} {h : Tensor}
    (hd : ∀ i, HasDerivAt (fun t => q t i) (h i) 0) (i : Index) :
    HasDerivAt (fun t => partialStress F (q t) i) (partialStress F h i) 0 := by
  unfold partialStress
  apply HasDerivAt.fun_sum
  intro x _
  exact ((hd x).mul_const _).mul_const _

theorem pair_rotate (F q h : Tensor) (hF : ∀ i j : Fin 4, F (i,j) = -F (j,i)) :
    pair q (partialStress F h) = pair (partialStress F q) h := by
  simp only [pair,partialStress,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hF j.1 i.1, hF j.2 i.2]
  ring

theorem invariant_deriv (F : Tensor) (hF : ∀ i j : Fin 4, F (i,j) = -F (j,i))
    {q : ℝ → Tensor} {h : Tensor} (hd : ∀ i, HasDerivAt (fun t => q t i) (h i) 0) :
    HasDerivAt (fun t => invariant F (q t)) (2 * pair (partialStress F (q 0)) h) 0 := by
  have D := contract_deriv (a := fun t => partialStress F (q t)) (partial_deriv F hd) hd
  rw [pair_rotate _ _ _ hF,← two_mul] at D
  exact D

theorem invariant_eq (a : ℝ) (F : Tensor) :
    invariant F (q0 a) = Stress.invariant F / a^4 := by
  simp only [invariant,pair,partialStress,Fintype.sum_prod_type,q0,ite_mul,mul_ite,
    zero_mul,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Stress.invariant,
    Finset.sum_div,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold Stress.sign
  ring

theorem density_eq (a : ℝ) (ha : 0 < a) (F : Tensor) :
    density F (q0 a) = -Stress.invariant F / 4 := by
  rw [density,volume_eq a ha,invariant_eq]
  field_simp

theorem stress_pair (a : ℝ → ℝ) (p : X) (F h : Tensor) :
    pair (DynamicMaxwell.stress a p F) h =
      pair (partialStress F (q0 (a (p 0)))) h -
        invariant F (q0 (a (p 0))) / 4 * pair (g (a (p 0))) h := by
  rw [invariant_eq,← DynamicMaxwell.scalar_scale]
  simp only [pair, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold DynamicMaxwell.stress partialStress
  rw [Fintype.sum_prod_type]
  change ((∑ l : Fin 4, ∑ k : Fin 4, q0 (a (p 0)) (l,k) * F (i.1,l) * F (i.2,k)) -
      g (a (p 0)) i * DynamicMaxwell.scalarF a p F / 4) * h i = _
  ring

theorem hilbert (a : ℝ → ℝ) (p : X) (F : Tensor) (ha : 0 < a (p 0))
    (hF : ∀ i j : Fin 4, F (i,j) = -F (j,i)) {q : ℝ → Tensor} {h : Tensor}
    (hq : q 0 = q0 (a (p 0))) (hd : ∀ i, HasDerivAt (fun t => q t i) (h i) 0) :
    HasDerivAt (fun t => density F (q t))
      (-(a (p 0))^4/2 * pair (DynamicMaxwell.stress a p F) h) 0 := by
  have D := ((volume_deriv _ ha hq hd).fun_neg.fun_mul
    (invariant_deriv F hF hd)).div_const 4
  rw [hq,volume_eq _ ha] at D
  convert D using 1
  · rfl
  rw [stress_pair]
  ring

theorem form_skew (E B : MaxwellXYZ.Field) (p : X) (i j : Fin 4) :
    CurvedMaxwell.form E B p (i,j) = -CurvedMaxwell.form E B p (j,i) := by
  fin_cases i <;> fin_cases j <;> simp [CurvedMaxwell.form,Stress.faraday]

theorem wave_hilbert (a : ℝ → ℝ) (p : X) (E B : MaxwellXYZ.Field) (ha : 0 < a (p 0))
    {q : ℝ → Tensor} {h : Tensor}
    (hq : q 0 = q0 (a (p 0))) (hd : ∀ i, HasDerivAt (fun t => q t i) (h i) 0) :
    HasDerivAt (fun t => density (CurvedMaxwell.form E B p) (q t))
      (-(a (p 0))^4/2 * pair (DynamicMaxwell.stress a p (CurvedMaxwell.form E B p)) h) 0 :=
  hilbert a p _ ha (form_skew E B p) hq hd

theorem wave_density (a : ℝ) (ha : 0 < a) (E B : MaxwellXYZ.Field) (p : X) :
    density (CurvedMaxwell.form E B p) (q0 a) =
      let e := E (p 0) (p 1) (p 2) (p 3)
      let b := B (p 0) (p 1) (p 2) (p 3)
      (Stress.inner3 e e - Stress.inner3 b b) / 2 := by
  have he (F : Tensor) : Stress.invariant (-F) = Stress.invariant F := by
    simp [Stress.invariant]
  rw [density_eq a ha,CurvedMaxwell.form,he,Stress.contraction]
  dsimp only
  ring

/-- All sixteen components are determined by testing affine curves. -/
theorem stress_unique (a : ℝ → ℝ) (p : X) (F : Tensor) (ha : 0 < a (p 0))
    (hF : ∀ i j : Fin 4, F (i,j) = -F (j,i)) (T : Tensor)
    (ht : ∀ h : Tensor, HasDerivAt (fun t : ℝ => density F (q0 (a (p 0)) + t • h))
      (-(a (p 0))^4/2 * pair T h) 0) :
    T = DynamicMaxwell.stress a p F := by
  funext i
  let h : Tensor := fun j => if i = j then 1 else 0
  have hd : ∀ j, HasDerivAt (fun t : ℝ => (q0 (a (p 0)) + t • h) j) (h j) 0 := by
    intro j
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (h j)).const_add (q0 (a (p 0)) j))
  have D := (ht h).unique (hilbert a p F ha hF (q := fun t => q0 (a (p 0)) + t • h)
    (by simp) hd)
  have hn : -(a (p 0))^4/2 ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ ha.ne')) two_ne_zero
  simpa [pair,h] using mul_left_cancel₀ hn D

end HilbertEM
