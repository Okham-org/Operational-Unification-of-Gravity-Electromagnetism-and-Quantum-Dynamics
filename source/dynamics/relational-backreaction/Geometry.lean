import Radiation

/-!
Conformal spatially flat FLRW metric in 3+1 dimensions, signature (-,+,+,+).
All scale factor hypotheses are local. The connection and curvature below are
calculated from the metric by coordinate differentiation. The finite sums in
Radiation are reused for the part of Ricci quadratic in a'/a.
-/
noncomputable section
namespace Geometry
open RelEinstein
open Radiation (I d D coeff)
open scoped Topology

def metric (a : ℝ → ℝ) (p : X) : Tensor := fun i =>
  if i.1 = i.2 then Stress.sign i.1 * (a (p 0))^2 else 0

def inverse (a : ℝ → ℝ) (p : X) : Tensor := fun i =>
  if i.1 = i.2 then Stress.sign i.1 / (a (p 0))^2 else 0

theorem inverse_eq (a : ℝ → ℝ) (p : X) (ha : 0 < a (p 0)) :
    mat (metric a p) * mat (inverse a p) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, mat, Matrix.of_apply, metric, inverse, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.one_apply]
  split
  · have hh : Stress.sign i ^ 2 = 1 := by unfold Stress.sign; split <;> norm_num
    field_simp
    nlinarith
  · ring

theorem metric_partial (a : ℝ → ℝ) (u : ℝ) (p : X) (da : HasDerivAt a u (p 0))
    (i j k : I) :
    HasDerivAt (fun s => metric a (Function.update p i s) (j,k))
      (2*a (p 0)*u * D i j k) (p i) := by
  by_cases hj : j=k
  · by_cases hi : i=0
    · subst i
      simp only [metric,D,hj,Function.update_self, and_self,ite_true]
      convert ((da.fun_pow 2).const_mul (Stress.sign k)) using 1
      norm_num
      ring
    · simp only [metric,D,hi,hj,Function.update_of_ne (Ne.symm hi), false_and,
        ite_false, ite_true,mul_zero]
      exact hasDerivAt_const _ _
  · simp only [metric,D,hj,and_false,ite_false,mul_zero]
    exact hasDerivAt_const _ _

def connection (a : ℝ → ℝ) (p : X) (i j k : I) : ℝ :=
  (∑ l : I, inverse a p (i,l) * (
    d j (fun x => metric a x (k,l)) p + d k (fun x => metric a x (j,l)) p -
    d l (fun x => metric a x (j,k)) p))/2

theorem christoffel (a : ℝ → ℝ) (u : ℝ) (p : X) (da : HasDerivAt a u (p 0))
    (i j k : I) :
    connection a p i j k = coeff i j k * (u / a (p 0)) := by
  simp only [connection, inverse, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,d]
  rw [(metric_partial a u p da j k i).deriv, (metric_partial a u p da k j i).deriv,
      (metric_partial a u p da i j k).deriv]
  unfold coeff
  by_cases h : a (p 0) = 0
  · simp [h]
  · field_simp

theorem connection_partial (a v : ℝ → ℝ) (w : ℝ) (p : X)
    (ha : 0 < a (p 0)) (da : ∀ᶠ s in 𝓝 (p 0), HasDerivAt a (v s) s)
    (dv : HasDerivAt v w (p 0)) (l i j k : I) :
    HasDerivAt (fun s => connection a (Function.update p l s) i j k)
      ((if l=0 then coeff i j k else 0) * (w / a (p 0) - (v (p 0) / a (p 0))^2))
      (p l) := by
  by_cases hl : l=0
  · subst l
    simp only [ite_true]
    have dh : HasDerivAt (fun s => v s / a s)
        (w / a (p 0) - (v (p 0) / a (p 0))^2) (p 0) := by
      convert dv.fun_div da.self_of_nhds ha.ne' using 1
      field_simp
    refine (dh.const_mul (coeff i j k)).congr_of_eventuallyEq ?_
    filter_upwards [da] with s hs
    simpa only [Function.update_self] using
      christoffel a (v s) (Function.update p 0 s) (by simpa only [Function.update_self] using hs) i j k
  · simp only [hl, ite_false, zero_mul]
    have hc (s : ℝ) : connection a (Function.update p l s) i j k =
        coeff i j k * (v (p 0) / a (p 0)) := by
      have hh : Function.update p l s 0 = p 0 := Function.update_of_ne (Ne.symm hl) _ _
      rw [christoffel a (v (p 0)) _ (by rw [hh]; exact da.self_of_nhds), hh]
    simp only [hc]
    exact hasDerivAt_const _ _

/-- Ricci via contracted derivatives and products of Christoffel symbols. -/
def ricci (a : ℝ → ℝ) (p : X) : Tensor := fun idx =>
  let j := idx.1
  let k := idx.2
  ∑ i : I, (d i (fun x => connection a x i j k) p -
            d k (fun x => connection a x i j i) p +
    ∑ l : I, (connection a p i i l * connection a p l j k -
               connection a p i k l * connection a p l j i))

def accelerationCoeff (j k : I) := ∑ i : I,
    ((if i=0 then coeff i j k else 0) - (if k=0 then coeff i j i else 0))

theorem accelerationCoeff_eq (j k : I) : accelerationCoeff j k =
    if j=k then (if j=0 then -3 else 1) else 0 := by
  fin_cases j <;> fin_cases k <;>
    norm_num [accelerationCoeff, Fin.sum_univ_four, coeff, D, Stress.sign]

theorem ricci_eq (a v : ℝ → ℝ) (w : ℝ) (p : X)
    (ha : 0 < a (p 0)) (da : ∀ᶠ s in 𝓝 (p 0), HasDerivAt a (v s) s)
    (dv : HasDerivAt v w (p 0)) (j k : I) :
    ricci a p (j,k) = accelerationCoeff j k * (w / a (p 0)) +
      Radiation.weight j k * (v (p 0) / a (p 0))^2 := by
  rw [← Radiation.num_eq]
  unfold ricci accelerationCoeff Radiation.num
  dsimp only
  rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsum : (∑ l : I, (connection a p i i l * connection a p l j k -
               connection a p i k l * connection a p l j i)) =
      (∑ l : I, (coeff i i l * coeff l j k - coeff i k l * coeff l j i)) *
        (v (p 0) / a (p 0))^2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [christoffel a (v (p 0)) p da.self_of_nhds]
    ring
  rw [hsum,d,d,(connection_partial a v w p ha da dv i i j k).deriv,
      (connection_partial a v w p ha da dv k i j i).deriv]
  by_cases hi : i=0 <;> by_cases hk : k=0 <;> simp only [hi,hk,ite_false,ite_true] <;> ring

def scalarCurv (a : ℝ → ℝ) (p : X) := pair (inverse a p) (ricci a p)

theorem scalar_eq (a v : ℝ → ℝ) (w : ℝ) (p : X)
    (ha : 0 < a (p 0)) (da : ∀ᶠ s in 𝓝 (p 0), HasDerivAt a (v s) s)
    (dv : HasDerivAt v w (p 0)) : scalarCurv a p = 6*w / (a (p 0))^3 := by
  simp only [scalarCurv, pair, Fintype.sum_prod_type, Fin.sum_univ_four, inverse,
    ricci_eq a v w p ha da dv, accelerationCoeff_eq]
  norm_num [Stress.sign,Radiation.weight]
  ring

def einsteinTensor (a : ℝ → ℝ) (p : X) : Tensor := fun i =>
  ricci a p i - scalarCurv a p / 2 * metric a p i

theorem einstein_eq (a v : ℝ → ℝ) (w : ℝ) (p : X)
    (ha : 0 < a (p 0)) (da : ∀ᶠ s in 𝓝 (p 0), HasDerivAt a (v s) s)
    (dv : HasDerivAt v w (p 0)) (j k : I) :
    einsteinTensor a p (j,k) =
      if j=k then (if j=0 then 3*(v (p 0)/a (p 0))^2
        else (v (p 0)/a (p 0))^2 - 2*w/a (p 0)) else 0 := by
  rw [einsteinTensor,scalar_eq a v w p ha da dv,ricci_eq a v w p ha da dv,accelerationCoeff_eq]
  by_cases hj : j=k
  · subst k
    by_cases h : j=0 <;> simp [metric,Stress.sign,Radiation.weight,h] <;> field_simp <;> ring
  · simp [metric,Radiation.weight,hj]

/-- Covariant components. The energy density and pressure measured in an
orthonormal comoving tetrad are rho/a⁴ and P/a⁴. -/
def source (a : ℝ → ℝ) (p : X) (rho P : ℝ) : Tensor := fun i =>
  (if i.1 = i.2 then (if i.1 = 0 then rho else P) else 0) / (a (p 0))^2

theorem einstein_iff (a v : ℝ → ℝ) (w κ : ℝ) (p : X)
    (ha : 0 < a (p 0)) (da : ∀ᶠ s in 𝓝 (p 0), HasDerivAt a (v s) s)
    (dv : HasDerivAt v w (p 0)) (rho P : ℝ) :
    (∀ i, einsteinTensor a p i = κ * source a p rho P i) ↔
      3*(v (p 0))^2 = κ*rho ∧ (v (p 0))^2 - 2*a (p 0)*w = κ*P := by
  constructor
  · intro h
    have h₀ := h (0,0)
    have h₁ := h (1,1)
    rw [einstein_eq a v w p ha da dv] at h₀ h₁
    norm_num [source] at h₀ h₁
    field_simp at h₀ h₁
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₀,h₁⟩ ⟨i,j⟩
    rw [einstein_eq a v w p ha da dv]
    by_cases hij : i=j
    · subst j
      by_cases hi : i=0 <;> simp [source,hi] <;> field_simp <;> linarith
    · simp [source,hij]

def total (a rho P : ℝ → ℝ) (p : X) := source a p (rho (p 0)) (P (p 0))

/-- Only the time derivative of the energy density occurs in this contraction. -/
theorem tensor_partial (a rho P : ℝ → ℝ) (u r : ℝ) (p : X)
    (ha : 0 < a (p 0)) (da : HasDerivAt a u (p 0)) (dr : HasDerivAt rho r (p 0))
    (i j : I) :
    HasDerivAt (fun s => total a rho P (Function.update p i s) (i,j))
      (if i=0 ∧ j=0 then (a (p 0) * r - 2 * u * rho (p 0)) / (a (p 0))^3 else 0)
      (p i) := by
  by_cases hi : i=0
  · subst i
    by_cases hj : j=0
    · subst j
      simp only [total,source,Function.update_self,ite_true,and_self]
      convert dr.fun_div (da.fun_pow 2) (pow_ne_zero 2 ha.ne') using 1
      norm_num
      field_simp
    · simp [total,source,hj,Ne.symm hj]
      exact hasDerivAt_const _ _
  · simp only [total,source,Function.update_of_ne (Ne.symm hi),hi,false_and,ite_false]
    exact hasDerivAt_const _ _

/-- Covariant divergence ∇^μ T_{μν} for this diagonal metric. -/
def divergence (a : ℝ → ℝ) (T : X → Tensor) (p : X) (j : I) :=
  ∑ i : I, inverse a p (i,i) *
    (d i (fun q => T q (i,j)) p - ∑ l : I,
      (connection a p l i i * T p (l,j) + connection a p l i j * T p (i,l)))

theorem divergence_eq (a rho P : ℝ → ℝ) (u r : ℝ) (p : X)
    (ha : 0 < a (p 0)) (da : HasDerivAt a u (p 0)) (dr : HasDerivAt rho r (p 0))
    (j : I) :
    divergence a (total a rho P) p j =
      if j=0 then (u * (rho (p 0) - 3 * P (p 0)) - a (p 0) * r) / (a (p 0))^5
      else 0 := by
  have hd (i : I) := (tensor_partial a rho P u r p ha da dr i j).deriv
  simp only [divergence,Fin.sum_univ_four,inverse,d,hd,christoffel a u p da]
  fin_cases j <;> norm_num [total,source,coeff,D,Stress.sign]
  field_simp
  ring

theorem conserved_iff (a rho P : ℝ → ℝ) (u r : ℝ) (p : X)
    (ha : 0 < a (p 0)) (da : HasDerivAt a u (p 0)) (dr : HasDerivAt rho r (p 0)) :
    (∀ j, divergence a (total a rho P) p j = 0) ↔
      a (p 0) * r = u * (rho (p 0) - 3 * P (p 0)) := by
  constructor
  · intro h
    have hh := h 0
    rw [divergence_eq a rho P u r p ha da dr,ite_eq_left rfl,
        div_eq_zero_iff] at hh
    exact (sub_eq_zero.mp (hh.resolve_right (pow_ne_zero 5 ha.ne'))).symm
  · intro h j
    rw [divergence_eq a rho P u r p ha da dr,h,sub_self,zero_div,ite_self]

end Geometry
