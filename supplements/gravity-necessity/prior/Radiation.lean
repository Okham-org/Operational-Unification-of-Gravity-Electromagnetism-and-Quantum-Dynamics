import Stress

/-! Direct curvature computation on the expanding conformal FLRW patch.
The input source is the assigned sum of independent, redshifted Maxwell
stresses. This module tests its gravitational equations. It does not derive
that source from curved-space quantum matter or interacting Maxwell fields. -/
noncomputable section
namespace Radiation
open RelEinstein

abbrev I := Fin 4

def scale (c : ℝ) (p : X) := c * p 0

def metric (c : ℝ) (p : X) : Tensor := fun i =>
  if i.1 = i.2 then Stress.sign i.1 * (scale c p)^2 else 0

def inverse (c : ℝ) (p : X) : Tensor := fun i =>
  if i.1 = i.2 then Stress.sign i.1 / (scale c p)^2 else 0

theorem inverse_eq (c : ℝ) (hc : 0 < c) (p : X) (hp : 0 < p 0) :
    mat (metric c p) * mat (inverse c p) = 1 := by
  ext i j
  have hn : scale c p ≠ 0 := (mul_pos hc hp).ne'
  simp only [Matrix.mul_apply, mat, Matrix.of_apply, metric, inverse, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.one_apply]
  split
  · have hh : Stress.sign i ^ 2 = 1 := by unfold Stress.sign; split <;> norm_num
    field_simp
    nlinarith
  · ring

def d (i : I) (f : X → ℝ) (p : X) :=
  deriv (fun s => f (Function.update p i s)) (p i)

def D (i j k : I) : ℝ := if i=0 ∧ j=k then Stress.sign j else 0

theorem metric_partial (c : ℝ) (p : X) (i j k : I) :
    HasDerivAt (fun s => metric c (Function.update p i s) (j,k))
      (2*c^2*p 0 * D i j k) (p i) := by
  by_cases hj : j=k
  · by_cases hi : i=0
    · subst i
      simp only [metric,scale,D,hj,Function.update_self, and_self,ite_true]
      convert ((((hasDerivAt_id' (p 0)).const_mul c).fun_pow 2).const_mul (Stress.sign k)) using 1
      norm_num
      ring
    · simp only [metric,scale,D,hi,hj,Function.update_of_ne (Ne.symm hi), false_and,
        ite_false, ite_true,mul_zero]
      exact hasDerivAt_const _ _
  · simp only [metric,D,hj,and_false,ite_false,mul_zero]
    exact hasDerivAt_const _ _

/-- Christoffel symbols Γⁱⱼₖ, calculated from the metric. -/
def connection (c : ℝ) (p : X) (i j k : I) : ℝ :=
  (∑ l : I, inverse c p (i,l) * (
    d j (fun x => metric c x (k,l)) p + d k (fun x => metric c x (j,l)) p -
    d l (fun x => metric c x (j,k)) p))/2

def coeff (i j k : I) := Stress.sign i * (D j k i + D k j i - D i j k)

/-- The algebraic equality extends by Lean's division convention through
zero. Only the positive-time patch is used for curvature and inversion. -/
theorem christoffel (c : ℝ) (hc : 0 < c) (p : X) (i j k : I) :
    connection c p i j k = coeff i j k / p 0 := by
  simp only [connection, inverse, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,d]
  rw [(metric_partial c p j k i).deriv, (metric_partial c p k j i).deriv,
      (metric_partial c p i j k).deriv]
  unfold scale coeff
  by_cases hp : p 0 = 0
  · simp [hp]
  · field_simp

theorem connection_partial (c : ℝ) (hc : 0 < c) (p : X) (hp : 0 < p 0)
    (l i j k : I) :
    HasDerivAt (fun s => connection c (Function.update p l s) i j k)
      ((if l=0 then -coeff i j k else 0) / (p 0)^2) (p l) := by
  simp only [christoffel c hc]
  by_cases hl : l=0
  · subst l
    simp only [Function.update_self,ite_true]
    simpa using (hasDerivAt_const (p 0) (coeff i j k)).fun_div (hasDerivAt_id' (p 0)) hp.ne'
  · simp only [Function.update_of_ne (Ne.symm hl),hl,ite_false,zero_div]
    exact hasDerivAt_const _ _

/-- Ricci tensor from derivatives and quadratic contractions of Γ. -/
def ricci (c : ℝ) (p : X) : Tensor := fun idx =>
  let j := idx.1
  let k := idx.2
  ∑ i : I, (d i (fun x => connection c x i j k) p -
            d k (fun x => connection c x i j i) p +
    ∑ l : I, (connection c p i i l * connection c p l j k -
               connection c p i k l * connection c p l j i))

def num (j k : I) := ∑ i : I,
    ((if i=0 then -coeff i j k else 0) - (if k=0 then -coeff i j i else 0) +
      ∑ l : I, (coeff i i l * coeff l j k - coeff i k l * coeff l j i))

theorem ricci_scale (c : ℝ) (hc : 0 < c) (p : X) (hp : 0 < p 0) (j k : I) :
    ricci c p (j,k) = num j k / (p 0)^2 := by
  unfold ricci num
  dsimp only
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [d,d,(connection_partial c hc p hp i i j k).deriv,
    (connection_partial c hc p hp k i j i).deriv,add_div,sub_div,Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [christoffel c hc,sub_div,div_mul_div_comm,sq]

def weight (j k : I) : ℝ := if j=k then (if j=0 then 3 else 1) else 0

theorem num_eq (j k : I) : num j k = weight j k := by
  fin_cases j <;> fin_cases k <;> norm_num [num, Fin.sum_univ_four, coeff, D, Stress.sign, weight]

theorem ricci_eq (c : ℝ) (hc : 0 < c) (p : X) (hp : 0 < p 0) (j k : I) :
    ricci c p (j,k) = weight j k / (p 0)^2 := by
  rw [ricci_scale c hc p hp,num_eq]

def scalarCurv (c : ℝ) (p : X) := pair (inverse c p) (ricci c p)

theorem scalar_zero (c : ℝ) (hc : 0 < c) (p : X) (hp : 0 < p 0) :
    scalarCurv c p = 0 := by
  simp only [scalarCurv, pair, Fintype.sum_prod_type, Fin.sum_univ_four, inverse, ricci_eq c hc p hp]
  norm_num [Stress.sign,weight]
  ring

/-- Coordinate components. The conformal factor is part of the chosen
physical source. In an orthonormal tetrad the components scale as a⁻⁴. -/
def source (c : ℝ) (p : X) (u v : Stress.V) : Tensor := fun i =>
  Stress.twelve u v i / (scale c p)^2

def tetrad (c : ℝ) (p : X) (T : Tensor) : Tensor := fun i =>
  T i / (scale c p)^2

theorem redshift (c : ℝ) (p : X) (u v : Stress.V) (i : Index) :
    tetrad c p (source c p u v) i = Stress.radiation i / (scale c p)^4 := by
  rw [tetrad,source,Stress.twelve_eq]
  ring

theorem radiation_eq (j k : I) : Stress.radiation (j,k) = 50 * weight j k := by
  fin_cases j <;> fin_cases k <;> norm_num [Stress.radiation,weight]

def einsteinTensor (c : ℝ) (p : X) : Tensor := fun i =>
  ricci c p i - scalarCurv c p / 2 * metric c p i

theorem einstein (c κ : ℝ) (hc : 0 < c) (hs : c^2 = 50*κ)
    (p : X) (hp : 0 < p 0) (u v : Stress.V) (i : Index) :
    einsteinTensor c p i = κ * source c p u v i := by
  rcases i with ⟨j,k⟩
  rw [einsteinTensor,scalar_zero c hc p hp,zero_div,zero_mul,sub_zero,
    ricci_eq c hc p hp,source,Stress.twelve_eq,radiation_eq,scale]
  field_simp
  rw [hs]
  ring

theorem einstein_iff (c κ : ℝ) (hc : 0 < c)
    (p : X) (hp : 0 < p 0) (u v : Stress.V) :
    (∀ i, einsteinTensor c p i = κ * source c p u v i) ↔ c^2 = 50*κ := by
  refine ⟨fun h => ?_,fun h => einstein c κ hc h p hp u v⟩
  have hh := h (1,1)
  rw [einsteinTensor,scalar_zero c hc p hp,zero_div,zero_mul,sub_zero,
    ricci_eq c hc p hp,source,Stress.twelve_eq,radiation_eq,scale] at hh
  norm_num [weight] at hh
  field_simp at hh
  linarith

/-- For every positive coupling constant the positive branch exists. -/
theorem expands (κ : ℝ) (hk : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : X, 0 < p 0 → ∀ u v : Stress.V, ∀ i : Index,
      einsteinTensor c p i = κ * source c p u v i := by
  have h : 0 < 50*κ := by positivity
  exact ⟨_, Real.sqrt_pos.mpr h,
    fun p hp u v i => einstein _ κ (Real.sqrt_pos.mpr h) (Real.sq_sqrt h.le) p hp u v i⟩

/-- The phases may vary arbitrarily from point to point. The sum of the
twelve sector stresses has no remaining dependence on them. -/
def total (c : ℝ) (u v : X → Stress.V) (p : X) := source c p (u p) (v p)

theorem tensor_partial (c : ℝ) (hc : 0 < c) (p : X) (hp : 0 < p 0) (u v : X → Stress.V)
    (l : I) (i : Index) :
    HasDerivAt (fun s => total c u v (Function.update p l s) i)
      (((if l=0 then -2 else 0)*Stress.radiation i)/((scale c p)^2*p 0)) (p l) := by
  simp only [total,source,Stress.twelve_eq,scale]
  by_cases hl : l=0
  · subst l
    simp only [Function.update_self,ite_true]
    have dh := ((hasDerivAt_id' (p 0)).const_mul c).fun_pow 2
    convert (hasDerivAt_const (p 0) (Stress.radiation i)).fun_div dh
      (show (c*p 0)^2 ≠ 0 by positivity) using 1
    norm_num
    field_simp
  · simp only [Function.update_of_ne (Ne.symm hl),hl,ite_false,zero_mul,zero_div]
    exact hasDerivAt_const _ _

/-- ∇^μ T_{μν} with the diagonal inverse metric. -/
def divergence (c : ℝ) (T : X → Tensor) (p : X) (j : I) :=
  ∑ i : I, inverse c p (i,i) *
    (d i (fun q => T q (i,j)) p - ∑ l : I,
      (connection c p l i i * T p (l,j) + connection c p l i j * T p (i,l)))

def defect (j : I) := ∑ i : I, Stress.sign i *
    ((if i=0 then -2 else 0)*Stress.radiation (i,j) - ∑ l : I,
      (coeff l i i * Stress.radiation (l,j) + coeff l i j * Stress.radiation (i,l)))

theorem defect_zero (j : I) : defect j = 0 := by
  fin_cases j <;> norm_num [defect,Fin.sum_univ_four,Stress.sign,coeff,D,Stress.radiation]

theorem conserved (c : ℝ) (hc : 0 < c) (p : X) (hp : 0 < p 0) (u v : X → Stress.V)
    (j : I) : divergence c (total c u v) p j = 0 := by
  have he : divergence c (total c u v) p j = defect j / ((scale c p)^4 * p 0) := by
    unfold divergence defect
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsum : (∑ l : I, (connection c p l i i * total c u v p (l,j) +
                            connection c p l i j * total c u v p (i,l))) =
        (∑ l : I, (coeff l i i * Stress.radiation (l,j) +
                   coeff l i j * Stress.radiation (i,l))) / ((scale c p)^2 * p 0) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [total,source,Stress.twelve_eq,christoffel c hc]
      ring
    rw [hsum,d,(tensor_partial c hc p hp u v i (i,j)).deriv]
    simp only [inverse,ite_true]
    ring
  rw [he,defect_zero,zero_div]

end Radiation
