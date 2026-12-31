import MaxwellXYZ
import Radiation

/-! Electromagnetism in the conformal patch of Radiation. We choose
    F = -dA, so the raised flat field obeys ∂μ F^μν = J^ν in signature
    (-,+,+,+). Stress.faraday uses dA. This sign leaves the Maxwell
    stress unchanged. Derivatives are coordinate derivatives at positive
    times. No assertion across the zero of the scale factor. -/
noncomputable section
namespace CurvedMaxwell
open RelEinstein Radiation
open scoped Topology
abbrev Field := MaxwellXYZ.Field

def vol (c : ℝ) (p : X) := Real.sqrt |(mat (metric c p)).det|

theorem det_metric (c : ℝ) (p : X) : (mat (metric c p)).det = -(scale c p)^8 := by
  have he : mat (metric c p) = Matrix.diagonal (fun i => Stress.sign i * (scale c p)^2) := by
    ext i j
    rw [Matrix.diagonal_apply]
    rfl
  rw [he, Matrix.det_diagonal, Fin.prod_univ_four]
  norm_num [Stress.sign]
  ring

theorem volume_eq (c : ℝ) (p : X) : vol c p = scale c p ^ 4 := by
  rw [vol,det_metric,abs_neg,abs_of_nonneg (by positivity)]
  have he : scale c p ^ 8 = (scale c p ^ 4)^2 := by ring
  rw [he,Real.sqrt_sq (by positivity)]

def raiseBoth (c : ℝ) (p : X) (F : Tensor) : Tensor := fun ij =>
  ∑ r : I, ∑ s : I, inverse c p (ij.1,r) * inverse c p (ij.2,s) * F (r,s)

def flat (F : Tensor) : Tensor := fun ij => Stress.sign ij.1 * Stress.sign ij.2 * F ij

theorem raise_eq (c : ℝ) (p : X) (F : Tensor) (ij : Index) :
    raiseBoth c p F ij = flat F ij / scale c p ^ 4 := by
  rcases ij with ⟨i,j⟩
  simp only [raiseBoth,inverse,ite_mul,mul_ite,mul_zero,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,flat]
  ring

theorem cancel (c : ℝ) (hc : 0 < c) (p : X) (hp : 0 < p 0) (F : Tensor) (ij : Index) :
    vol c p * raiseBoth c p F ij = flat F ij := by
  have hn : scale c p ≠ 0 := (mul_pos hc hp).ne'
  rw [volume_eq,raise_eq]
  field_simp

theorem d_local (p : X) (hp : 0 < p 0) (i : I) (f g : X → ℝ)
    (h : ∀ q, 0 < q 0 → f q = g q) : d i f p = d i g p := by
  unfold d
  apply Filter.EventuallyEq.deriv_eq
  by_cases hi : i = 0
  · subst i
    filter_upwards [isOpen_Ioi.eventually_mem (show p 0 ∈ Set.Ioi 0 from hp)] with s hs
    exact h _ (by rw [Function.update_self]; exact hs)
  · exact Filter.Eventually.of_forall fun s => h _ (by
      rw [Function.update_of_ne (Ne.symm hi)]; exact hp)

def form (E B : Field) (p : X) : Tensor :=
  -Stress.faraday (E (p 0) (p 1) (p 2) (p 3)) (B (p 0) (p 1) (p 2) (p 3))

def current (J : Field) (p : X) : I → ℝ :=
  let v := J (p 0) (p 1) (p 2) (p 3)
  ![0,v 0,v 1,v 2]

def scaled (c : ℝ) (J : Field) (p : X) (i : I) := current J p i / scale c p ^ 4

def flux (c : ℝ) (F : X → Tensor) (p : X) (i : I) :=
  ∑ l : I, d l (fun q => vol c q * raiseBoth c q (F q) (l,i)) p

theorem conformal (c : ℝ) (hc : 0 < c) (p : X) (hp : 0 < p 0)
    (F : X → Tensor) (i : I) :
    flux c F p i = ∑ l : I, d l (fun q => flat (F q) (l,i)) p := by
  apply Finset.sum_congr rfl
  intro l _
  exact d_local p hp l _ _ (fun q hq => cancel c hc q hq (F q) (l,i))

theorem flat_equation (E B J : Field) (p : X) (i : I)
    (gauss : MaxwellXYZ.div E (p 0) (p 1) (p 2) (p 3) = 0)
    (amp : MaxwellXYZ.curl B (p 0) (p 1) (p 2) (p 3) -
      MaxwellXYZ.dT E (p 0) (p 1) (p 2) (p 3) = J (p 0) (p 1) (p 2) (p 3)) :
    (∑ l : I, d l (fun q => flat (form E B q) (l,i)) p) = current J p i := by
  have am (j : Fin 3) := congrFun amp j
  fin_cases i <;>
    norm_num [Fin.sum_univ_four,flat,form,Stress.sign,Stress.faraday,current,
      d,Function.update,deriv.fun_neg]
  · exact gauss
  · have h := am 0
    simp [MaxwellXYZ.curl,MaxwellXYZ.dT,MaxwellXYZ.dY,MaxwellXYZ.dZ] at h
    linarith
  · have h := am 1
    simp [MaxwellXYZ.curl,MaxwellXYZ.dT,MaxwellXYZ.dX,MaxwellXYZ.dZ] at h
    linarith
  · have h := am 2
    simp [MaxwellXYZ.curl,MaxwellXYZ.dT,MaxwellXYZ.dX,MaxwellXYZ.dY] at h
    linarith

theorem source_volume (c : ℝ) (hc : 0 < c) (J : Field) (p : X) (hp : 0 < p 0) (i : I) :
    vol c p * scaled c J p i = current J p i := by
  have hn : scale c p ≠ 0 := (mul_pos hc hp).ne'
  rw [volume_eq,scaled]
  field_simp

theorem inhomogeneous (c : ℝ) (hc : 0 < c) (p : X) (hp : 0 < p 0)
    (E B J : Field) (i : I)
    (gauss : MaxwellXYZ.div E (p 0) (p 1) (p 2) (p 3) = 0)
    (amp : MaxwellXYZ.curl B (p 0) (p 1) (p 2) (p 3) -
      MaxwellXYZ.dT E (p 0) (p 1) (p 2) (p 3) = J (p 0) (p 1) (p 2) (p 3)) :
    flux c (form E B) p i = vol c p * scaled c J p i := by
  rw [conformal c hc p hp, source_volume c hc J p hp,flat_equation E B J p i gauss amp]

/-- The homogeneous Maxwell system is the divergence equation of the
dual field (B, -E). Its conformal cancellation is identical. -/
theorem homogeneous (c : ℝ) (hc : 0 < c) (p : X) (hp : 0 < p 0)
    (E B : Field) (i : I)
    (gauss : MaxwellXYZ.div B (p 0) (p 1) (p 2) (p 3) = 0)
    (far : MaxwellXYZ.curl E (p 0) (p 1) (p 2) (p 3) +
      MaxwellXYZ.dT B (p 0) (p 1) (p 2) (p 3) = 0) :
    flux c (form B (-E)) p i = 0 := by
  have he : MaxwellXYZ.curl (-E) = - MaxwellXYZ.curl E := by
    funext t x y z k
    fin_cases k <;> simp [MaxwellXYZ.curl,MaxwellXYZ.dX,MaxwellXYZ.dY,
        MaxwellXYZ.dZ,deriv.fun_neg] <;> ring
  have am : MaxwellXYZ.curl (-E) (p 0) (p 1) (p 2) (p 3) -
      MaxwellXYZ.dT B (p 0) (p 1) (p 2) (p 3) = (0 : Field) (p 0) (p 1) (p 2) (p 3) := by
    rw [he]
    simp only [Pi.neg_apply,Pi.zero_apply,←neg_add',far,neg_zero]
  rw [conformal c hc p hp,flat_equation B (-E) 0 p i gauss am]
  fin_cases i <;> simp [current]

theorem charge (c : ℝ) (hc : 0 < c) (p : X) (hp : 0 < p 0)
    (J : Field) (hj : MaxwellXYZ.div J (p 0) (p 1) (p 2) (p 3) = 0) :
    (∑ i : I, d i (fun q => vol c q * scaled c J q i) p) = 0 := by
  have eq (i : I) : d i (fun q => vol c q * scaled c J q i) p =
      d i (fun q => current J q i) p :=
    d_local p hp i _ _ (fun q hq => source_volume c hc J q hq i)
  simp only [eq, Fin.sum_univ_four]
  norm_num [d,current,Function.update]
  exact hj

theorem wave (c : ℝ) (hc : 0 < c) (p : X) (hp : 0 < p 0) :
    (∀ i, flux c (form MaxwellXYZ.E MaxwellXYZ.B) p i =
      vol c p * scaled c MaxwellXYZ.J p i) ∧
    (∀ i, flux c (form MaxwellXYZ.B (-MaxwellXYZ.E)) p i = 0) ∧
    (∑ i : I, d i (fun q => vol c q * scaled c MaxwellXYZ.J q i) p) = 0 := by
  obtain ⟨ge,gb,far,amp,hj⟩ := MaxwellXYZ.maxwell (p 0) (p 1) (p 2) (p 3)
  exact ⟨fun i => inhomogeneous c hc p hp _ _ _ i ge amp,
     fun i => homogeneous c hc p hp _ _ i gb far,charge c hc p hp _ hj⟩

def scalarF (c : ℝ) (p : X) (F : Tensor) :=
  ∑ i : I, ∑ j : I, F (i,j) * raiseBoth c p F (i,j)

theorem scalar_scale (c : ℝ) (p : X) (F : Tensor) :
    scalarF c p F = Stress.invariant F / scale c p ^ 4 := by
  unfold scalarF Stress.invariant
  simp only [Finset.sum_div,raise_eq,flat]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Maxwell stress tensor from the full contractions with g and g inverse. -/
def stress (c : ℝ) (p : X) (F : Tensor) : Tensor := fun ij =>
  (∑ l : I, ∑ k : I, inverse c p (l,k) * F (ij.1,l) * F (ij.2,k)) -
    metric c p ij * scalarF c p F / 4

theorem stress_eq (c : ℝ) (hc : 0 < c) (p : X) (hp : 0 < p 0)
    (F : Tensor) (ij : Index) :
    stress c p F ij = Stress.maxwell F ij / scale c p ^ 2 := by
  have hn : scale c p ≠ 0 := (mul_pos hc hp).ne'
  rw [stress,scalar_scale,Stress.maxwell,sub_div,Finset.sum_div]
  congr 1
  · apply Finset.sum_congr rfl
    intro l _
    simp only [inverse,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    ring
  · unfold metric
    split
    · field_simp
    · ring

theorem stress_sign (F : Tensor) : Stress.maxwell (-F) = Stress.maxwell F := by
  funext ij
  simp [Stress.maxwell,Stress.invariant]

theorem wave_stress (c : ℝ) (hc : 0 < c) (p : X) (hp : 0 < p 0) (ij : Index) :
    stress c p (form MaxwellXYZ.E MaxwellXYZ.B p) ij =
      Stress.maxwell (Stress.faraday (MaxwellXYZ.E (p 0) (p 1) (p 2) (p 3))
        (MaxwellXYZ.B (p 0) (p 1) (p 2) (p 3))) ij / scale c p ^ 2 := by
  rw [stress_eq c hc p hp,form,stress_sign]

theorem aligned (c : ℝ) (hc : 0 < c) (p : X) (hp : 0 < p 0) (a b : ℝ) (ij : Index) :
    stress c p (-Stress.faraday (Stress.electric a b) (Stress.magnetic a b)) ij =
      Stress.covariant a b ij / scale c p ^ 2 := by
  rw [stress_eq c hc p hp,stress_sign]
  rfl

end CurvedMaxwell
