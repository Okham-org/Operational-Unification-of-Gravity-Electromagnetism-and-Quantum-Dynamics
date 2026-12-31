import CurvedMaxwell
import Geometry

/-!
Electromagnetic stress and Maxwell equations for an arbitrary conformal
scale factor, in the same conventions as CurvedMaxwell. The field F and
conformal current use that module's flat definitions. The cancellation
under differentiation only needs a positive scale on a neighbourhood.
-/
noncomputable section
namespace DynamicMaxwell
open RelEinstein Geometry
open Radiation (I d)
open CurvedMaxwell (Field flat current form flat_equation)
open scoped Topology

def vol (a : ℝ → ℝ) (p : X) := Real.sqrt |(mat (metric a p)).det|

theorem det_metric (a : ℝ → ℝ) (p : X) : (mat (metric a p)).det = -(a (p 0))^8 := by
  have he : mat (metric a p) = Matrix.diagonal (fun i => Stress.sign i * (a (p 0))^2) := by
    ext i j
    rw [Matrix.diagonal_apply]
    rfl
  rw [he, Matrix.det_diagonal, Fin.prod_univ_four]
  norm_num [Stress.sign]
  ring

theorem volume_eq (a : ℝ → ℝ) (p : X) : vol a p = a (p 0) ^ 4 := by
  rw [vol,det_metric,abs_neg,abs_of_nonneg (by positivity)]
  have he : a (p 0) ^ 8 = (a (p 0) ^ 4)^2 := by ring
  rw [he,Real.sqrt_sq (by positivity)]

def raiseBoth (a : ℝ → ℝ) (p : X) (F : Tensor) : Tensor := fun ij =>
  ∑ r : I, ∑ s : I, inverse a p (ij.1,r) * inverse a p (ij.2,s) * F (r,s)

theorem raise_eq (a : ℝ → ℝ) (p : X) (F : Tensor) (ij : Index) :
    raiseBoth a p F ij = flat F ij / a (p 0) ^ 4 := by
  rcases ij with ⟨i,j⟩
  simp only [raiseBoth,inverse,ite_mul,mul_ite,mul_zero,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,flat]
  ring

theorem cancel (a : ℝ → ℝ) (p : X) (ha : 0 < a (p 0)) (F : Tensor) (ij : Index) :
    vol a p * raiseBoth a p F ij = flat F ij := by
  rw [volume_eq,raise_eq]
  field_simp

theorem d_local (a : ℝ → ℝ) (p : X) (ha : 0 < a (p 0)) (ca : ContinuousAt a (p 0))
    (i : I) (f g : X → ℝ) (h : ∀ q, 0 < a (q 0) → f q = g q) : d i f p = d i g p := by
  unfold d
  apply Filter.EventuallyEq.deriv_eq
  by_cases hi : i = 0
  · subst i
    filter_upwards [ca.eventually (lt_mem_nhds ha)] with s hs
    exact h _ (by rw [Function.update_self]; exact hs)
  · exact Filter.Eventually.of_forall fun s => h _ (by
      rw [Function.update_of_ne (Ne.symm hi)]; exact ha)

def scaled (a : ℝ → ℝ) (J : Field) (p : X) (i : I) := current J p i / a (p 0) ^ 4

def flux (a : ℝ → ℝ) (F : X → Tensor) (p : X) (i : I) :=
  ∑ l : I, d l (fun q => vol a q * raiseBoth a q (F q) (l,i)) p

theorem conformal (a : ℝ → ℝ) (p : X) (ha : 0 < a (p 0)) (ca : ContinuousAt a (p 0))
    (F : X → Tensor) (i : I) :
    flux a F p i = ∑ l : I, d l (fun q => flat (F q) (l,i)) p := by
  apply Finset.sum_congr rfl
  intro l _
  exact d_local a p ha ca l _ _ (fun q hq => cancel a q hq (F q) (l,i))

theorem source_volume (a : ℝ → ℝ) (J : Field) (p : X) (ha : 0 < a (p 0)) (i : I) :
    vol a p * scaled a J p i = current J p i := by
  rw [volume_eq,scaled]
  field_simp

theorem inhomogeneous (a : ℝ → ℝ) (p : X) (ha : 0 < a (p 0)) (ca : ContinuousAt a (p 0))
    (E B J : Field) (i : I)
    (gauss : MaxwellXYZ.div E (p 0) (p 1) (p 2) (p 3) = 0)
    (amp : MaxwellXYZ.curl B (p 0) (p 1) (p 2) (p 3) -
      MaxwellXYZ.dT E (p 0) (p 1) (p 2) (p 3) = J (p 0) (p 1) (p 2) (p 3)) :
    flux a (form E B) p i = vol a p * scaled a J p i := by
  rw [conformal a p ha ca, source_volume a J p ha,flat_equation E B J p i gauss amp]

/-- The homogeneous Maxwell system is the divergence equation of the
dual field (B, -E). Its conformal cancellation is identical. -/
theorem homogeneous (a : ℝ → ℝ) (p : X) (ha : 0 < a (p 0)) (ca : ContinuousAt a (p 0))
    (E B : Field) (i : I)
    (gauss : MaxwellXYZ.div B (p 0) (p 1) (p 2) (p 3) = 0)
    (far : MaxwellXYZ.curl E (p 0) (p 1) (p 2) (p 3) +
      MaxwellXYZ.dT B (p 0) (p 1) (p 2) (p 3) = 0) :
    flux a (form B (-E)) p i = 0 := by
  have he : MaxwellXYZ.curl (-E) = - MaxwellXYZ.curl E := by
    funext t x y z k
    fin_cases k <;> simp [MaxwellXYZ.curl,MaxwellXYZ.dX,MaxwellXYZ.dY,
        MaxwellXYZ.dZ,deriv.fun_neg] <;> ring
  have am : MaxwellXYZ.curl (-E) (p 0) (p 1) (p 2) (p 3) -
      MaxwellXYZ.dT B (p 0) (p 1) (p 2) (p 3) = (0 : Field) (p 0) (p 1) (p 2) (p 3) := by
    rw [he]
    simp only [Pi.neg_apply,Pi.zero_apply,←neg_add',far,neg_zero]
  rw [conformal a p ha ca,flat_equation B (-E) 0 p i gauss am]
  fin_cases i <;> simp [current]

theorem charge (a : ℝ → ℝ) (p : X) (ha : 0 < a (p 0)) (ca : ContinuousAt a (p 0))
    (J : Field) (hj : MaxwellXYZ.div J (p 0) (p 1) (p 2) (p 3) = 0) :
    (∑ i : I, d i (fun q => vol a q * scaled a J q i) p) = 0 := by
  have eq (i : I) : d i (fun q => vol a q * scaled a J q i) p =
      d i (fun q => current J q i) p :=
    d_local a p ha ca i _ _ (fun q hq => source_volume a J q hq i)
  simp only [eq, Fin.sum_univ_four]
  norm_num [d,current,Function.update]
  exact hj

theorem wave (a : ℝ → ℝ) (p : X) (ha : 0 < a (p 0)) (ca : ContinuousAt a (p 0))
    (E B J : Field)
    (h : MaxwellXYZ.div E (p 0) (p 1) (p 2) (p 3) = 0 ∧
      MaxwellXYZ.div B (p 0) (p 1) (p 2) (p 3) = 0 ∧
      MaxwellXYZ.curl E (p 0) (p 1) (p 2) (p 3) + MaxwellXYZ.dT B (p 0) (p 1) (p 2) (p 3) = 0 ∧
      MaxwellXYZ.curl B (p 0) (p 1) (p 2) (p 3) - MaxwellXYZ.dT E (p 0) (p 1) (p 2) (p 3) =
        J (p 0) (p 1) (p 2) (p 3) ∧ MaxwellXYZ.div J (p 0) (p 1) (p 2) (p 3) = 0) :
    (∀ i, flux a (form E B) p i = vol a p * scaled a J p i) ∧
    (∀ i, flux a (form B (-E)) p i = 0) ∧
    (∑ i : I, d i (fun q => vol a q * scaled a J q i) p) = 0 := by
  obtain ⟨ge,gb,far,amp,hj⟩ := h
  exact ⟨fun i => inhomogeneous a p ha ca _ _ _ i ge amp,
     fun i => homogeneous a p ha ca _ _ i gb far,charge a p ha ca _ hj⟩

def scalarF (a : ℝ → ℝ) (p : X) (F : Tensor) :=
  ∑ i : I, ∑ j : I, F (i,j) * raiseBoth a p F (i,j)

theorem scalar_scale (a : ℝ → ℝ) (p : X) (F : Tensor) :
    scalarF a p F = Stress.invariant F / a (p 0) ^ 4 := by
  unfold scalarF Stress.invariant
  simp only [Finset.sum_div,raise_eq,flat]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Maxwell stress tensor from the full contractions with g and g inverse. -/
def stress (a : ℝ → ℝ) (p : X) (F : Tensor) : Tensor := fun ij =>
  (∑ l : I, ∑ k : I, inverse a p (l,k) * F (ij.1,l) * F (ij.2,k)) -
    metric a p ij * scalarF a p F / 4

theorem stress_eq (a : ℝ → ℝ) (p : X) (ha : 0 < a (p 0))
    (F : Tensor) (ij : Index) :
    stress a p F ij = Stress.maxwell F ij / a (p 0) ^ 2 := by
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

theorem wave_stress (a : ℝ → ℝ) (p : X) (ha : 0 < a (p 0)) (E B : Field) (ij : Index) :
    stress a p (form E B p) ij =
      Stress.maxwell (Stress.faraday (E (p 0) (p 1) (p 2) (p 3))
        (B (p 0) (p 1) (p 2) (p 3))) ij / a (p 0) ^ 2 := by
  rw [stress_eq a p ha,form,CurvedMaxwell.stress_sign]

end DynamicMaxwell
