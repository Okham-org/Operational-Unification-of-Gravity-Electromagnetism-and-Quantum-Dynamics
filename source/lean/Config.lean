import Ejemplos
import Mathlib.Tactic.Ring

/-!
Una fase común en cuatro grupos concretos. Los cuatro mapas se eligen como datos.
Este ejemplo sobre transportes no contiene acciones físicas ni dinámica de campos.
-/
namespace Config
open Matrix Ejemplos
noncomputable section

def dos (z : Circle) : SU2 := ⟨!![(z:ℂ),0; 0,(z:ℂ)⁻¹], by
  have hc : star (z:ℂ) = (z:ℂ)⁻¹ := (Circle.coe_inv_eq_conj z).symm
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, star_eq_conjTranspose]
  constructor
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [hc]
  · simp [det_fin_two]⟩

def tres (z : Circle) : SU3 := ⟨!![(z:ℂ),0,0; 0,(z:ℂ)⁻¹,0; 0,0,1], by
  have hc : star (z:ℂ) = (z:ℂ)⁻¹ := (Circle.coe_inv_eq_conj z).symm
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, star_eq_conjTranspose]
  constructor
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [hc]
  · simp [det_fin_three]⟩

def giro (z : Circle) : SO3 :=
  ⟨!![(z:ℂ).re,-(z:ℂ).im,0; (z:ℂ).im,(z:ℂ).re,0; 0,0,1], by
    have hz := Circle.normSq_coe z
    rw [Complex.normSq_apply] at hz
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    constructor
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
      fin_cases i <;> fin_cases j <;> simp [hz, add_comm, mul_comm]
    · simp [det_fin_three, hz]⟩

theorem dos_mul (z w : Circle) : dos (z * w) = dos z * dos w := by
  apply Subtype.ext
  change _ = (dos z).val * (dos w).val
  simp [dos, mul_comm]

theorem tres_mul (z w : Circle) : tres (z * w) = tres z * tres w := by
  apply Subtype.ext
  change _ = (tres z).val * (tres w).val
  simp [tres, mul_comm]

theorem giro_mul (z w : Circle) : giro (z * w) = giro z * giro w := by
  apply Subtype.ext
  change _ = (giro z).val * (giro w).val
  simp [giro, sub_eq_add_neg, add_comm]


theorem lorentz_mul (z w : Circle) : incluir (giro (z * w)) =
    incluir (giro z) * incluir (giro w) := by
  rw [giro_mul, incluir_mul]

def desde {G : Type} [Group G] (f : Circle → G) (h : ∀ z w, f (z * w) = f z * f w) :
    Circle →* G where
  toFun := f
  map_mul' := h
  map_one' := by
    have e := h 1 1
    rw [one_mul] at e
    exact mul_left_cancel (show f 1 * f 1 = f 1 * 1 by rw [mul_one]; exact e.symm)

def u : Circle →* Circle := MonoidHom.id Circle
def d : Circle →* SU2 := desde dos dos_mul
def t : Circle →* SU3 := desde tres tres_mul
def l : Circle →* lorentz := desde (fun z => incluir (giro z)) lorentz_mul

theorem dos_inyectiva : Function.Injective d := by
  intro z w e
  exact Circle.ext (congrArg (fun M : SU2 => M.val 0 0) e)

theorem tres_inyectiva : Function.Injective t := by
  intro z w e
  exact Circle.ext (congrArg (fun M : SU3 => M.val 0 0) e)

theorem lorentz_inyectiva : Function.Injective l := by
  intro z w e
  have eq : giro z = giro w := incluir_inyectiva e
  apply Circle.ext
  exact Complex.ext (congrArg (fun M : SO3 => M.val 0 0) eq)
    (congrArg (fun M : SO3 => M.val 1 0) eq)

abbrev Cuatro := Circle × SU2 × SU3 × lorentz

/-- Los tres exponentes enteros son parámetros elegidos; la primera
componente conserva la referencia sin plegarla. -/
def maquina (a b c : ℤ) : Circle →* Cuatro where
  toFun := fun z => (u z, d (z^a), t (z^b), l (z^c))
  map_one' := by simp
  map_mul' := by
    intro z w
    simp [mul_zpow]

theorem recupera (a b c : ℤ) (z : Circle) : (maquina a b c z).1 = z := rfl

theorem inyectiva (a b c : ℤ) : Function.Injective (maquina a b c) := by
  intro z w e
  exact congrArg Prod.fst e

theorem criterio (a b c : ℤ) (x : Cuatro) :
    (∃ z, maquina a b c z = x) ↔
    x.2.1 = d (x.1^a) ∧ x.2.2.1 = t (x.1^b) ∧ x.2.2.2 = l (x.1^c) := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨x.1, Prod.ext rfl (Prod.ext h₁.symm (Prod.ext h₂.symm h₃.symm))⟩

/-- La regla se conserva al componer cualquier número finito de aristas,
incluidos los lazos cuando s=t. -/
theorem transporte {X G : Type} [Group G] (f : Circle →* G)
    (U : X → X → Circle) (s t : X) (via : List X) :
    Transporte.camino (fun i j => f (U i j)) s via t =
    f (Transporte.camino U s via t) := by
  induction via generalizing s with
  | nil => rfl
  | cons x via ih => simp only [Transporte.camino, ih, map_mul]

theorem lazo_comun {X : Type} (a b c : ℤ)
    (U : X → X → Circle) (s : X) (via : List X) :
    Transporte.camino (fun i j => maquina a b c (U i j)) s via s =
    maquina a b c (Transporte.camino U s via s) :=
  transporte (maquina a b c) U s s via

theorem orientada {X : Type} (a b c : ℤ)
    {U : X → X → Circle} (h : Transporte.Orientado U) :
    Transporte.Orientado (fun i j => maquina a b c (U i j)) := by
  constructor
  · intro i
    simp only [h.1, map_one]
  · intro i j
    simp only [h.2 i j, map_inv]

/-- Las clases individuales de los triángulos vuelven a bastar dentro de
esta familia restringida. Se usa el sector de fase fiel. -/
theorem reconstruccion_comun {X : Type} (a b c : ℤ) (p : X)
    {U V : X → X → Circle} (hu : Transporte.Orientado U) (hv : Transporte.Orientado V)
    (h : ∀ i j, ∃ k : Cuatro,
      Transporte.triangulos p (fun x y => maquina a b c (V x y)) i j =
      k * Transporte.triangulos p (fun x y => maquina a b c (U x y)) i j * k⁻¹) :
    ∃ g : X → Circle, g p = 1 ∧
      (fun x y => maquina a b c (V x y)) =
        Transporte.marco (fun x => maquina a b c (g x))
          (fun x y => maquina a b c (U x y)) := by
  have same : ∀ i j, Transporte.triangulos p V i j =
      1 * Transporte.triangulos p U i j * (1 : Circle)⁻¹ := by
    intro i j
    obtain ⟨k, hk⟩ := h i j
    unfold Transporte.triangulos at hk ⊢
    rw [lazo_comun, lazo_comun] at hk
    have e : Transporte.camino V p [i,j] p =
        k.1 * Transporte.camino U p [i,j] p * k.1⁻¹ := congrArg Prod.fst hk
    rw [e, mul_comm k.1]
    simp
  obtain ⟨g, hg, eq⟩ := (Transporte.reconstruccion p hu hv 1).mpr same
  refine ⟨g, hg, ?_⟩
  rw [eq]
  funext x y
  simp only [Transporte.marco, map_mul, map_inv]

/-- Toda imagen homomorfa de una sola fase es conmutativa. -/
theorem imagen_conmuta {G : Type} [Group G] (f : Circle →* G) (z w : Circle) :
    f z * f w = f w * f z := by
  rw [← map_mul, ← map_mul, mul_comm]

theorem no_cubre {G : Type} [Group G] (h : ¬ Separa G) (f : Circle →* G) :
    ¬ Function.Surjective f := by
  intro sur
  apply h
  apply (Transporte.separan_iff _).mpr
  intro x y
  obtain ⟨z, rfl⟩ := sur x
  obtain ⟨w, rfl⟩ := sur y
  exact imagen_conmuta f z w

theorem sectores :
    (∀ f : Circle →* SU2, ¬ Function.Surjective f) ∧
    (∀ f : Circle →* SU3, ¬ Function.Surjective f) ∧
    (∀ f : Circle →* lorentz, ¬ Function.Surjective f) :=
  ⟨no_cubre su_dos, no_cubre su_tres, no_cubre lorentz_propio⟩

/-- Doblar la fase olvida el signo. -/
theorem doble (z : Circle) : -z ≠ z ∧ (-z)^2 = z^2 :=
  ⟨Circle.neg_ne_self z, by simp⟩

/-- No hay una elección multiplicativa de media fase en todo el círculo. -/
theorem sin_mitad : ¬ ∃ f : Circle →* Circle, ∀ z, (f z)^2 = z := by
  rintro ⟨f, hf⟩
  have e := hf (-1)
  rw [← map_pow, (doble 1).2, one_pow, map_one] at e
  exact (doble 1).1 e.symm

end
end Config
