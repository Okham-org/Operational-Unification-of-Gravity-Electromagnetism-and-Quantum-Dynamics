import Transporte
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.Group.Prod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-!
Aplicaciones de la clasificación de Transporte a grupos concretos.
El dominio sigue siendo el grafo completo de cuatro vértices.
No se identifican aquí configuraciones físicamente realizables.
-/
namespace Ejemplos
open Matrix
noncomputable section

/-- El sensor retiene la clase de conjugación de cada triángulo por separado. -/
def Separa (G : Type) [Group G] : Prop :=
  ∀ U V : Fin 4 → Fin 4 → G, Transporte.Orientado U → Transporte.Orientado V →
    (∀ x y, ∃ d : G, Transporte.triangulos 0 V x y =
      d * Transporte.triangulos 0 U x y * d⁻¹) →
    ∃ g : Fin 4 → G, V = Transporte.marco g U

theorem fases : Separa Circle :=
  (Transporte.separan_iff Circle).mpr mul_comm

abbrev SU2 := specialUnitaryGroup (Fin 2) ℂ
abbrev SU3 := specialUnitaryGroup (Fin 3) ℂ
abbrev SO3 := specialOrthogonalGroup (Fin 3) ℝ

def A₂ : SU2 := ⟨!![Complex.I,0; 0,-Complex.I], by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, star_eq_conjTranspose]
  constructor
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp
  · simp [det_fin_two]⟩

def B₂ : SU2 := ⟨!![0,-1; 1,0], by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, star_eq_conjTranspose]
  constructor
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp
  · simp [det_fin_two]⟩

theorem dos_no_conmutan : A₂ * B₂ ≠ B₂ * A₂ := by
  intro e
  have h := congrArg (fun M : SU2 => M.val 0 1) e
  change (A₂.val * B₂.val) 0 1 = (B₂.val * A₂.val) 0 1 at h
  have hi := congrArg Complex.im h
  norm_num [A₂, B₂, mul_apply, Fin.sum_univ_two] at hi

theorem su_dos : ¬ Separa SU2 :=
  fun h => dos_no_conmutan ((Transporte.separan_iff SU2).mp h _ _)

section Tres
variable (K : Type) [Field K] [StarRing K]

abbrev T := specialUnitaryGroup (Fin 3) K

def A₃ : T K := ⟨!![-1,0,0; 0,-1,0; 0,0,1], by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, star_eq_conjTranspose]
  constructor
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp
  · simp [det_fin_three]⟩

def B₃ : T K := ⟨!![1,0,0; 0,0,-1; 0,1,0], by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, star_eq_conjTranspose]
  constructor
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp
  · simp [det_fin_three]⟩

theorem tres_no_conmutan [CharZero K] : A₃ K * B₃ K ≠ B₃ K * A₃ K := by
  intro e
  have h := congrArg (fun M : T K => M.val 1 2) e
  change ((A₃ K).val * (B₃ K).val) 1 2 = ((B₃ K).val * (A₃ K).val) 1 2 at h
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three] at h
  norm_num [A₃, B₃] at h

end Tres

theorem su_tres : ¬ Separa SU3 :=
  fun h => tres_no_conmutan ℂ ((Transporte.separan_iff SU3).mp h _ _)

theorem rotaciones : ¬ Separa SO3 :=
  fun h => tres_no_conmutan ℝ ((Transporte.separan_iff SO3).mp h _ _)

theorem electrodebil : ¬ Separa (SU2 × Circle) := by
  intro h
  have e := (Transporte.separan_iff _).mp h (A₂, 1) (B₂, 1)
  exact dos_no_conmutan (congrArg Prod.fst e)

abbrev Indice := Fin 1 ⊕ Fin 3
abbrev Mat := Matrix Indice Indice ℝ
abbrev SL := SpecialLinearGroup Indice ℝ

/-- Se fija explícitamente la signatura (−,+,+,+). -/
def eta : Mat := fromBlocks (-1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
  (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- Grupo de Lorentz propio (sin restricción de orientación temporal). -/
def lorentz : Subgroup SL where
  carrier := {A | (A.val)ᵀ * eta * A.val = eta}
  one_mem' := by
    change (1 : Mat)ᵀ * eta * 1 = eta
    simp
  mul_mem' := by
    intro a b ha hb
    change (a.val)ᵀ * eta * a.val = eta at ha
    change (b.val)ᵀ * eta * b.val = eta at hb
    change (a.val * b.val)ᵀ * eta * (a.val * b.val) = eta
    rw [transpose_mul]
    conv_rhs => rw [← hb, ← ha]
    simp only [Matrix.mul_assoc]
  inv_mem' := by
    intro a ha
    change (a.val)ᵀ * eta * a.val = eta at ha
    change ((a⁻¹).val)ᵀ * eta * (a⁻¹).val = eta
    have e : a.val * (a⁻¹).val = 1 := by
      change (a * a⁻¹).val = _
      rw [mul_inv_cancel]; rfl
    calc
      _ = ((a⁻¹).val)ᵀ * ((a.val)ᵀ * eta * a.val) * (a⁻¹).val := by rw [ha]
      _ = (a.val * (a⁻¹).val)ᵀ * eta * (a.val * (a⁻¹).val) := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = eta := by rw [e]; simp

/-- Toda rotación espacial actúa dejando fija la componente temporal. -/
def incluir (R : SO3) : lorentz :=
  ⟨⟨fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 R.val, by
    rw [det_fromBlocks_zero₂₁, det_one, one_mul]
    exact (mem_specialOrthogonalGroup_iff.mp R.property).2⟩, by
  have h : R.valᵀ * R.val = 1 := by
    simpa [star_eq_conjTranspose] using R.property.1.1
  let m := fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 R.val
  change mᵀ * eta * m = eta
  simp [m, eta, fromBlocks_transpose, fromBlocks_multiply, h]⟩

theorem incluir_mul (P Q : SO3) : incluir (P * Q) = incluir P * incluir Q := by
  apply Subtype.ext
  apply Subtype.ext
  let rot := fun R : SO3 => fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 R.val
  change rot (P * Q) = rot P * rot Q
  simp [rot, fromBlocks_multiply]

theorem incluir_inyectiva : Function.Injective incluir := by
  intro P Q e
  have h := congrArg (fun M : lorentz => M.val.val) e
  let rot := fun R : SO3 => fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 R.val
  change rot P = rot Q at h
  simp [rot] at h
  exact h

theorem lorentz_propio : ¬ Separa lorentz := by
  intro s
  have eq := (Transporte.separan_iff _).mp s (incluir (A₃ ℝ)) (incluir (B₃ ℝ))
  rw [← incluir_mul, ← incluir_mul] at eq
  exact tres_no_conmutan ℝ (incluir_inyectiva eq)

end
end Ejemplos
