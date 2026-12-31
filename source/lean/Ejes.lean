import Config

/-! Two ordered controls. The linking of the colour and rotation blocks
is put in by hand. Its consequence for all words can be tested, and fails
for an alternative with identical individual conjugacy classes. -/
namespace Ejes
noncomputable section
open Matrix Ejemplos

inductive Paso
| a
| b
open Paso

def ejecutar {M : Type*} [Monoid M] (f : Paso → M) : List Paso → M
  | [] => 1
  | p :: ps => ejecutar f ps * f p

def i : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
def fase : Paso → Circle
  | a => i
  | b => 1
def dos : Paso → SU2
  | a => A₂
  | b => B₂
def tres : Paso → SU3
  | a => A₃ ℂ
  | b => B₃ ℂ
def espacial : Paso → SO3
  | a => A₃ ℝ
  | b => B₃ ℝ

def alternativa : Paso → SO3
  | a => A₃ ℝ
  | b => Config.giro i

def lectura (w : List Paso) :=
  (ejecutar fase w, ejecutar dos w, ejecutar tres w)

def cuarto (f : Paso → SO3) (w : List Paso) := incluir (ejecutar f w)

theorem orden_importa :
    ejecutar dos [a,b] ≠ ejecutar dos [b,a] ∧
    ejecutar tres [a,b] ≠ ejecutar tres [b,a] ∧
    cuarto espacial [a,b] ≠ cuarto espacial [b,a] := by
  simp only [ejecutar, cuarto, dos, tres, espacial, one_mul]
  exact ⟨Ne.symm dos_no_conmutan, Ne.symm (tres_no_conmutan ℂ),
    fun e => (Ne.symm (tres_no_conmutan ℝ)) (incluir_inyectiva e)⟩

theorem comunes (p : Paso) :
    (ejecutar tres [p]).val = (ejecutar espacial [p]).val.map Complex.ofRealHom := by
  cases p <;> simp only [ejecutar,one_mul,tres,espacial] <;> ext x y <;>
    fin_cases x <;> fin_cases y <;> simp [A₃,B₃]

theorem todos (w : List Paso) :
    (ejecutar tres w).val = (ejecutar espacial w).val.map Complex.ofRealHom := by
  induction w with
  | nil =>
    change (1 : Matrix (Fin 3) (Fin 3) ℂ) = Matrix.map 1 Complex.ofRealHom
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
  | cons p ps ih =>
    have h := comunes p
    simp only [ejecutar, one_mul] at h
    simp only [ejecutar, Submonoid.coe_mul, Matrix.map_mul, ih, h]

theorem prediccion (u v : List Paso) (h : lectura u = lectura v) :
    cuarto espacial u = cuarto espacial v := by
  have he : (ejecutar tres u).val = (ejecutar tres v).val :=
    congrArg (fun x : Circle × SU2 × SU3 => x.2.2.val) h
  rw [todos, todos] at he
  exact congrArg incluir (Subtype.ext (Matrix.map_injective Complex.ofReal_injective he))

def ciclica : SO3 := ⟨!![0,1,0; 0,0,1; 1,0,0], by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  constructor
  · ext x y
    rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
    fin_cases x <;> fin_cases y <;> simp
  · simp [det_fin_three]⟩

theorem indistinguibles (p : Paso) :
    ∃ k : SO3, alternativa p = k * espacial p * k⁻¹ := by
  cases p with
  | a => exact ⟨1,by simp [alternativa, espacial]⟩
  | b =>
    refine ⟨ciclica, ?_⟩
    rw [eq_mul_inv_iff_mul_eq]
    apply Subtype.ext
    ext x y
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases x <;> fin_cases y <;> norm_num [alternativa, espacial, Config.giro, i, ciclica, B₃]

theorem coincidencia : lectura [b,a,b] = lectura [a] := by
  have two : B₂ * A₂ * B₂ = A₂ := by
    apply Subtype.ext
    ext x y
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases x <;> fin_cases y <;> norm_num [A₂,B₂]
  have three : B₃ ℂ * A₃ ℂ * B₃ ℂ = A₃ ℂ := by
    apply Subtype.ext
    ext x y
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases x <;> fin_cases y <;> norm_num [A₃,B₃]
  simp only [lectura,ejecutar, fase, dos, tres,one_mul,mul_one,two,three]

theorem contraste :
    cuarto espacial [b,a,b] = cuarto espacial [a] ∧
    cuarto alternativa [b,a,b] = incluir 1 ∧ cuarto alternativa [a] ≠ incluir 1 := by
  refine ⟨prediccion _ _ coincidencia, congrArg incluir ?_, ?_⟩
  · simp only [ejecutar, one_mul, alternativa]
    apply Subtype.ext
    ext x y
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases x <;> fin_cases y <;> norm_num [Config.giro, i, A₃]
  · intro h
    have e := incluir_inyectiva h
    have f := congrArg (fun m : SO3 => m.val 0 0) e
    norm_num [ejecutar,alternativa,A₃] at f

theorem imposibilidad :
    ¬ ∃ f : Circle × SU2 × SU3 → Ejemplos.lorentz,
      ∀ w, f (lectura w) = cuarto alternativa w := by
  rintro ⟨f,h⟩
  exact contraste.2.2 (by rw [← h, ← coincidencia, h, contraste.2.1])

end
end Ejes
