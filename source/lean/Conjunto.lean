import Extension
import Bloque
import Marcos

/-! Una representación concreta con cuatro lecturas. El bloque de color y
la acción en matrices hermitianas están elegidos, no se deducen de la física. -/
namespace Conjunto
open Ejemplos Matrix Complex
open scoped ComplexConjugate
noncomputable section

abbrev Motor := Circle × SU2
abbrev Salida := Circle × SU2 × SU3 × Function.End Marcos.Matriz

def marcos : Motor →* Function.End Marcos.Matriz where
  toFun := fun g => Marcos.accion g.2
  map_one' := by
    funext X
    change (1 : Marcos.Matriz) * X * (1 : Marcos.Matriz)ᴴ = X
    simp
  map_mul' g h := by
    funext X
    change (g.2.val * h.2.val) * X * (g.2.val * h.2.val)ᴴ =
      g.2.val * (h.2.val * X * h.2.valᴴ) * g.2.valᴴ
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]

def maquina : Motor →* Salida :=
  (MonoidHom.fst _ _).prod ((MonoidHom.snd _ _).prod (Bloque.color.prod marcos))

theorem fiel : Function.Injective maquina := by
  intro g h e
  exact Prod.ext (congrArg (fun y : Salida => y.1) e) (congrArg (fun y : Salida => y.2.1) e)

theorem orden : ∃ a b : Motor, maquina a * maquina b ≠ maquina b * maquina a := by
  refine ⟨(1,A₂),(1,B₂),?_⟩
  rw [← map_mul, ← map_mul]
  exact fun e => dos_no_conmutan (congrArg Prod.snd (fiel e))

theorem limite : ¬ Function.Surjective (fun m => (maquina m).2.2.1) :=
  Bloque.no_sobreyectiva

theorem fase (f : SU2 →* Salida) (U : SU2) : (f U).1 = 1 :=
  Extension.trivial ((MonoidHom.fst _ _).comp f) U

def polo : Marcos.Matriz := !![1,0; 0,-1]
def direccion (x : ℂ × ℝ) : Marcos.Matriz := !![(x.2:ℂ),x.1;conj x.1,-(x.2:ℂ)]

theorem imagen_polo (p : Circle) (x : Toro.esfera) :
    (maquina (p,Espinor.giro x)).2.2.2 polo = direccion (Espinor.proyeccion x.val) := by
  change Marcos.accion (Espinor.giro x) polo = _
  obtain ⟨⟨z,w⟩,_⟩ := x
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Marcos.accion, polo, Espinor.giro, Espinor.matriz, direccion, Espinor.proyeccion,
      Hopf.H, Matrix.mul_apply, Fin.sum_univ_two, normSq_eq_conj_mul_self, map_ofNat] <;> ring

/-- La acción del cuarto canal se predice desde el bloque superior del
tercero, sin conocer el signo del espinor ni su fase escalar. -/
def esquina (V : SU3) : Marcos.Matriz :=
  !![V.val 0 0,V.val 0 1; V.val 1 0,V.val 1 1]

theorem bloque (p : Circle) (U : SU2) :
    esquina (Bloque.color (p,U)) = (p : ℂ) • U.val := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [esquina, Bloque.color, Bloque.matriz]

def predecir (V : SU3) (X : Marcos.Matriz) := esquina V * X * (esquina V)ᴴ

theorem prediccion (m : Motor) (X : Marcos.Matriz) :
    predecir (maquina m).2.2.1 X = (maquina m).2.2.2 X := by
  obtain ⟨p,U⟩ := m
  change predecir (Bloque.color (p,U)) X = Marcos.accion U X
  have hc : star (p:ℂ) = (p:ℂ)⁻¹ := (Circle.coe_inv_eq_conj p).symm
  unfold predecir
  rw [bloque, Matrix.conjTranspose_smul, hc, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (Circle.coe_ne_zero p), one_smul]
  rfl

theorem esferica (p : Circle) (x : Toro.esfera) :
    predecir (Bloque.color (p,Espinor.giro x)) polo =
      direccion (Espinor.proyeccion x.val) :=
  (prediccion (p,Espinor.giro x) polo).trans (imagen_polo p x)

end
end Conjunto
