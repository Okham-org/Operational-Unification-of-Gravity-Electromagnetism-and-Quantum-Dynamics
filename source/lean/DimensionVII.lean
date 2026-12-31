import CiclosVII
import AxialVII
import PlanosVII

/-!
Qué se puede deducir de las leyes operativas y qué requiere un dato adicional.
El criterio vectorial y la cuenta de planos se demuestran por vías distintas.
-/
noncomputable section
namespace DimensionVII
open DimensionModels AxialVII Matrix

def admite (n : ℕ) : Prop :=
  ∃ a : Account (E n), Laws a ∧ ∃ x y, a.tick x y

theorem espectro (n : ℕ) : admite n ↔ 0 < n := operational_spectrum n

theorem independiente :
    (admite 3 ∧ responde 3) ∧ (admite 2 ∧ ¬ responde 2) ∧
    (admite 4 ∧ ¬ responde 4) := by
  simp [espectro,criterio]

theorem con_respuesta (n : ℕ) : (admite n ∧ responde n) ↔ n = 3 := by
  rw [espectro,criterio]
  omega

/-- El testigo en dimensión tres depende del plano orientado,
incluso si se gira el par dentro de su plano. -/
theorem mismo_plano (x y : E 3) (c s : ℝ) (h : c^2+s^2 = 1) :
    crossProduct (c • x + s • y) ((-s) • x + c • y) = crossProduct x y := by
  funext i
  fin_cases i <;> simp [cross_apply]
  · linear_combination (x 1*y 2-x 2*y 1)*h
  · linear_combination (x 2*y 0-x 0*y 2)*h
  · linear_combination (x 0*y 1-x 1*y 0)*h

/-- Se cuentan los planos de pares de ejes coordenados, no todos los planos. -/
def planos (n : ℕ) := (Finset.powersetCard 2 (Finset.univ : Finset (Fin n))).card

theorem cuenta (n : ℕ) : planos n = n*(n-1)/2 := by
  simp [planos, Finset.card_powersetCard, Nat.choose_two_right]

theorem igual_numero {n : ℕ} (h : 0 < n) : planos n = n ↔ n = 3 := by
  rw [cuenta]
  constructor
  · intro he
    by_cases hn : 4 ≤ n
    · have hmul := Nat.mul_le_mul_left n (show 3 ≤ n-1 by omega)
      omega
    · interval_cases n <;> norm_num at *
  · rintro rfl
    decide

/-- Cualquier ley de composición que traduzca sumas de controles a composición
tiene imagen conmutativa. Dos cuartos de vuelta de B impiden esa traducción. -/
theorem sin_traduccion :
    ¬ ∃ (T : AngulosVII.Punto → AngulosVII.Punto → AngulosVII.Punto)
      (u v : AngulosVII.Punto),
      (∀ a b x, T (a+b) x = T a (T b x)) ∧
      T u = PlanosVII.Y (Real.pi/2) ∧ T v = PlanosVII.Z (Real.pi/2) := by
  rintro ⟨T,u,v,h,hu,hv⟩
  have he := congrArg (fun z => T z AngulosVII.norte) (add_comm v u)
  change T (v+u) _ = T (u+v) _ at he
  rw [h,h,hu,hv] at he
  obtain ⟨a,b,c⟩ := PlanosVII.orden
  exact c (a.symm.trans (he.trans b))

/-- Si la respuesta puede ser una matriz antisimétrica, el criterio deja
de seleccionar tres. No se introduce una dirección exterior privilegiada. -/
def plano {n : ℕ} (x y : E n) : Mat n :=
  Matrix.vecMulVec x y - Matrix.vecMulVec y x

theorem antisimetrica {n : ℕ} (x y : E n) :
    (plano x y).transpose = -plano x y := by
  ext i j
  simp [plano,Matrix.vecMulVec_apply]
  ring

theorem cambio_de_marco {n : ℕ} (R : Mat n) (x y : E n) :
    plano (R *ᵥ x) (R *ᵥ y) = R * plano x y * R.transpose := by
  simp only [plano,mul_sub,sub_mul,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
    Matrix.vecMul_transpose]

theorem par_invertido {n : ℕ} (x y : E n) : plano (-x) (-y) = plano x y := by
  ext i j
  simp [plano,Matrix.vecMulVec_apply]

theorem plano_no_nulo {n : ℕ} {i j : Fin n} (h : i ≠ j) : plano (e i) (e j) ≠ 0 := by
  intro he
  have hh := congrArg (fun M : Mat n => M i j) he
  simp [plano,Matrix.vecMulVec_apply,e,h,h.symm] at hh

end DimensionVII
end
