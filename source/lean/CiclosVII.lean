import Modelos
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-!
Contramodelos para la traducción operativa de los axiomas.
m planos de giro, espacio real de dimensión 2m. Toda componente contribuye
a la energía y a la señal. Un paso elegido es un cuarto de vuelta.
-/
noncomputable section
namespace CiclosVII
open DimensionModels
open scoped BigOperators
abbrev Espacio (m : ℕ) := Fin m → ℂ
variable {m : ℕ}

def giro (t : ℝ) (x : Espacio m) : Espacio m :=
  fun i => (Circle.exp t : ℂ) * x i

def F (x : Espacio m) : Espacio m := fun i => Complex.I * x i

def total (x : Espacio m) : ℝ := 1 + (∑ i, Complex.normSq (x i)) / (m : ℝ)
def señal (x : Espacio m) : ℝ := (∑ i, (x i).re ^ 2) / (m : ℝ)

def cuenta (m : ℕ) : Account (Espacio m) where
  step := fun x y => F x = y
  energy := total
  source := fun x => total x - señal x
  observer := señal
  memory := señal
  detected := fun x y => F x = y ∧ señal x ≠ señal y
  tick := fun x y => F x = y ∧ señal x ≠ señal y

theorem rango (m : ℕ) : Module.finrank ℝ (Espacio m) = 2*m := by
  simp [Espacio,Module.finrank_pi_fintype,Nat.mul_comm]

theorem continuo (m : ℕ) : Continuous (fun p : ℝ × Espacio m => giro p.1 p.2) := by
  unfold giro
  fun_prop

theorem composicion (t s : ℝ) (x : Espacio m) : giro t (giro s x) = giro (t+s) x := by
  funext i
  simp only [giro,Circle.exp_add,Circle.coe_mul,mul_assoc]

theorem cuarto (x : Espacio m) : giro (Real.pi/2) x = F x := by
  funext i
  simp [giro,F,Circle.coe_exp,Complex.exp_pi_div_two_mul_I]

theorem conserva (t : ℝ) (x : Espacio m) : total (giro t x) = total x := by
  simp only [total,giro, Complex.normSq_mul,Circle.normSq_coe,one_mul]

theorem reparto (x : Espacio m) : 0 ≤ señal x ∧ señal x < total x := by
  have h : (∑ i, (x i).re ^ 2) ≤ ∑ i, Complex.normSq (x i) := by
    apply Finset.sum_le_sum
    intro i _
    rw [Complex.normSq_apply]
    nlinarith
  unfold señal total
  exact ⟨by positivity,by linarith [div_le_div_of_nonneg_right h (show (0:ℝ) ≤ m by positivity)]⟩

theorem leyes (m : ℕ) : Laws (cuenta m) := by
  have h (x y : Espacio m) (e : F x = y) : total x = total y := by
    rw [← e,← cuarto,conserva]
  constructor
  · exact fun x y e => ⟨e.1,h x y e.1,e.2⟩
  · exact fun x => (reparto x).1.trans_lt (reparto x).2
  · exact fun x => ⟨sub_nonneg.mpr (reparto x).2.le,(reparto x).1,sub_add_cancel _ _⟩
  · exact h
  · exact fun _ _ e => e

theorem periodo (x : Espacio m) : F (F (F (F x))) = x := by
  funext i
  simp only [F,← mul_assoc,Complex.I_mul_I]
  ring

def inicial (m : ℕ) : Espacio m := fun _ => 1

theorem inicio (hm : 0 < m) :
    señal (inicial m) = 1 ∧ señal (F (inicial m)) = 0 ∧ total (inicial m) = 2 := by
  have h : (m:ℝ) ≠ 0 := by positivity
  norm_num [señal,total,inicial,F,h]

theorem historia_continua (hm : 0 < m) (t : ℝ) :
    señal (giro t (inicial m)) = Real.cos t ^ 2 ∧ total (giro t (inicial m)) = 2 := by
  refine ⟨?_,by rw [conserva, (inicio hm).2.2]⟩
  have hn : (m:ℝ) ≠ 0 := by positivity
  simp [señal,giro,inicial,Circle.coe_exp,hn]

theorem alterna (x : Espacio m) : señal (F (F x)) = señal x := by
  simp [señal,F]

theorem historia (hm : 0 < m) (k : ℕ) :
    señal (F^[k] (inicial m)) = if k % 2 = 0 then 1 else 0 := by
  induction k using Nat.twoStepInduction with
  | zero => exact (inicio hm).1
  | one => exact (inicio hm).2.1
  | more k ih _ =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', alterna,ih]
    simp

theorem marca (hm : 0 < m) (k : ℕ) :
    (cuenta m).tick (F^[k] (inicial m)) (F^[k+1] (inicial m)) := by
  refine ⟨(Function.iterate_succ_apply' F k _).symm,?_⟩
  rw [historia hm,historia hm]
  split_ifs <;> first | norm_num; done | omega

theorem comun {n : ℕ} (hm : 0 < m) (hn : 0 < n) (k : ℕ) :
    señal (F^[k] (inicial m)) = señal (F^[k] (inicial n)) ∧
    (cuenta m).tick (F^[k] (inicial m)) (F^[k+1] (inicial m)) ∧
    (cuenta n).tick (F^[k] (inicial n)) (F^[k+1] (inicial n)) :=
  ⟨(historia hm k).trans (historia hn k).symm,marca hm k,marca hn k⟩

theorem dos_y_cuatro :
    Module.finrank ℝ (Espacio 1) = 2 ∧ Module.finrank ℝ (Espacio 2) = 4 ∧
    Laws (cuenta 1) ∧ Laws (cuenta 2) ∧
    ∀ k : ℕ, señal (F^[k] (inicial 1)) = señal (F^[k] (inicial 2)) :=
  ⟨rango 1,rango 2,leyes 1,leyes 2,fun k => (comun (m:=1) (n:=2) (by decide) (by decide) k).1⟩

theorem no_selector : ¬ ∃ D : (ℕ → ℝ) → ℕ, ∀ n : ℕ, 0 < n →
    D (fun k => señal (F^[k] (inicial n))) = Module.finrank ℝ (Espacio n) := by
  rintro ⟨D,h⟩
  have e : (fun k => señal (F^[k] (inicial 1))) = (fun k => señal (F^[k] (inicial 2))) :=
    funext dos_y_cuatro.2.2.2.2
  have he := congrArg D e
  rw [h 1 (by decide),h 2 (by decide),rango,rango] at he
  contradiction

end CiclosVII
end
