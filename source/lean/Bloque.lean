import Config
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.LinearCombination

namespace Bloque
open Ejemplos Matrix
noncomputable section

def matriz (z : Circle) (U : SU2) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(z:ℂ)*U.val 0 0, (z:ℂ)*U.val 0 1, 0;
     (z:ℂ)*U.val 1 0, (z:ℂ)*U.val 1 1, 0;
     0, 0, (z:ℂ)⁻¹ ^ 2]

theorem pertenece (z : Circle) (U : SU2) : matriz z U ∈ specialUnitaryGroup (Fin 3) ℂ := by
  obtain ⟨hu,hd⟩ := mem_specialUnitaryGroup_iff.mp U.property
  rw [mem_unitaryGroup_iff,star_eq_conjTranspose] at hu
  rw [det_fin_two] at hd
  have hc : star (z:ℂ) = (z:ℂ)⁻¹ := (Circle.coe_inv_eq_conj z).symm
  have f (i j : Fin 2) :
      (z:ℂ)*U.val i 0 * star ((z:ℂ)*U.val j 0) +
      (z:ℂ)*U.val i 1 * star ((z:ℂ)*U.val j 1) = if i=j then 1 else 0 := by
    have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) hu
    change (U.val * U.valᴴ) i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j at e
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at e
    simp only [Matrix.conjTranspose_apply] at e
    rw [← e, star_mul, star_mul, hc]
    field_simp
  rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff,star_eq_conjTranspose]
  constructor
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [matriz, hc]
    · simpa [hc] using f 0 0
    · simpa [hc] using f 0 1
    · simpa [hc] using f 1 0
    · simpa [hc] using f 1 1
  · simp [matriz, det_fin_three]
    field_simp
    linear_combination hd

theorem matriz_mul (z w : Circle) (U V : SU2) :
    matriz (z*w) (U*V) = matriz z U * matriz w V := by
  simp [matriz, Matrix.mul_apply, Fin.sum_univ_two]
  repeat' constructor
  all_goals ring

def color : (Circle × SU2) →* SU3 where
  toFun := fun x => ⟨matriz x.1 x.2, pertenece x.1 x.2⟩
  map_mul' := fun x y => Subtype.ext (matriz_mul x.1 y.1 x.2 y.2)
  map_one' := by
    apply Subtype.ext
    change matriz 1 1 = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matriz]

theorem recta (z : Circle) (U : SU2) (c : ℂ) :
    (color (z,U)).val *ᵥ ![0,0,c] = ![0,0,((z:ℂ)⁻¹ ^ 2)*c] := by
  change matriz z U *ᵥ _ = _
  ext i
  fin_cases i <;> simp [matriz, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem no_sobreyectiva : ¬ Function.Surjective color := by
  intro sur
  obtain ⟨⟨z,U⟩, h⟩ := sur (B₃ ℂ)
  have e := congrArg (fun M : SU3 => M.val 1 2) h
  change (0 : ℂ) = -1 at e
  norm_num at e

theorem nucleo (z : Circle) (U : SU2) :
    color (z,U) = 1 ↔ (z = 1 ∧ U = 1) ∨ (z = -1 ∧ U = Config.d (-1)) := by
  have neg : color (-1, Config.d (-1)) = 1 := by
    apply Subtype.ext
    change matriz (-1) (Config.d (-1)) = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matriz, Config.d, Config.desde, Config.dos]
  have inject (w : Circle) (A B : SU2) (e : color (w,A) = color (w,B)) : A = B := by
    have eq := congrArg (fun M : SU3 => M.val) e
    change matriz w A = matriz w B at eq
    simp [matriz, mul_right_inj' (Circle.coe_ne_zero w)] at eq
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp_all
  constructor
  · intro h
    have e := congrArg (fun M : SU3 => M.val 2 2) h
    change (z:ℂ)⁻¹ ^ 2 = 1 at e
    rw [inv_pow, inv_eq_one] at e
    rcases sq_eq_one_iff.mp e with hz | hz
    · have he : z = 1 := Circle.ext hz
      subst z
      exact Or.inl ⟨rfl, inject 1 U 1 (h.trans (map_one color).symm)⟩
    · have he : z = -1 := Circle.ext hz
      subst z
      exact Or.inr ⟨rfl, inject (-1) U _ (h.trans neg.symm)⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact map_one color
    · exact neg

theorem continua : Continuous color := by
  change Continuous (fun x : Circle × SU2 =>
    (⟨matriz x.1 x.2, pertenece x.1 x.2⟩ : SU3))
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  have h : Continuous (fun x : Circle × SU2 => x.2.val) := continuous_snd.subtypeVal
  have z : Continuous (fun x : Circle × SU2 => (x.1:ℂ)) := by fun_prop
  fin_cases i <;> fin_cases j <;> simp [matriz]
  all_goals try exact continuous_const
  · exact z.mul (h.matrix_elem 0 0)
  · exact z.mul (h.matrix_elem 0 1)
  · exact z.mul (h.matrix_elem 1 0)
  · exact z.mul (h.matrix_elem 1 1)
  · fun_prop (disch := simp)

end
end Bloque
