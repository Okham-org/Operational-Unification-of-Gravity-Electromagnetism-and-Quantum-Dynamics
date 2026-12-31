import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic

/-!
Criterio adicional, independiente del recuento de parámetros.
Una respuesta vectorial al par de direcciones no cambia si se invierten
ambas, y acompaña cualquier giro propio del marco. No se suponen
bilinealidad, perpendicularidad ni una fórmula previa de producto vectorial.
-/
noncomputable section
namespace AxialVII
open Matrix
abbrev E (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ}

def propio (R : Mat n) : Prop := Rᵀ * R = 1 ∧ R * Rᵀ = 1 ∧ R.det = 1
def e (i : Fin n) : E n := Pi.single i 1

def responde (n : ℕ) : Prop :=
  ∃ f : E n → E n → E n,
    (∀ x y, f (-x) (-y) = f x y) ∧
    (∀ R : Mat n, propio R → ∀ x y, f (R *ᵥ x) (R *ᵥ y) = R *ᵥ f x y) ∧
    ∃ i j : Fin n, i ≠ j ∧ f (e i) (e j) ≠ 0

def signos (i j k : Fin n) : ℝ :=
  (if i = k then -1 else 1) * (if j = k then -1 else 1)

def media (i j : Fin n) : Mat n := diagonal (signos i j)

theorem giro_propio (i j : Fin n) : propio (media i j) := by
  have he : (fun k => signos i j k * signos i j k) = fun _ => (1:ℝ) := by
    funext k
    unfold signos
    split_ifs <;> norm_num
  have hd : (media i j).det = 1 := by
    rw [media,det_diagonal]
    unfold signos
    rw [Finset.prod_mul_distrib]
    simp
  unfold propio
  refine ⟨?_,?_,hd⟩ <;> rw [media,diagonal_transpose,diagonal_mul_diagonal,he,diagonal_one]

theorem invierte {i j : Fin n} (h : i ≠ j) :
    media i j *ᵥ e i = -e i ∧ media i j *ᵥ e j = -e j := by
  simp [media,e,signos,h,h.symm, Pi.single_neg]

theorem deja {i j k : Fin n} (a : i ≠ k) (b : j ≠ k) :
    media i j *ᵥ e k = e k := by
  simp [media,e,signos,a,b]

theorem anula {i j : Fin n} (h : i ≠ j) {v : E n} (hf : v = media i j *ᵥ v) :
    v i = 0 ∧ v j = 0 := by
  have a := congrFun hf i
  have b := congrFun hf j
  simp [media,mulVec_diagonal,signos,h,h.symm] at a b
  constructor <;> linarith

theorem seleccion (h : responde n) : n = 3 := by
  obtain ⟨f,hs,hr,i,j,ne,hv⟩ := h
  let v := f (e i) (e j)
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hv
  change v k ≠ 0 at hk
  have fix : v = media i j *ᵥ v := by
    dsimp [v]
    rw [← hr _ (giro_propio i j), (invierte ne).1,(invierte ne).2,hs]
  have hki : k ≠ i := fun e => hk (e.symm ▸ (anula ne fix).1)
  have hkj : k ≠ j := fun e => hk (e.symm ▸ (anula ne fix).2)
  have hall : (Finset.univ : Finset (Fin n)) = {i,j,k} := by
    ext l
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    by_contra! h
    have hh : v = media k l *ᵥ v := by
      dsimp [v]
      rw [← hr _ (giro_propio k l), deja hki h.1, deja hkj h.2.1]
    exact hk (anula h.2.2.symm hh).1
  have card := congrArg Finset.card hall
  simpa [ne,hki.symm,hkj.symm] using card

theorem triple (R : Mat 3) (hr : propio R) (u v w : E 3) :
    (R *ᵥ u) ⬝ᵥ crossProduct (R *ᵥ v) (R *ᵥ w) = u ⬝ᵥ crossProduct v w := by
  rw [triple_product_eq_det, triple_product_eq_det]
  have he : (Matrix.of ![u,v,w] : Mat 3) * Rᵀ = Matrix.of ![R *ᵥ u,R *ᵥ v,R *ᵥ w] := by
    ext i j
    fin_cases i <;> simp [Matrix.mul_apply,Matrix.mulVec,dotProduct,mul_comm]
  change (Matrix.of ![R *ᵥ u,R *ᵥ v,R *ᵥ w] : Mat 3).det = (Matrix.of ![u,v,w] : Mat 3).det
  rw [← he,Matrix.det_mul,Matrix.det_transpose,hr.2.2,mul_one]

theorem covariante (R : Mat 3) (hr : propio R) (v w : E 3) :
    crossProduct (R *ᵥ v) (R *ᵥ w) = R *ᵥ crossProduct v w := by
  apply dotProduct_eq
  intro u
  have h := triple R hr (Rᵀ *ᵥ u) v w
  rw [mulVec_mulVec,hr.2.1,one_mulVec,mulVec_transpose,← dotProduct_mulVec] at h
  rw [dotProduct_comm, h, dotProduct_comm]

theorem en_tres : responde 3 := by
  refine ⟨fun x y => crossProduct x y, ?_,covariante,0,1,by decide,?_⟩
  · intro x y
    simp
  · intro h
    have e2 := congrFun h 2
    norm_num [e,cross_apply,Pi.single_apply] at e2

theorem criterio (n : ℕ) : responde n ↔ n = 3 := by
  exact ⟨seleccion,by rintro rfl; exact en_tres⟩

end AxialVII
end
