import Config
import Hopf
import Toro

/-! Dos fases normalizadas. La altura es una coordenada de la imagen de Hopf.
El enunciado no identifica la norma con energía ni determina una dinámica. -/
namespace Espinor
open Complex Matrix Ejemplos
open scoped ComplexConjugate
noncomputable section

theorem misma_esfera (x : ℂ × ℂ) : x ∈ Toro.esfera ↔ Hopf.Unidad x.1 x.2 := by
  simp only [Toro.esfera, Set.mem_ofPred_eq, Complex.sq_norm, Hopf.Unidad]

def banda (h : ℝ) : Set (ℂ × ℂ) :=
  {x | Hopf.Unidad x.1 x.2 ∧ (Hopf.H x.1 x.2).2 = h}

theorem latitud {h : ℝ} (l : -1 ≤ h) (r : h ≤ 1) :
    banda h = Toro.nivel (Real.sqrt ((1+h)/2)) (Real.sqrt (1-((1+h)/2))) := by
  rw [Toro.estrato (by linarith) (by linarith)]
  ext x
  simp only [banda, Set.mem_ofPred_eq, misma_esfera, Complex.sq_norm, Hopf.Unidad, Hopf.H]
  constructor <;> rintro ⟨a,b⟩ <;> exact ⟨a,by linarith⟩

theorem toro {h : ℝ} (l : -1 < h) (r : h < 1) :
    Nonempty ((Circle × Circle) ≃ₜ banda h) := by
  rw [latitud l.le r.le]
  exact ⟨Toro.homeo (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith))⟩

theorem polos : Nonempty (Circle ≃ₜ banda (-1)) ∧ Nonempty (Circle ≃ₜ banda 1) := by
  rw [latitud le_rfl (by norm_num), latitud (by norm_num) le_rfl]
  rw [show ((1:ℝ) + -1) / 2 = 0 by norm_num, show ((1:ℝ) + 1) / 2 = 1 by norm_num, sub_zero, sub_self, Real.sqrt_zero, Real.sqrt_one]
  exact ⟨⟨Toro.izquierdo⟩, ⟨Toro.derecho⟩⟩

def proyeccion (x : ℂ × ℂ) := Hopf.H x.1 x.2

theorem diferencia (a b : ℝ) (p : Circle × Circle) :
    proyeccion (Toro.par a b p) =
      ((2 * (a:ℂ) * b) * ((p.1:ℂ) * conj (p.2:ℂ)), a^2-b^2) := by
  apply Prod.ext
  · simp only [proyeccion, Toro.par, Hopf.H, map_mul, conj_ofReal]
    ring
  · simp only [proyeccion, Toro.par, Hopf.H, normSq_mul, Circle.normSq_coe,
      normSq_ofReal, mul_one, pow_two]

theorem fase_relativa {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p q : Circle × Circle) :
    proyeccion (Toro.par a b p) = proyeccion (Toro.par a b q) ↔
      (p.1:ℂ) * conj (p.2:ℂ) = (q.1:ℂ) * conj (q.2:ℂ) := by
  rw [diferencia, diferencia, Prod.mk.injEq, and_iff_left rfl]
  exact mul_right_inj' (by simp [ha.ne', hb.ne'])

def matriz (z w : ℂ) := !![z, -conj w; w, conj z]

theorem determinante (z w : ℂ) : (matriz z w).det = ((normSq z + normSq w : ℝ) : ℂ) := by
  simp [matriz, det_fin_two, ofReal_add, mul_conj, mul_comm (conj w) w]

def giro (x : Toro.esfera) : SU2 := ⟨matriz x.val.1 x.val.2, by
  obtain ⟨⟨z,w⟩,hx⟩ := x
  have h : normSq z + normSq w = 1 := (misma_esfera _).mp hx
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, star_eq_conjTranspose]
  constructor
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    have hn : z * conj z + w * conj w = 1 := by rw [mul_conj, mul_conj, ← ofReal_add, h, ofReal_one]
    fin_cases i <;> fin_cases j <;> simp [matriz] <;> first | linear_combination hn | ring
  · rw [determinante, h, ofReal_one]⟩

theorem columna (U : SU2) : U.val = matriz (U.val 0 0) (U.val 1 0) := by
  obtain ⟨A,hA⟩ := U
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, star_eq_conjTranspose] at hA
  have e : A.adjugate = Aᴴ := by
    have e1 : A.adjugate * A = 1 := by rw [adjugate_mul, hA.2, one_smul]
    calc
      _ = A.adjugate * (A * Aᴴ) := by rw [hA.1, mul_one]
      _ = _ := by rw [← mul_assoc, e1, one_mul]
  rw [adjugate_fin_two] at e
  have e₁ := congrArg (fun T => T 0 0) e
  have e₂ := congrArg (fun T => T 0 1) e
  simp at e₁ e₂
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matriz, e₁, neg_eq_iff_eq_neg.mp e₂]

theorem biyeccion : Function.Bijective giro := by
  constructor
  · intro x y he
    exact Subtype.ext (Prod.ext (congrArg (fun M : SU2 => M.val 0 0) he)
      (congrArg (fun M : SU2 => M.val 1 0) he))
  · intro U
    have h := (mem_specialUnitaryGroup_iff.mp U.property).2
    rw [columna U, determinante] at h
    have hx : (U.val 0 0, U.val 1 0) ∈ Toro.esfera :=
      (misma_esfera _).mpr (ofReal_injective (h.trans ofReal_one.symm))
    exact ⟨⟨_, hx⟩, Subtype.ext (columna U).symm⟩

end
end Espinor
