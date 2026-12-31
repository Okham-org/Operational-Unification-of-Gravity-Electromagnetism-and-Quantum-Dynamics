import Espinor
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Límite del modelo de un solo grupo. No se presupone continuidad del
homomorfismo, solo que respete la composición de las transformaciones. -/
namespace Extension
open Complex Matrix Ejemplos
open scoped ComplexConjugate
noncomputable section

theorem mitad (p : Circle) : ∃ q : Circle, q * q = p := by
  obtain ⟨x, rfl⟩ := Circle.exp_surjective p
  exact ⟨Circle.exp (x / 2), by rw [← Circle.exp_add, add_halves]⟩

theorem igual_columna {U V : SU2} (e : U.val 0 0 = V.val 0 0)
    (f : U.val 1 0 = V.val 1 0) : U = V := by
  apply Subtype.ext
  exact (Espinor.columna U).trans (by rw [e,f]; exact (Espinor.columna V).symm)

def arco (k c : Circle) : SU2 :=
  Espinor.giro ⟨(↑(c:ℂ).re, (k:ℂ) * ↑(c:ℂ).im), by
    rw [Espinor.misma_esfera]
    simpa only [Hopf.Unidad, normSq_mul, Circle.normSq_coe, normSq_ofReal, one_mul]
      using (normSq_apply (c:ℂ)).symm.trans (Circle.normSq_coe c)⟩

theorem doble (k c : Circle) : arco k c * arco k c = arco k (c * c) := by
  have hk : conj (k:ℂ) * (k:ℂ) = 1 := by rw [← normSq_eq_conj_mul_self,Circle.normSq_coe,ofReal_one]
  apply igual_columna <;>
    simp [arco, Espinor.giro, Espinor.matriz, Complex.mul_re, Complex.mul_im]
  · linear_combination -(↑(c:ℂ).im)^2 * hk
  · ring

theorem invierte_arco (k c : Circle) : arco k c * A₂ * arco k c = A₂ := by
  have h : (arco k c) * A₂ = A₂ * arco k c⁻¹ := by
    apply igual_columna <;>
      simp [arco, Espinor.giro, Espinor.matriz,
        A₂, ← Circle.coe_inv_eq_conj] <;> ring
  have g : arco k c⁻¹ * arco k c = 1 := by
    have hc := (normSq_apply (c:ℂ)).symm.trans (Circle.normSq_coe c)
    have hk : conj (k:ℂ) * (k:ℂ) = 1 := by rw [← normSq_eq_conj_mul_self,Circle.normSq_coe,ofReal_one]
    apply igual_columna <;>
      simp [arco, Espinor.giro, Espinor.matriz]
    · have h' := congrArg Complex.ofReal hc
      push_cast at h'
      linear_combination h' + (↑(c:ℂ).im)^2 * hk
    · ring
  rw [h, mul_assoc, g, mul_one]

theorem invierte_diagonal (p : Circle) : Config.d p * B₂ * Config.d p = B₂ := by
  apply igual_columna <;>
    simp [Config.d, Config.desde, Config.dos, B₂]

theorem factores (U : SU2) : ∃ k c p : Circle, U = arco k c * Config.d p := by
  obtain ⟨⟨⟨z,w⟩,h⟩,rfl⟩ := Espinor.biyeccion.2 U
  change ‖z‖^2 + ‖w‖^2 = 1 at h
  let c : Circle := ⟨⟨‖z‖,‖w‖⟩, mem_sphere_zero_iff_norm.mpr (by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, normSq_apply]
    simpa only [pow_two, one_mul] using h)⟩
  let p := Circle.exp z.arg
  let q := Circle.exp w.arg
  have hp : (‖z‖ : ℂ) * (p:ℂ) = z := norm_mul_exp_arg_mul_I z
  have hq : (‖w‖ : ℂ) * (q:ℂ) = w := norm_mul_exp_arg_mul_I w
  refine ⟨q * p⁻¹, c, p, ?_⟩
  apply igual_columna <;>
    simp [arco, Espinor.giro, Espinor.matriz, Config.d, Config.desde, Config.dos,
      c]
  · exact hp.symm
  · refine hq.symm.trans ?_
    field_simp

variable {K : Type*} [CommGroup K] (f : SU2 →* K)

theorem cuadrado {U V : SU2} (h : U * V * U = V) : f (U * U) = 1 := by
  have e := congrArg f h
  rw [map_mul, map_mul, mul_right_comm] at e
  exact mul_right_cancel (b:=f V) (by rwa [map_mul,one_mul])

theorem trivial (U : SU2) : f U = 1 := by
  obtain ⟨k,c,p,rfl⟩ := factores U
  obtain ⟨a,rfl⟩ := mitad c
  obtain ⟨b,rfl⟩ := mitad p
  rw [← doble, map_mul Config.d, map_mul, cuadrado f (invierte_arco k a),
    cuadrado f (invierte_diagonal b), one_mul]

/-- La componente abeliana de cualquier lectura multiplicativa solo depende
del factor circular. -/
theorem independiente (g : (Circle × SU2) →* K) (p : Circle) (U : SU2) :
    g (p,U) = g (p,1) := by
  let i : SU2 →* Circle × SU2 := {
    toFun := fun V => (1,V)
    map_one' := rfl
    map_mul' := fun a b => by simp }
  have e : g (1,U) = 1 := trivial (g.comp i) U
  rw [show (p,U) = (p,(1 : SU2)) * ((1 : Circle),U) by simp, map_mul, e, mul_one]

end
end Extension
