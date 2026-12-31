import Qubit

/-! The fixed spatial phase changes the relative phase of a two-level state.
    This unitary conjugates the drive and rotates the two source components
    by the same angle. The rotation is constant along each temporal curve. -/
noncomputable section
namespace Rotate
open Qubit Complex
open scoped InnerProductSpace ComplexConjugate

def rot (s : ℝ) : E →L[ℂ] E := rank 0 0 + osc (-s) • rank 1 1

theorem rot_apply (s : ℝ) (v : E) : rot s v = ket (v 0) (osc (-s) * v 1) := by
  change v 0 • e 0 + osc (-s) • (v 1 • e 1) = _
  rw [smul_smul]
  rfl

theorem rot_zero (s : ℝ) (v : E) : rot s v 0 = v 0 := by rw [rot_apply,ket_zero]

theorem rot_one (s : ℝ) (v : E) : rot s v 1 = osc (-s) * v 1 := by rw [rot_apply,ket_one]

theorem inner_rot (s : ℝ) (v w : E) : ⟪rot s v,rot s w⟫_ℂ = ⟪v,w⟫_ℂ := by
  rw [inner_pair,inner_pair,rot_zero,rot_zero,rot_one,rot_one,map_mul,
    mul_mul_mul_comm (osc (-s)),osc_mul_conj,one_mul]

theorem norm_rot (s : ℝ) (v : E) : ‖rot s v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ),inner_rot]

theorem osc_re (s : ℝ) : (osc (-s)).re = Real.cos s := by
  rw [osc_eq,Real.cos_neg,add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero]

theorem osc_im (s : ℝ) : (osc (-s)).im = -Real.sin s := by
  rw [osc_eq,Real.sin_neg,add_im,ofReal_im,mul_I_im,ofReal_re,zero_add]

theorem j1_rot (s : ℝ) (v : E) :
    j1 (rot s v) = j1 v * Real.cos s + j2 v * Real.sin s := by
  rw [j1_pair,j1_pair,j2_pair,rot_one,rot_zero,mul_assoc,mul_re (osc (-s)),osc_re,osc_im]
  ring

theorem j2_rot (s : ℝ) (v : E) :
    j2 (rot s v) = j2 v * Real.cos s - j1 v * Real.sin s := by
  rw [j2_pair,j2_pair,j1_pair,rot_one,rot_zero,mul_assoc,mul_im (osc (-s)),osc_re,osc_im]
  ring

theorem rotate_plus (s a b : ℝ) :
    ((a*Real.cos s + b*Real.sin s : ℝ) : ℂ) +
    ((b*Real.cos s - a*Real.sin s : ℝ) : ℂ) * I = osc (-s) * (a + b*I) := by
  rw [osc_eq,Real.cos_neg,Real.sin_neg]
  simp only [ofReal_add,ofReal_mul,ofReal_neg,ofReal_sub]
  linear_combination ((b : ℂ) * Real.sin s) * Complex.I_sq

theorem rotate_minus (s a b : ℝ) :
    ((a*Real.cos s + b*Real.sin s : ℝ) : ℂ) -
    ((b*Real.cos s - a*Real.sin s : ℝ) : ℂ) * I = conj (osc (-s)) * (a - b*I) := by
  have h := congrArg (conj : ℂ → ℂ) (rotate_plus s a b)
  simpa only [map_add,map_mul,conj_I,conj_ofReal,mul_neg,←sub_eq_add_neg] using h

theorem intertwine (s a b : ℝ) (v : E) :
    rot s (H a b v) =
    H (a * Real.cos s + b * Real.sin s) (b * Real.cos s - a * Real.sin s) (rot s v) := by
  apply PiLp.ext
  intro i
  fin_cases i
  · rw [show (⟨0, by decide⟩ : Fin 2) = 0 by rfl]
    rw [rot_zero,H_zero,H_zero,rot_zero,rot_one,rotate_minus]
    linear_combination -7 * (a - b*I) * v 1 * (osc_mul_conj (-s))
  · rw [show (⟨1, by decide⟩ : Fin 2) = 1 by rfl]
    rw [rot_one,H_one,H_one,rot_zero,rot_one,rotate_plus]
    ring

theorem local_evolution (s t a b : ℝ) (ψ : ℝ → E) (w : E)
    (hd : HasDerivAt ψ w t) (he : I • w = H a b (ψ t)) :
    I • deriv (fun r => rot s (ψ r)) t =
    H (a * Real.cos s + b * Real.sin s) (b * Real.cos s - a * Real.sin s) (rot s (ψ t)) := by
  have hr : HasDerivAt (fun r => rot s (ψ r)) (rot s w) t :=
    ((rot s).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd
  rw [hr.deriv, ← map_smul,he,intertwine]

end Rotate
