import Mathlib

/-!
# Geometría del octaedro y ceros de la función zeta

Las coordenadas se definen a partir de dos exponentes complementarios. Se comprueba
el balance en toda la franja. El cierre analítico sigue siendo una condición
sobre la función zeta. Los últimos teoremas expresan equivalencias lógicas.
-/

noncomputable section

namespace Okham.Octahedron

open scoped ComplexConjugate

/-- Parte común a los dos exponentes. -/
def q (σ : ℝ) : ℝ := min σ (1 - σ)

/-- Diferencia orientada del segundo exponente respecto del primero. -/
def z (σ : ℝ) : ℝ := 1 - 2 * σ

def node (σ : ℝ) : ℝ × ℝ × ℝ := (q σ, q σ, z σ)

def project (u : ℝ × ℝ × ℝ) : ℝ × ℝ := (u.1, u.2.1)

theorem reflect_z (σ : ℝ) : z (1 - σ) = -z σ := by
  unfold z
  ring

theorem reflect_q (σ : ℝ) : q (1 - σ) = q σ := by
  unfold q
  rw [sub_sub_cancel, min_comm]

theorem balance (σ : ℝ) : 2 * q σ + |z σ| = 1 := by
  unfold q z
  rcases le_total σ (1 - σ) with h | h
  · rw [min_eq_left h, abs_of_nonneg (by linarith : 0 ≤ 1 - 2 * σ)]
    ring
  · rw [min_eq_right h, abs_of_nonpos (by linarith : 1 - 2 * σ ≤ 0)]
    ring

theorem on_octahedron {σ : ℝ} (h₀ : 0 ≤ σ) (h₁ : σ ≤ 1) :
    |(node σ).1| + |(node σ).2.1| + |(node σ).2.2| = 1 := by
  have hq : 0 ≤ q σ := le_min h₀ (sub_nonneg.mpr h₁)
  change |q σ| + |q σ| + |z σ| = 1
  rw [abs_of_nonneg hq, ← two_mul, balance]

theorem z_eq_zero_iff (σ : ℝ) : z σ = 0 ↔ σ = 1 / 2 := by
  unfold z
  constructor <;> intro h <;> linarith

theorem reconstruction (σ : ℝ) : (1 - z σ) / 2 = σ := by
  unfold z
  ring

theorem node_injective : Function.Injective node := by
  intro σ τ h
  have hz : z σ = z τ := congrArg (fun u : ℝ × ℝ × ℝ => u.2.2) h
  calc σ = (1 - z σ) / 2 := (reconstruction σ).symm
       _ = (1 - z τ) / 2 := by rw [hz]
       _ = τ := reconstruction τ

theorem same_q_iff (σ τ : ℝ) : q σ = q τ ↔ σ = τ ∨ σ = 1 - τ := by
  constructor
  · intro h
    have hu : |z σ| = |z τ| := by linarith [balance σ, balance τ]
    rcases abs_eq_abs.mp hu with he | he
    · left
      unfold z at he
      linarith
    · right
      unfold z at he
      linarith
  · rintro (rfl | rfl)
    · rfl
    · exact reflect_q _

theorem quarter_witness :
    node (1 / 4) = (1 / 4, 1 / 4, 1 / 2) ∧
    node (3 / 4) = (1 / 4, 1 / 4, -(1 / 2)) ∧
    project (node (1 / 4)) = project (node (3 / 4)) ∧
    node (1 / 4) ≠ node (3 / 4) := by
  norm_num [node, project, q, z, min_def]

/-- Las exclusiones coinciden con la definición de RiemannHypothesis de Mathlib. -/
def ZeroHeight : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → (¬ ∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → z s.re = 0

theorem zeroHeight_iff_RH : ZeroHeight ↔ RiemannHypothesis := by
  unfold ZeroHeight RiemannHypothesis
  simp only [z_eq_zero_iff]

#print axioms reflect_z
#print axioms reflect_q
#print axioms balance
#print axioms on_octahedron
#print axioms z_eq_zero_iff
#print axioms reconstruction
#print axioms node_injective
#print axioms same_q_iff
#print axioms quarter_witness
#print axioms zeroHeight_iff_RH

end Okham.Octahedron
