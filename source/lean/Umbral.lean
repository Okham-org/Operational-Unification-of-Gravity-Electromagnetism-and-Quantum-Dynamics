import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Modelos
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Prod

namespace Umbral
open DimensionModels Module
noncomputable section

/-- Two states already realize a recorded transfer. No spatial assumption. -/
def bit : Account Bool where
  step x y := x = y ∨ (x = false ∧ y = true)
  energy _ := 1
  source x := if x then 0 else 1
  observer x := if x then 1 else 0
  memory x := if x then 1 else 0
  detected x y := x = false ∧ y = true
  tick x y := x = false ∧ y = true

theorem dos_estados : Laws bit ∧ bit.tick false true ∧ Fintype.card Bool = 2 := by
  refine ⟨?_, by simp [bit]⟩
  constructor
  · intro x y h
    obtain ⟨rfl,rfl⟩ : x = false ∧ y = true := h
    simp [bit]
  · intro x
    simp [bit]
  · intro x
    cases x <;> simp [bit]
  · intro x y _
    rfl
  · intro x y h
    exact h

/-- If a linearized anchor carries a nonzero response and also has a
nonzero invariant direction, then the domain has at least two directions.
The map can be a differential, but differentiability is an extra premise. -/
theorem anclaje_regular {X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (D : X →ₗ[ℝ] ℝ) (u v : X) (hu : D u ≠ 0) (hv : v ≠ 0) (fixed : D v = 0) :
    2 ≤ finrank ℝ X := by
  have hr : 0 < finrank ℝ D.range :=
    finrank_pos_iff.mpr ⟨⟨⟨D u, ⟨u,rfl⟩⟩, 0,
      fun e => hu (congrArg Subtype.val e)⟩⟩
  have hk : 0 < finrank ℝ D.ker :=
    finrank_pos_iff.mpr ⟨⟨⟨v, LinearMap.mem_ker.mpr fixed⟩, 0,
      fun e => hv (congrArg Subtype.val e)⟩⟩
  rw [← D.finrank_range_add_finrank_ker]
  exact Nat.add_le_add hr hk

/-- For a differentiable curve at a regular point of a conserved scalar,
the tangent is in the kernel of its differential. -/
theorem trayectoria_regular {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (E : X → ℝ) (γ : ℝ → X) (s c : ℝ)
    (D : X →L[ℝ] ℝ) (u v : X) (hu : D u ≠ 0) (hv : v ≠ 0)
    (dE : HasFDerivAt E D (γ s)) (dγ : HasDerivAt γ v s)
    (balance : ∀ t, E (γ t) = c) : 2 ≤ finrank ℝ X := by
  have h : HasDerivAt (E ∘ γ) (D v) s := dE.comp_hasDerivAt s dγ
  rw [show E ∘ γ = fun _ => c from funext balance] at h
  exact anclaje_regular D.toLinearMap u v hu hv (h.unique (hasDerivAt_const s c))

theorem balance_plano :
    ∃ (D : (ℝ × ℝ) →ₗ[ℝ] ℝ) (u v : ℝ × ℝ), D u ≠ 0 ∧ v ≠ 0 ∧ D v = 0 ∧
      finrank ℝ (ℝ × ℝ) = 2 := by
  refine ⟨LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ, (1,0), (1,-1), ?_⟩
  simp [Module.finrank_prod]

end
end Umbral
