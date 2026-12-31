import Mathlib.Basic.Real.Sign
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Linarith

/-! Balances energéticos, normalización relacional y prueba del péndulo (v0.6). -/

noncomputable section

namespace Principios

/-! La descomposición del total y el aislamiento son hipótesis físicas. -/

theorem isolated_balance {s o r s' o' r' : ℝ} (h : s' + o' + r' = s + o + r) :
    (s' - s) + (o' - o) + (r' - r) = 0 := by
  linarith

theorem observer_compensation {ΔS ΔO ΔR : ℝ}
    (h : ΔS + ΔO + ΔR = 0) (hr : ΔR = 0) : ΔO = -ΔS := by
  linarith

/-- Puede haber redistribución sin cambio neto de energía del observador. -/
theorem internal_transfer (a b δ : ℝ) (h : δ ≠ 0) :
    (a + δ) + (b - δ) = a + b ∧ (a + δ, b - δ) ≠ (a, b) := by
  refine ⟨by ring, fun he => h ?_⟩
  have ha : a + δ = a := congrArg Prod.fst he
  linarith

/-! Principio I. Los índices comunes son las partículas del sistema. -/

variable {N : ℕ}

abbrev Positions (N : ℕ) := Matrix (Fin N) (Fin 3) ℝ
abbrev EnergyMatrix (N : ℕ) := Matrix (Fin N) (Fin N) ℝ

/-- Ejemplo radial. El potencial toma como argumento la separación al cuadrado. -/
def radialInteraction (X : Positions N) (u : ℝ → ℝ) : EnergyMatrix N :=
  Matrix.of fun i j => u (∑ k, (X i k - X j k) ^ 2)

theorem radialInteraction_symmetric (X : Positions N) (u : ℝ → ℝ) :
    (radialInteraction X u).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [radialInteraction, Matrix.of_apply]
  apply congrArg u
  apply Finset.sum_congr rfl
  intro k _
  ring

def energyMatrix (e : Fin N → ℝ) (U : EnergyMatrix N) : EnergyMatrix N :=
  Matrix.of fun i j => if i = j then e i else U i j

theorem energyMatrix_diag (e : Fin N → ℝ) (U : EnergyMatrix N) (i : Fin N) :
    energyMatrix e U i i = e i := ite_eq_left rfl

theorem energyMatrix_pair (e : Fin N → ℝ) (U : EnergyMatrix N) (hU : U.IsSymm)
    {i j : Fin N} (h : i ≠ j) :
    energyMatrix e U i j = U i j ∧ energyMatrix e U j i = U i j :=
  ⟨ite_eq_right h, (ite_eq_right h.symm).trans (hU.apply i j)⟩

theorem energyMatrix_symmetric (e : Fin N → ℝ) (U : EnergyMatrix N) (hU : U.IsSymm) :
    (energyMatrix e U).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  by_cases h : i = j
  · rw [h]
  · obtain ⟨a, b⟩ := energyMatrix_pair e U hU h
    exact b.trans a.symm

def interactionEnergy (U : EnergyMatrix N) : ℝ :=
  ∑ i, ∑ j, if i < j then U i j else 0

def totalEnergy (e : Fin N → ℝ) (U : EnergyMatrix N) : ℝ :=
  (∑ i, e i) + interactionEnergy U

/-- La diagonal y la parte estrictamente superior recuperan el total físico
    definido en el modelo, sin duplicar interacciones. -/
theorem energyMatrix_total (e : Fin N → ℝ) (U : EnergyMatrix N) :
    (∑ i, energyMatrix e U i i) + interactionEnergy (energyMatrix e U) = totalEnergy e U := by
  simp only [energyMatrix_diag, totalEnergy, interactionEnergy]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i < j
  · simp [energyMatrix, h.ne]
  · simp [h]

/-- Sumar la matriz completa cuenta las parejas dos veces y la diagonal solo una. -/
theorem energyMatrix_sum (e : Fin N → ℝ) (U : EnergyMatrix N) (hU : U.IsSymm) :
    (∑ i, ∑ j, energyMatrix e U i j) = (∑ i, e i) + 2 * interactionEnergy U := by
  let upper := fun i j : Fin N => if i < j then U i j else 0
  have entry (i j : Fin N) : energyMatrix e U i j =
      (if i = j then e i else 0) + upper i j + upper j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp [energyMatrix, upper, h.ne, h, h.not_gt]
    · subst j
      simp [energyMatrix, upper]
    · simp [energyMatrix, upper, h.ne', h, h.not_gt, hU.apply i j]
  have swap : (∑ i, ∑ j, upper j i) = interactionEnergy U := Finset.sum_comm
  simp only [entry, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, swap]
  rw [two_mul, ← add_assoc]
  rfl

theorem pair_compensation {e e' : Fin N → ℝ} {U U' : EnergyMatrix N}
    (h : totalEnergy e' U' = totalEnergy e U) :
    (∑ i, e' i) - (∑ i, e i) = -(interactionEnergy U' - interactionEnergy U) := by
  unfold totalEnergy at h
  linarith

/-! Principio V. Se exige que ambas referencias estén definidas y sean no nulas. -/

theorem normalization_scale {q q₀ c : ℝ} (h₀ : q₀ ≠ 0) (hc : 0 < c) :
    c * q₀ ≠ 0 ∧ (c * q) / (c * q₀) = q / q₀ :=
  ⟨mul_ne_zero hc.ne' h₀, mul_div_mul_left _ _ hc.ne'⟩

theorem normalization_affine_iff {q q₀ c b : ℝ} (h₀ : q₀ ≠ 0) (ht : c * q₀ + b ≠ 0) :
    (c * q + b) / (c * q₀ + b) = q / q₀ ↔ b = 0 ∨ q = q₀ := by
  rw [div_eq_div_iff ht h₀, ← sub_eq_zero,
    show (c * q + b) * q₀ - q * (c * q₀ + b) = b * (q₀ - q) by ring,
    mul_eq_zero, sub_eq_zero, eq_comm (a := q₀)]

theorem normalization_example :
    (30 : ℝ) / 20 = 3 / 2 ∧ (300 : ℝ) / 200 = 3 / 2 := by norm_num

/-! Prueba de suficiencia. Se trabaja con el estado instantáneo (θ, ω). -/

def pendulumEnergy (I : ℝ) (V : ℝ → ℝ) (θ ω : ℝ) : ℝ :=
  1 / 2 * I * ω ^ 2 + V θ

def pendulumRecord (I : ℝ) (V : ℝ → ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  (s.1, pendulumEnergy I V s.1 s.2)

theorem pendulum_symmetry (I : ℝ) (V : ℝ → ℝ) (θ ω : ℝ) :
    pendulumEnergy I V θ ω = pendulumEnergy I V θ (-ω) := by
  simp [pendulumEnergy]

theorem pendulum_ambiguity_nonzero (I : ℝ) (V : ℝ → ℝ) (θ ω : ℝ) (hω : ω ≠ 0) :
    pendulumRecord I V (θ, ω) = pendulumRecord I V (θ, -ω) ∧
      Real.sign ω ≠ Real.sign (-ω) := by
  refine ⟨Prod.ext rfl (pendulum_symmetry I V θ ω), fun he => hω ?_⟩
  rw [Real.sign_neg] at he
  exact Real.sign_eq_zero_iff.mp (by linarith)

theorem pendulum_ambiguity (I : ℝ) (V : ℝ → ℝ) (θ ω : ℝ) (hω : 0 < ω) :
    pendulumRecord I V (θ, ω) = pendulumRecord I V (θ, -ω) ∧
      Real.sign ω ≠ Real.sign (-ω) :=
  pendulum_ambiguity_nonzero I V θ ω hω.ne'

/-- Con inercia positiva, la lectura ampliada con el signo determina el estado. -/
theorem pendulum_signed_injective {I : ℝ} (hI : 0 < I) (V : ℝ → ℝ) :
    Function.Injective (fun s : ℝ × ℝ => (pendulumRecord I V s, Real.sign s.2)) := by
  rintro ⟨θ, ω⟩ ⟨θ', ω'⟩ h
  simp only [pendulumRecord, pendulumEnergy, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, he⟩, hs⟩ := h
  have hc : 1 / 2 * I ≠ 0 := mul_ne_zero (by norm_num) hI.ne'
  have hsq := mul_left_cancel₀ hc (add_right_cancel he)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hsame | hopp
  · rw [hsame]
  · rw [hopp, Real.sign_neg] at hs
    have hz : ω' = 0 := Real.sign_eq_zero_iff.mp (by linarith)
    rw [hopp, hz, neg_zero]

end Principios
