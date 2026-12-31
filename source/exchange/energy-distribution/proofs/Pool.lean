import ExchangeSelection
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Pool
open Set Refinement

/-- All of B reaches a fresh block only if it has all the weight, and conversely.
An apparently cheap transfer hypothesis can fix a global response by itself. -/
theorem full {B C D : ℝ} {f : ℝ → ℝ → ℝ}
    (hb : 0 < B) (hc : 0 < C) (h : Rule B C f)
    (hd : D ∈ Icc 0 C) :
    f 0 D = B ↔ D = C ∧ f B 0 = 0 := by
  have he : B = f B 0 + f 0 C :=
    h.total.symm.trans (split_axes h ⟨hb.le,le_rfl⟩ ⟨hc.le,le_rfl⟩)
  have he0 := h.nonneg B ⟨hb.le,le_rfl⟩ 0 ⟨le_rfl,hc.le⟩
  have hax := (axes hb.le hc.le h).2
  have mul : C * f 0 D = D * f 0 C := proportional hax hd
  constructor
  · intro H
    have le : f 0 D ≤ f 0 C := monotone hax hd ⟨hc.le,le_rfl⟩ hd.2
    have eq : f 0 C = B := by linarith
    rw [H,eq] at mul
    exact ⟨mul_right_cancel₀ hb.ne' mul.symm, by linarith⟩
  · rintro ⟨rfl,e⟩
    linarith

/-- For newborn channels, a common rescaling of the weight is invisible. -/
theorem scale {c D Q k : ℝ} (hk : k ≠ 0) :
    Q*(k*c)/(k*D) = Q*c/D := by
  rw [← mul_assoc, mul_comm Q k, mul_assoc, mul_div_mul_left _ _ hk]

/-- Every proposed allocation can be reproduced by fitting unconstrained weights. -/
theorem circular {B y : ℝ} (hb : 0 < B) (hy : y ∈ Icc 0 B) :
    ∃ c ∈ Icc 0 B, B*c/B = y := by
  exact ⟨y,hy,by field_simp⟩

/-- Independent exchangeable units force proportional weights. -/
theorem units {F : ℕ → ℝ} (empty : F 0 = 0) (step : ∀ n, F (n+1)=F n+F 1)
    (n : ℕ) : F n = (n:ℝ)*F 1 := by
  induction n with
  | zero => simpa
  | succ n ih => rw [step,ih,Nat.cast_succ]; ring

end Pool
