import Joint

/- A conditional comparison using the OPEN interval in
openai/math @ a2bbc6fd, StableAttractors/StableNakedSingularities.lean,
lines 35-43. Here j is a regularity order, not the Ricci contraction.
No existence of a basin for any particular exponent or order is used. -/
noncomputable section
namespace VacuumWindow
open Pulse

theorem band {w j : ℝ} (hw : 0 < w) (hj : 0 < j) :
    (2 < exponent w ∧ exponent w < 2+4/j) ↔
    ((j-2)/(j+6) < w ∧ w < 1) := by
  rw [(Joint.index_range hw).2, and_comm]
  apply and_congr_left
  intro _
  unfold exponent
  rw [div_lt_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  field_simp
  constructor <;> intro H <;> linarith

theorem comparison {w x y ν : ℝ} {j : ℕ}
    (hw : 0 < w) (hj : 0 < j)
    (lo : 2 < x) (hi : y ≤ 2+4/(j:ℝ)) (h : ν ∈ Set.Ioo x y)
    (same : ν = exponent w) :
    ((j:ℝ)-2)/(j+6) < w ∧ w < 1 := by
  apply (band hw (by exact_mod_cast hj)).mp
  rw [← same]
  exact ⟨lo.trans h.1,h.2.trans_le hi⟩

theorem excludes_radiation {x y ν : ℝ} {j : ℕ} (hj : 6 ≤ j)
    (hi : y ≤ 2+4/(j:ℝ)) (h : ν ∈ Set.Ioo x y) :
    ν < exponent (1/3) := by
  have hh : (6:ℝ) ≤ j := by exact_mod_cast hj
  have t := div_le_div_of_nonneg_left (show 0 ≤ (4:ℝ) by norm_num) (by norm_num) hh
  rw [Joint.radiation.1]
  linarith [h.2]

#print axioms band
#print axioms comparison
#print axioms excludes_radiation
end VacuumWindow
