import Pulse

/- Translation of openai/math a2bbc6fd, VacuumCollapse/BlackHoleFormation/
Law/Comparison.lean, ll. 38-52. The time t is an interval. Comparisons are
dimensionless. Only the definitions of the measurement protocol are used. -/
noncomputable section
namespace ExternalScale
open Pulse Filter Topology Real

def accurate (C t z : ℝ) : Prop := 0 < t ∧ |log t + z| ≤ C
def markScale (g : ℝ) (E : ℝ → ℝ) : Prop :=
  ∃ C, ∀ᶠ Y in atTop, accurate C (E Y) (log Y / g)

theorem one {w Y C : ℝ} {r : Row} (hw : 0 < w) (h : r.Calibrated w)
    (hy : r.signal = Y) :
    accurate C r.duration (log Y / exponent w) ↔ |log r.B| ≤ C := by
  rw [← Row.calibrated_defect r w hw h]
  unfold accurate Row.defect Row.L Row.D
  rw [hy, one_div, log_inv, sub_neg_eq_add, add_comm, and_iff_right r.ht]

theorem protocol {R : ℝ → Row} {w : ℝ} (hw : 0 < w)
    (h : ∀ᶠ Y in atTop, (R Y).Calibrated w ∧ (R Y).signal = Y) :
    markScale (exponent w) (fun Y => (R Y).duration) ↔
      ∃ C : ℝ, ∀ᶠ Y in atTop, |log (R Y).B| ≤ C := by
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C,?_⟩
    filter_upwards [h,hC] with Y q r
    exact (one hw q.1 q.2).mp r
  · rintro ⟨C,hC⟩
    refine ⟨C,?_⟩
    filter_upwards [h,hC] with Y q r
    exact (one hw q.1 q.2).mpr r

#print axioms one
#print axioms protocol
end ExternalScale
