import SharedSky

/-! Calibration shared by both withheld readings.
b bounds one unknown additive correction c to the two reserved readings.
The additional independent absolute error cap ε applies to all eleven. -/
noncomputable section
namespace SharedBias
open SkyBound SharedSky

def Feasible (s : Nine) (δ b ε : ℝ) : Prop :=
  ∃ c : ℝ, |c| ≤ b ∧ Both s (predict s + 3*δ + c) (minus s - 3*δ + c) ε

theorem difference {s : Nine} {r t ε : ℝ} (h : Both s r t ε) :
    |(r - predict s) - (t - minus s)| ≤ 16/3 * ε := by
  obtain ⟨T,hs,hr,ht⟩ := h
  rw [← exact_prediction,predict_formula,abs_le] at hr
  rw [← reverse_exact,minus,abs_le] at ht
  rw [predict_formula,minus,abs_le]
  have h0 := abs_le.mp (hs 0)
  have h1 := abs_le.mp (hs 1)
  have h2 := abs_le.mp (hs 2)
  have h3 := abs_le.mp (hs 3)
  have h4 := abs_le.mp (hs 4)
  have h5 := abs_le.mp (hs 5)
  constructor <;> linarith

def shift (s : Nine) (d z : ℝ) : Nine :=
  fun i => s i + ![d,-d,d,-d,z,-d,d,d,d] i

/-- Two separating inequalities are jointly sufficient on this family. -/
theorem threshold (s : Nine) (δ b ε : ℝ) (hd : 0 ≤ δ) (hb : 0 ≤ b) :
    Feasible s δ b ε ↔ max (9/8*δ) ((297*δ-27*b)/244) ≤ ε := by
  constructor
  · rintro ⟨c,hc,h⟩
    rw [max_le_iff]
    exact ⟨by linarith [(abs_le.mp (difference h)).2],
      by linarith [(abs_le.mp (dual h)).2,(abs_le.mp hc).1]⟩
  · intro h
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
    let d := min ε (297/244*δ)
    have de : d ≤ ε := min_le_left _ _
    have du : d ≤ 297/244*δ := min_le_right _ _
    have dl : 9/8*δ ≤ d := le_min h₁ (by linarith)
    have cost : (297*δ-27*b)/244 ≤ d := le_min h₂ (by linarith)
    let c := (244*d-297*δ)/27
    let z := 18*δ-15*d
    have hc : |c| ≤ b := by unfold c; rw [abs_le]; constructor <;> linarith
    have hz : -d ≤ z ∧ z ≤ d := by unfold z; constructor <;> linarith
    obtain ⟨T,ht⟩ := onto (shift s d z)
    refine ⟨c,hc,T,?_,?_,?_⟩
    · intro i
      rw [ht,abs_le]
      fin_cases i <;> norm_num [shift] <;> constructor <;> linarith
    · rw [← exact_prediction,ht,predict_formula,predict_formula,abs_le]
      norm_num [shift,c,z]
      constructor <;> linarith
    · rw [← reverse_exact,ht,abs_le]
      norm_num [minus,shift,c,z]
      constructor <;> linarith

#print axioms difference
#print axioms threshold
end SharedBias
