import Rolling

/-! A spin measurement can separate dissipation from a change of mass profile.
All fractions use the input energy as denominator. -/
noncomputable section
namespace Ambiguity

def advance (I loss : ℝ) : ℝ := (1-loss)/(1+I)
def spin (I loss : ℝ) : ℝ := I * advance I loss
def reach2 (I loss H h : ℝ) : ℝ := 4*H*h * advance I loss

theorem budget {I : ℝ} (hi : 0 ≤ I) (loss : ℝ) :
    advance I loss + spin I loss + loss = 1 := by
  have pos : 0 < 1+I := by linarith
  unfold spin advance
  field_simp
  ring

theorem same_ranges {I J u v : ℝ} :
    (∀ H h : ℝ, 0 < H → 0 < h → reach2 I u H h = reach2 J v H h) ↔
    advance I u = advance J v := by
  constructor
  · intro test
    simpa [reach2] using test 1 1 one_pos one_pos
  · intro e H h _ _
    unfold reach2
    rw [e]

theorem matched :
    (∀ H h : ℝ, 0 < H → 0 < h →
        reach2 (2/5) (8/155) H h = reach2 (10/21) 0 H h) ∧
    advance (10/21) 0 = 21/31 ∧
    spin (10/21) 0 - spin (2/5) (8/155) = 8/155 := by
  rw [same_ranges]
  norm_num [advance,spin]

theorem release {I u : ℝ} (hi : 0 ≤ I) (hu : u < 1) :
    0 < advance I u := div_pos (by linarith) (by linarith)

theorem identify {I J u v : ℝ} (hi : 0 ≤ I) (hj : 0 ≤ J) (hu : u < 1)
    (a : advance I u = advance J v) (s : spin I u = spin J v) :
    I = J ∧ u = v := by
  have left := budget hi u
  have right := budget hj v
  constructor
  · unfold spin at s
    rw [← a] at s
    exact mul_right_cancel₀ (release hi hu).ne' s
  · linarith

end Ambiguity
