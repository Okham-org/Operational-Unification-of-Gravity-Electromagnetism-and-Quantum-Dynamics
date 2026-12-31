import ResponseNetwork
import RadialGravity

/-!
A second route to the exterior squared lapse. Independent of the radial
differential equation. F r E is chosen as the square of a clock rate
relative to infinity. E is the total source energy in a common ledger,
with zero at the empty state. Radius r is areal. Dilations here relate
physically different preparations, not changes of units.
-/

noncomputable section
namespace ClockSimilarity
open ResponseLaw

variable {F : ℝ → ℝ → ℝ} {a H r E M ε η : ℝ}

/-- a is a reference radius and H the largest energy tested there. -/
def gain (F : ℝ → ℝ → ℝ) (a H : ℝ) := -a * ResponseLaw.slope (F a) H / 2

def dilation (F : ℝ → ℝ → ℝ) (a H η : ℝ) : Prop :=
  ∀ s t, 0 < s → inside H t → |F (s*a) (s*t) - F a t| ≤ η

/-- Only the wedge 0 ≤ a*E/r ≤ H is claimed. The error concerns the
squared rate, not its derivative. The factor 2 defines the convention for k. -/
theorem estimate (ha : 0 < a) (hH : 0 < H) (hr : 0 < r)
    (hx : inside H (a*E/r)) (base : F a 0 = 1)
    (bound : ∀ t, inside H t → |F a t| ≤ M)
    (he : 0 ≤ ε) (rule : test (F a) H ε) (scale : dilation F a H η) :
    |F r E - (1 - 2*gain F a H*E/r)| ≤ η + ε := by
  have cmp := scale (r/a) _ (div_pos hr ha) hx
  rw [div_mul_cancel₀ _ ha.ne',show r/a*(a*E/r) = E by field_simp] at cmp
  have aff := stability hH he bound rule hx
  rw [base] at aff
  have id : F a (a*E/r) - (1 - 2*gain F a H*E/r) =
      F a (a*E/r) - 1 - ResponseLaw.slope (F a) H * (a*E/r) := by
    unfold gain
    ring
  exact (abs_sub_le _ (F a (a*E/r)) _).trans (add_le_add cmp (by rw [id]; exact aff))

theorem profile (ha : 0 < a) (hH : 0 < H) (hr : 0 < r)
    (hx : inside H (a*E/r)) (base : F a 0 = 1)
    (bound : ∀ t, inside H t → |F a t| ≤ M)
    (rule : test (F a) H 0) (scale : dilation F a H 0) :
    F r E = 1 - 2*gain F a H*E/r := by
  have h := estimate ha hH hr hx base bound le_rfl rule scale
  rw [add_zero,abs_nonpos_iff,sub_eq_zero] at h
  exact h

theorem attraction_iff (ha : 0 < a) (hH : 0 < H) (base : F a 0 = 1) :
    0 < gain F a H ↔ F a H < 1 := by
  unfold gain ResponseLaw.slope
  rw [base, neg_mul, ← mul_neg, ← neg_div, neg_sub]
  constructor
  · intro h
    by_contra! h'
    have h0 := mul_nonpos_of_nonneg_of_nonpos ha.le
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') hH.le)
    linarith
  · intro h
    exact div_pos (mul_pos ha (div_pos (sub_pos.mpr h) hH)) (by norm_num)

/-- A fixed extra length breaks the proposed joint scaling even under
an exact linear dependence on energy. -/
theorem shift_breaks (ha : 0 < a) (hH : 0 < H) {k δ : ℝ} (hk : 0 < k) (hd : 0 < δ) :
    ¬ dilation (fun r E => RadialGravity.shifted δ (k*E) r) a H 0 := by
  intro scale
  have h := scale 2 H (by norm_num) ⟨hH.le,le_rfl⟩
  simp only [RadialGravity.shifted, abs_nonpos_iff, sub_eq_zero, sub_right_inj] at h
  field_simp at h
  nlinarith [mul_pos (mul_pos hk hH) hd]

/-- Selecting a different clock variable gives the same first-order
coefficient but a distinct squared rate. This alternative has no extra
length scale. Here x denotes kE/r. -/
theorem choice_matters {x : ℝ} (p : 0 < x) (q : x < 1/2) :
    0 < 1-2*x ∧ (1-x)^2 - (1-2*x) = x^2 ∧ 1-2*x < (1-x)^2 ∧ (1-x)^2 < 1 := by
  refine ⟨by linarith, by ring, ?_, ?_⟩ <;> nlinarith [sq_pos_of_pos p]

end ClockSimilarity
