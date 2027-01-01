import Sampling

/-! The balanced port law from Sections 11 and 17.5, used here as a definition.
The parameter below is an amplitude encoding and need not be in the critical strip.
The transfer uses no zeta hypothesis and no gravitational field equation. -/
noncomputable section
namespace ArmFringe
open Real ArmProjection ArmSampling

def probability (F : ℂ) (β : ℝ) :=
  (1 + (Complex.exp ((β:ℂ) * Complex.I) * F).re) / 2

def contrast (F : ℂ) (β : ℝ) := 2 * probability F β - 1
def code (F : ℂ) := -(log ‖F‖ / log 2)
def angle (F : ℂ) (β : ℝ) := β + F.arg + π

theorem amplitude_code {F : ℂ} (h : F ≠ 0) : radius (code F) = ‖F‖ := by
  have hl := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  rw [radius, code, neg_neg, Real.rpow_def_of_pos (by norm_num),
    mul_div_cancel₀ _ hl, Real.exp_log (norm_pos_iff.mpr h)]

theorem arm_port {F : ℂ} (h : F ≠ 0) (β : ℝ) :
    contrast F β = u (code F) (angle F β) := by
  have p := Complex.cos_arg h
  have q₁ := Complex.sin_arg F
  have hn := (norm_pos_iff.mpr h).ne'
  rw [contrast, probability, form, amplitude_code h, angle, Real.cos_add_pi,
    Real.cos_add, p, q₁, Complex.mul_re, Complex.exp_re, Complex.exp_im]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Real.exp_zero]
  field_simp
  ring

/-- Four exact probabilities predict the next one and recover visibility squared.
The input to each setting is the same complex F. -/
theorem four_predict {F : ℂ} (h : F ≠ 0) (β δ : ℝ) (hs : sin δ ≠ 0) :
    let x := contrast F β
    let y := contrast F (β+δ)
    let z := contrast F (β+δ+δ)
    let w := contrast F (β+δ+δ+δ)
    let c := estimate x y z w
    c = cos δ ∧ q c x y / (1 - c^2) = ‖F‖^2 ∧
      probability F (β+δ+δ+δ+δ) = (1 + 2*c*w-z)/2 := by
  have adj (x : ℝ) : angle F (x+δ) = angle F x + δ := by unfold angle; ring
  have next := recurrence (code F) (angle F β + δ + δ) δ
  have link := arm_port h (β+δ+δ+δ+δ)
  simp only [contrast, adj] at link
  dsimp only
  simp only [arm_port h, adj]
  have val := geometric_readout (code F) (angle F β) δ hs
  rw [amplitude_code h] at val
  have idn := four (code F) (angle F β) δ hs
  refine ⟨idn, val, ?_⟩
  rw [idn]
  linarith

theorem zero_contrast (β : ℝ) : probability 0 β = 1/2 := by simp [probability]

#print axioms amplitude_code
#print axioms arm_port
#print axioms four_predict
#print axioms zero_contrast
end ArmFringe
