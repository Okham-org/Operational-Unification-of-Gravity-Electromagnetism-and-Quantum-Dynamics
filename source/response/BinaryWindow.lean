import GroupingInteraction

/-!
# What is invisible to two-block comparisons at fixed total H?

With bounded energy these comparisons see only the part antisymmetric
under reflection about H/2, once the endpoint chord is subtracted.
An exact hidden perturbation can coexist with a positive calibration.
-/
noncomputable section
namespace BinaryWindow
open GroupingInteraction PacketResponse ResponseLaw

variable {U : ℝ → ℝ} {H δ M : ℝ}

/-- Twice the antisymmetric part, shifted to vanish at the origin. -/
def A (U : ℝ → ℝ) (H t : ℝ) := U t - U (H-t) + (U H - U 0)

theorem reflect (U : ℝ → ℝ) (H t : ℝ) :
    A U H (H-t) = A U H H - A U H t := by
  simp only [A, sub_sub_cancel, sub_self]
  ring

theorem residual (U : ℝ → ℝ) (H x y b : ℝ) (h : x+y+b = H) :
    J U x b + J U y b - J U (H-b) b = A U H (x+y) - (A U H x + A U H y) := by
  subst H
  unfold J pair A
  ring_nf

theorem binary_iff : Two U H δ ↔ ∀ x y, 0 ≤ x → 0 ≤ y → x+y ≤ H →
    |A U H x + A U H y - A U H (x+y)| ≤ δ := by
  constructor
  · intro two x y hx hy hi
    have e : x+y+(H-(x+y)) = H := by ring
    have t := two _ _ _ (sub_nonneg.mpr hi) hx hy e
    rwa [residual U H _ _ _ e,abs_sub_comm] at t
  · intro g b x y hb hx hy ht
    rw [residual U H _ _ _ ht,abs_sub_comm]
    exact g x y hx hy (by linarith)

theorem complementary_test (two : Two U H δ) : test (A U H) H δ := by
  intro x hx
  obtain ⟨lo,hi⟩ := hx
  have g := binary_iff.mp two
  rcases le_total (x+x) H with h|h
  · refine ⟨0,x+x,Or.inl rfl,⟨by linarith,h⟩,by ring,?_⟩
    rw [show A U H 0 = 0 by unfold A; ring_nf, zero_add]
    exact g x x lo lo h
  · refine ⟨H,x+x-H,Or.inr rfl,⟨by linarith,by linarith⟩,by ring,?_⟩
    have v := g (H-x) (H-x) (by linarith) (by linarith) (by linarith)
    rw [show H-x+(H-x) = H-(x+x-H) by ring,reflect,reflect] at v
    rw [← abs_neg, show -(A U H x + A U H x - (A U H H + A U H (x+x-H))) =
      A U H H - A U H x + (A U H H - A U H x) - (A U H H - A U H (x+x-H)) by ring]
    exact v

theorem asymmetry (U : ℝ → ℝ) {H : ℝ} (h : 0 < H) (t : ℝ) :
    err (A U H) H t = err U H t - err U H (H-t) := by
  simp only [err, ResponseLaw.slope, A, sub_self, sub_zero]
  field_simp
  ring

theorem bound (h : 0 < H) (hδ : 0 ≤ δ)
    (hu : ∀ t, inside H t → |U t| ≤ M) (two : Two U H δ)
    {t : ℝ} (ht : inside H t) :
    |err U H t - err U H (H-t)| ≤ δ := by
  have b : ∀ x, inside H x → |A U H x| ≤ 4*M := by
    intro x hx
    have v := abs_le.mp (hu x hx)
    have w := abs_le.mp (hu (H-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩)
    have y := abs_le.mp (hu 0 ⟨le_rfl,h.le⟩)
    have z := abs_le.mp (hu H ⟨h.le,le_rfl⟩)
    unfold A
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← asymmetry U h]
  exact ResponseLaw.stability h hδ b (complementary_test two) ht

theorem classification (h : 0 < H) (hu : ∀ t, inside H t → |U t| ≤ M) :
    Two U H 0 ↔ ∀ t, inside H t → err U H t = err U H (H-t) := by
  constructor
  · intro two t ht
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (bound h le_rfl hu two ht))
  · intro sym
    have eq (t) (ht : inside H t) : A U H t = ResponseLaw.slope (A U H) H * t := by
      have z := asymmetry U h t
      rw [sym t ht, sub_self] at z
      unfold err at z
      rw [show A U H 0 = 0 by unfold A; ring_nf,sub_zero] at z
      exact sub_eq_zero.mp z
    apply binary_iff.mpr
    intro x y hx hy hi
    rw [eq x ⟨hx,by linarith⟩,eq y ⟨hy,by linarith⟩,eq _ ⟨add_nonneg hx hy,hi⟩,mul_add]
    simp

/-- A symmetric perturbation survives every two-block comparison,
including all possible probe loads at the chosen total. -/
def V (t : ℝ) := t - t^2/4 + t^2*(1-t)^2/16
def rate (t : ℝ) := 1 - 3*t/8 - 3*t^2/8 + t^3/4

theorem calibrated : Calibration V rate 1 := by
  refine ⟨zero_lt_one, ?_, ?_⟩
  · intro t h
    obtain ⟨lo,hi⟩ := h
    unfold rate
    nlinarith [pow_nonneg lo 3]
  · intro t _
    have d := hasDerivAt_id' t
    have e := (d.fun_pow 2).fun_mul ((d.const_sub 1).fun_pow 2)
    convert (d.fun_sub ((d.fun_pow 2).div_const 4)).fun_add (e.div_const 16) using 1
    · rfl
    unfold rate
    ring

theorem contrast (q a b : ℝ) :
    pair V q a b - pair V 0 a b = 3*q*a*b*(q+a+b-1)/4 := by
  unfold pair V
  ring

theorem passes : Two V 1 0 := by
  intro b x y _ _ _ ht
  have e := contrast x y b
  rw [defect, ht, sub_self, mul_zero, zero_div, sub_eq_zero] at e
  rw [show 1-b=x+y by linarith, e]
  simp

theorem misses :
    pair V (1/4) (1/4) (1/4) - pair V 0 (1/4) (1/4) = -3/1024 ∧ ¬ Three V 1 0 := by
  have h : pair V (1/4) (1/4) (1/4) - pair V 0 (1/4) (1/4) = -3/1024 := by
    rw [contrast]
    norm_num
  refine ⟨h, fun three => ?_⟩
  rw [three_iff.mp three _ _ _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)] at h
  norm_num at h

end BinaryWindow
