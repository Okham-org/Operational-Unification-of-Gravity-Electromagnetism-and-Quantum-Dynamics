import Contrast
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.LinearCombination

/-!
# Absolute and signed displacement laws on the circle

The full classification on S¹ differs from the one on S². The extra
solutions are antipodally even readings. They disappear if a single
antipodal pair gives distinct readings.
-/

namespace CircleStudy
noncomputable section

open Relational

abbrev CircleState := {p : ℝ × ℝ // p.1 ^ 2 + p.2 ^ 2 = 1}

def displacement (p q : CircleState) := p.val - q.val

def opposite (p : CircleState) : CircleState :=
  ⟨-p.val, by simpa using p.property⟩

def EvenReading (r : CircleState → ℝ) : Prop :=
  ∀ p : CircleState, r p = r (opposite p)

def FixedSum (r : CircleState → ℝ) : Prop :=
  ∃ k : ℝ, ∀ p : CircleState, r p + r (opposite p) = k

/-- Two planar vectors of equal length orthogonal to the same nonzero
vector coincide up to sign. -/
private theorem parallel {x y a b c d : ℝ} (hn : x ≠ 0 ∨ y ≠ 0)
    (hp : a*x + b*y = 0) (hq : c*x + d*y = 0) (he : a^2 + b^2 = c^2 + d^2) :
    (a = c ∧ b = d) ∨ (a = -c ∧ b = -d) := by
  have det : a*d - b*c = 0 := by
    rcases hn with hx | hy
    · apply mul_left_cancel₀ hx
      linear_combination d*hp - b*hq
    · apply mul_left_cancel₀ hy
      linear_combination a*hq - c*hp
  have sq : (a*c + b*d)^2 = (a^2 + b^2)^2 := by
    linear_combination -(a*d-b*c)*det - (a^2+b^2)*he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h | h
  · left
    constructor <;> nlinarith only [h, he, sq_nonneg (a-c), sq_nonneg (b-d)]
  · right
    constructor <;> nlinarith only [h, he, sq_nonneg (a+c), sq_nonneg (b+d)]

/-- A nonzero displacement on S¹ can only be repeated by reversing
the antipodal pair. -/
private theorem repeated {p q u v : CircleState} (e : displacement p q = displacement u v)
    (hn : p ≠ q) : (p = u ∧ q = v) ∨ (p = opposite v ∧ q = opposite u) := by
  have ex : p.val.1 - q.val.1 = u.val.1 - v.val.1 := congrArg Prod.fst e
  have ey : p.val.2 - q.val.2 = u.val.2 - v.val.2 := congrArg Prod.snd e
  have hp : (p.val.1 + q.val.1) * (p.val.1 - q.val.1) +
      (p.val.2 + q.val.2) * (p.val.2 - q.val.2) = 0 := by
    linarith only [p.property, q.property]
  have hq : (u.val.1 + v.val.1) * (p.val.1 - q.val.1) +
      (u.val.2 + v.val.2) * (p.val.2 - q.val.2) = 0 := by
    rw [ex, ey]
    linarith only [u.property, v.property]
  have he : (p.val.1 + q.val.1)^2 + (p.val.2 + q.val.2)^2 =
      (u.val.1 + v.val.1)^2 + (u.val.2 + v.val.2)^2 := by
    linarith only [p.property, q.property, u.property, v.property,
      congrArg (fun t : ℝ => t^2) ex, congrArg (fun t : ℝ => t^2) ey]
  have hne : p.val.1 - q.val.1 ≠ 0 ∨ p.val.2 - q.val.2 ≠ 0 := by
    by_cases h : p.val.1 - q.val.1 = 0
    · exact Or.inr fun h' => hn (Subtype.ext (Prod.ext (sub_eq_zero.mp h) (sub_eq_zero.mp h')))
    · exact Or.inl h
  rcases parallel hne hp hq he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · left
    constructor <;> apply Subtype.ext <;> apply Prod.ext <;> linarith only [ex, ey, h₁, h₂]
  · right
    constructor <;> apply Subtype.ext <;> apply Prod.ext <;> simp [opposite] <;>
      linarith only [ex, ey, h₁, h₂]

private theorem reversed (p q : CircleState) :
    displacement p q = displacement (opposite q) (opposite p) := by
  simp [displacement, opposite, sub_eq_add_neg, add_comm]

private theorem collapsed {p q u v : CircleState} (e : displacement p q = displacement u v)
    (he : p = q) : u = v := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  rw [← show p.val - q.val = u.val - v.val from e, he, sub_self]

theorem signed_iff_sum (r : CircleState → ℝ) :
    Signed displacement r ↔ FixedSum r := by
  constructor
  · intro h
    let N : CircleState := ⟨(1,0), by norm_num⟩
    refine ⟨r N + r (opposite N), fun p => ?_⟩
    linarith only [h N p _ _ (reversed N p)]
  · rintro ⟨k, hk⟩ p q u v e
    by_cases hn : p = q
    · rw [hn, collapsed e hn, sub_self, sub_self]
    rcases repeated e hn with ⟨rfl, rfl⟩ | ⟨hp, hq⟩
    · rfl
    · rw [hp, hq]
      linarith only [hk u, hk v]

/-- A single antipodal contrast excludes the even ambiguity.
No bounds or regularity of the reading are required. -/
theorem signed_of_contrast {r : CircleState → ℝ} (h : Magnitude displacement r)
    {p : CircleState} (hn : r p ≠ r (opposite p)) : Signed displacement r := by
  rw [signed_iff_sum]
  refine ⟨r p + r (opposite p), fun q => ?_⟩
  have h₁ := h p q _ _ (reversed p q)
  have h₂ := h p (opposite q) q (opposite p) (by
    simp [displacement, opposite, add_comm])
  rcases abs_eq_abs.mp h₁ with e | e
  · linarith only [e]
  rcases abs_eq_abs.mp h₂ with e' | e'
  · linarith only [e']
  exact False.elim (hn (by linarith only [e, e']))

/-- The extra solutions of the unsigned law on the circle are precisely
the nonconstant even readings. -/
theorem magnitude_iff_signed_or_even (r : CircleState → ℝ) :
    Magnitude displacement r ↔ Signed displacement r ∨ EvenReading r := by
  constructor
  · intro h
    by_cases hev : EvenReading r
    · exact Or.inr hev
    unfold EvenReading at hev
    push Not at hev
    obtain ⟨p, hp⟩ := hev
    exact Or.inl (signed_of_contrast h hp)
  · rintro (hs | hev)
    · exact signed_magnitude hs
    intro p q u v e
    by_cases hn : p = q
    · rw [hn, collapsed e hn, sub_self, sub_self]
    rcases repeated e hn with ⟨rfl, rfl⟩ | ⟨hp, hq⟩
    · rfl
    · rw [hp, hq, ← hev v, ← hev u, abs_sub_comm]

def squareReading (p : CircleState) := p.val.1 ^ 2

/-- Boundedness alone does not break the antipodal ambiguity. -/
theorem circle_counterexample :
    Magnitude displacement squareReading ∧ ¬ Signed displacement squareReading ∧
      ∀ p : CircleState, 0 ≤ squareReading p ∧ squareReading p ≤ 1 := by
  refine ⟨(magnitude_iff_signed_or_even _).mpr (Or.inr ?_), ?_, ?_⟩
  · intro p
    simp [squareReading, opposite]
  · intro h
    let p : CircleState := ⟨(1,0), by norm_num⟩
    let q : CircleState := ⟨(0,1), by norm_num⟩
    have bad := h p q _ _ (reversed p q)
    norm_num [squareReading, p, q, opposite] at bad
  · intro p
    exact ⟨sq_nonneg _, by unfold squareReading; linarith only [p.property, sq_nonneg p.val.2]⟩

def cubicReading (p : CircleState) := (1 + p.val.1^3) / 2

/-- After antipodal calibration the signed law still falls short of
affinity on the circle. An explicit cubic obeys all three conditions. -/
theorem calibrated_counterexample :
    Magnitude displacement cubicReading ∧ Signed displacement cubicReading ∧
    (∀ p : CircleState, 0 ≤ cubicReading p ∧ cubicReading p ≤ 1) ∧
    cubicReading ⟨(1,0), by norm_num⟩ = 1 ∧
    cubicReading ⟨(-1,0), by norm_num⟩ = 0 ∧
    ¬ ∃ a b c : ℝ, ∀ p : CircleState, cubicReading p = a + b*p.val.1 + c*p.val.2 := by
  have hs : Signed displacement cubicReading := by
    apply (signed_iff_sum _).mpr
    refine ⟨1, ?_⟩
    intro p
    simp [cubicReading, opposite]
    ring
  refine ⟨signed_magnitude hs, hs, ?_, by norm_num [cubicReading],
    by norm_num [cubicReading], ?_⟩
  · intro p
    have hu : p.val.1^2 ≤ 1 := by linarith only [p.property, sq_nonneg p.val.2]
    have hlo : 0 ≤ 1 + p.val.1 := by nlinarith
    have hhi : 0 ≤ 1 - p.val.1 := by nlinarith
    have h₁ : 0 ≤ 1 - p.val.1 + p.val.1^2 := by nlinarith [sq_nonneg (p.val.1 - 1/2)]
    have h₂ : 0 ≤ 1 + p.val.1 + p.val.1^2 := by nlinarith [sq_nonneg (p.val.1 + 1/2)]
    unfold cubicReading
    constructor
    · linarith only [mul_nonneg hlo h₁]
    · linarith only [mul_nonneg hhi h₂]
  · rintro ⟨a, b, c, h⟩
    have hp := h ⟨(1,0), by norm_num⟩
    have hq := h ⟨(-1,0), by norm_num⟩
    have hu := h ⟨(0,1), by norm_num⟩
    have hv := h ⟨(3/5,4/5), by norm_num⟩
    norm_num [cubicReading] at hp hq hu hv
    linarith

end
end CircleStudy
