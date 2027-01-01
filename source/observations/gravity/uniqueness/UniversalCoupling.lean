import Mathlib.Tactic

/-!
For a fixed geometry take K i j to be a pair coefficient normalized by both
inertial masses. In a Newtonian test this can be r² |Fᵢⱼ| / (mᵢ mⱼ).
K i i means two separated specimens of type i. No singular self-force is used.
The assumptions concern these readings, not all interactions in a field theory.
-/

noncomputable section
namespace UniversalCoupling
variable {I : Type*}

/-- The interaction of two material substitutions at fixed geometry. -/
def C (K : I → I → ℝ) (a i j : I) := K i j - K i a - K a j + K a a

/-- Two specific sign tests on contrasts. Positive semidefiniteness on
zero-sum loads is sufficient, but full positivity is not required.
The directions are (eᵢ−eₐ) ± (eⱼ−eₐ). -/
structure Checks (K : I → I → ℝ) (a : I) : Prop where
  reciprocal : ∀ i j, K i j = K j i
  plus : ∀ i j, 0 ≤ C K a i i + C K a j j + 2 * C K a i j
  minus : ∀ i j, 0 ≤ C K a i i + C K a j j - 2 * C K a i j

/-- Universal response to each source and reciprocity already force a single
coefficient. Comparing all probes against only one source is weaker. -/
theorem all_sources {K : I → I → ℝ} (a : I)
    (sym : ∀ i j, K i j = K j i) (fall : ∀ i j s, K i s = K j s)
    (i j : I) : K i j = K a a :=
  (fall i a j).trans ((sym a j).trans (fall j a a))

/-- Only one-sided calibration bounds are needed. Errors are in K units.
The reference is the actual K a a, not the output of a noisy instrument. -/
theorem envelope {K : I → I → ℝ} {a : I} (h : Checks K a)
    {d e : ℝ} (diag : ∀ i, K i i ≤ K a a + d)
    (anchor : ∀ i, K a a - e ≤ K i a) (i j : I) :
    K a a - d - 4 * e ≤ K i j ∧ K i j ≤ K a a + d := by
  have hp := h.plus i j
  have hm := h.minus i j
  unfold C at hp hm
  constructor
  · linarith only [hp, h.reciprocal a i, h.reciprocal a j, diag i, diag j, anchor i, anchor j]
  · linarith only [hm, h.reciprocal a i, h.reciprocal a j, diag i, diag j]

theorem universal_iff {K : I → I → ℝ} {a : I} (h : Checks K a) :
    (∀ i j, K i j = K a a) ↔
    (∀ i, K i i ≤ K a a) ∧ (∀ i, K a a ≤ K i a) := by
  constructor
  · intro H
    exact ⟨fun i => (H i i).le, fun i => (H i a).ge⟩
  · rintro ⟨hd, ha⟩ i j
    obtain ⟨lo, hi⟩ := envelope h (d:=0) (e:=0)
      (by simpa using hd) (by simpa using ha) i j
    exact le_antisymm (by simpa using hi) (by simpa using lo)

/-- Baseline, additive offsets and a single exchange channel. -/
def channel (G b : ℝ) (u q : I → ℝ) (i j : I) :=
  G + u i + u j + b * q i * q j

theorem channel_checks {G b : ℝ} (hb : 0 ≤ b) (u q : I → ℝ) (a : I) :
    Checks (channel G b u q) a := by
  constructor
  · intro i j
    unfold channel
    ring
  · intro i j
    unfold C channel
    convert mul_nonneg hb (sq_nonneg (q i + q j - 2 * q a)) using 1
    ring
  · intro i j
    unfold C channel
    convert mul_nonneg hb (sq_nonneg (q i - q j)) using 1
    ring

/-- All positive constant matrices satisfy the test, with no numerical selection.
The algebra also holds without the physical positivity requirement. -/
theorem free_scale (a : I) (G : ℝ) : Checks (fun _ _ : I => G) a := by
  constructor
  · intro i j
    rfl
  · intro i j
    unfold C
    linarith
  · intro i j
    unfold C
    linarith

inductive Sample where | ref | first | second
open Sample

def charge : Sample → ℝ | ref => 0 | first => 1 | second => -1
def offset (e : ℝ) : Sample → ℝ | ref => 0 | first => -e | second => -e

/-- The lower bound is attained even when all pair coefficients are positive.
Only the two specified contrast tests, not full matrix positivity, are asserted. -/
theorem sharp {G d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (hg : d + 4*e < G) :
    ∃ K : Sample → Sample → ℝ, Checks K ref ∧ K ref ref = G ∧
      (∀ i j, 0 < K i j) ∧ (∀ i, K i i ≤ G + d) ∧ (∀ i, G - e ≤ K i ref) ∧
      K first second = G - d - 4*e ∧ K first first = G + d := by
  let K := channel G (d + 2*e) (offset e) charge
  have h : Checks K ref := channel_checks (by linarith) _ _ _
  have g : K ref ref = G := by simp [K, channel, charge, offset]
  have diag : ∀ i, K i i ≤ G + d := by
    intro i
    cases i <;> simp only [K, channel, charge, offset] <;> linarith
  have anchor : ∀ i, G - e ≤ K i ref := by
    intro i
    cases i <;> simp only [K, channel, charge, offset] <;> linarith
  refine ⟨K, h, g, ?_, diag, anchor, ?_, ?_⟩
  · intro i j
    have low := (envelope h (d:=d) (e:=e)
      (by rw [g]; exact diag) (by rw [g]; exact anchor) i j).1
    linarith
  · simp only [K, channel, charge, offset]
    ring
  · simp only [K, channel, charge, offset]
    ring

/-- Hidden charge with a neutral reference. A second source distinguishes
the two probes. The signed Eötvös ratio for that source is 2 b / G. -/
theorem neutral_source {G b : ℝ} (hb : 0 < b) (hg : b < G) :
    let K := channel G b (fun _ => 0) charge
    Checks K ref ∧ (∀ i j, 0 < K i j) ∧ (∀ i, K i ref = G) ∧
    K second first < K first first ∧
    2 * (K first first - K second first) / (K first first + K second first) =
      2 * b / G := by
  dsimp only
  refine ⟨channel_checks hb.le _ _ _, ?_, ?_, ?_, ?_⟩
  · intro i j
    cases i <;> cases j <;> simp only [channel, charge] <;> linarith
  · intro i
    simp [channel, charge]
  · simp only [channel, charge]
    linarith
  · have g : G ≠ 0 := (hb.trans hg).ne'
    simp only [channel, charge]
    have h : G + 0 + 0 + b*1*1 + (G + 0 + 0 + b*(-1)*1) = 2*G := by ring
    rw [h]
    field_simp
    ring

/-- Reciprocity and entrywise attraction cannot replace the sign tests.
A nonzero interaction between the two non-reference materials evades both
the reference-source and the same-material readings. -/
def cross (G b : ℝ) : Sample → Sample → ℝ
  | first, second | second, first => G + b
  | _, _ => G

theorem without_sign {G b : ℝ} (hg : 0 < G) (hb : 0 < b) :
    let K := cross G b
    (∀ i j, K i j = K j i) ∧ (∀ i j, 0 < K i j) ∧
    (∀ i, K i ref = G) ∧ (∀ i, K i i = G) ∧
    K first second ≠ G ∧ ¬ Checks K ref := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    cases i <;> cases j <;> rfl
  · intro i j
    cases i <;> cases j <;> simp only [cross] <;> linarith
  · intro i
    cases i <;> rfl
  · intro i
    cases i <;> rfl
  · simp [cross, hb.ne']
  · intro h
    have k := h.minus first second
    simp [C, cross] at k
    linarith

#print axioms all_sources
#print axioms envelope
#print axioms universal_iff
#print axioms channel_checks
#print axioms free_scale
#print axioms sharp
#print axioms neutral_source
#print axioms without_sign
end UniversalCoupling
