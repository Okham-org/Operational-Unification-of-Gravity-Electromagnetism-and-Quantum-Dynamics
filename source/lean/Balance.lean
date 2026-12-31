import Contrast
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Conservation from semibounded scalar contrasts

The comparison map δ may have an arbitrary codomain. A pair can be
reproduced around a prescribed centre if its label can be realised by two
successive equal labels there. There is no metric or dynamics on X.

Semiboundedness and this property force an invariant scalar contrast to
vanish. The converse is immediate, so applying the criterion to a proposed
physical total still requires independent grounds for that choice and its
comparison law.
-/

namespace BalanceStudy

open Relational

variable {X D : Type*} {δ : X → X → D} {f : X → ℝ} {ε : ℝ}

/-- The pair may be reproduced around any centre, with matching half-steps. -/
def Recenter (δ : X → X → D) (x y : X) : Prop :=
  ∀ t : X, ∃ a b : X, δ a b = δ x y ∧ δ a t = δ t b

/-- Exchanging the pairs gives the reverse inequality as well. -/
def Defect (δ : X → X → D) (f : X → ℝ) (ε : ℝ) : Prop :=
  ∀ x y z w : X, δ x y = δ z w → |f x - f y| ≤ |f z - f w| + ε

/-- Near the infimum, both neighbours are nearly above the centre.
The two half-step contrasts therefore bound the gap between the neighbours.
Reproducing the original pair costs at most one further defect. -/
theorem contrast_bound (lower : BddBelow (Set.range f)) (h : Defect δ f ε)
    {x y : X} (move : Recenter δ x y) : |f x - f y| ≤ 2 * ε := by
  by_contra! hbig
  let η := (|f x - f y| - 2 * ε) / 4
  have pos : 0 < η := by unfold η; linarith
  have ne : (Set.range f).Nonempty := ⟨f x, Set.mem_range_self x⟩
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := exists_lt_of_csInf_lt ne (lt_add_of_pos_right _ pos)
  have near (u : X) : |f u - f t| ≤ f u - f t + 2 * η := by
    have hu := csInf_le lower (Set.mem_range_self u)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨a, b, whole, half⟩ := move t
  have ab := h a t t b half
  have ba := h t b a t half.symm
  rw [abs_sub_comm (f t) (f b)] at ab ba
  have small : |f a - f b| ≤ ε + 2 * η := by
    apply abs_le.mpr
    constructor
    · linarith only [ba, near a, le_abs_self (f b - f t)]
    · linarith only [ab, near b, le_abs_self (f a - f t)]
  unfold η at small
  linarith only [hbig, small, h x y a b whole.symm]

theorem equal_of_recenter (lower : BddBelow (Set.range f)) (h : Magnitude δ f)
    {x y : X} (move : Recenter δ x y) : f x = f y := by
  have exactLaw : Defect δ f 0 := by
    intro a b c d eq
    rw [h a b c d eq, add_zero]
  have bound := contrast_bound lower exactLaw move
  rw [mul_zero, abs_nonpos_iff, sub_eq_zero] at bound
  exact bound

/-- The extra hypotheses make the exact comparison law equivalent to
constancy for this reading. They do not select a preferred reading. -/
theorem invariant_iff_constant (lower : BddBelow (Set.range f))
    (move : ∀ x y, Recenter δ x y) :
    Magnitude δ f ↔ ∀ x y, f x = f y := by
  constructor
  · exact fun h x y => equal_of_recenter lower h (move x y)
  · intro h x y z w _
    rw [h x y, h z w, sub_self, sub_self]

/-- Every double displacement is invisible to a semibounded exact reading. -/
theorem double_step {G : Type*} [AddCommGroup G] {g : G → ℝ}
    (lower : BddBelow (Set.range g)) (h : Magnitude (fun x y : G => x - y) g)
    {x y d : G} (hd : x - y = d + d) : g x = g y := by
  apply equal_of_recenter lower h
  intro t
  refine ⟨t + d, t - d, ?_, ?_⟩
  · change t + d - (t - d) = x - y
    rw [hd]
    abel
  · change t + d - t = t - (t - d)
    abel

theorem real_recenter (x y : ℝ) : Recenter (fun a b : ℝ => a - b) x y := by
  intro t
  refine ⟨t + (x - y)/2, t - (x - y)/2, ?_, ?_⟩ <;> ring

/-- A complete real trajectory suffices. No global bound across orbits,
regularity of the reading, or equation of motion is required. -/
theorem complete_orbit (s : ℝ → X) (E : X → ℝ)
    (lower : BddBelow (Set.range (E ∘ s))) :
    Magnitude (fun a b : ℝ => a - b) (E ∘ s) ↔ ∀ a b, E (s a) = E (s b) :=
  invariant_iff_constant lower real_recenter

/-- For nonnegative components the lower bound is automatic. This criterion
does not impose stationarity on the changes of either component separately. -/
theorem exchange_iff (S O : ℝ → ℝ) (s : ∀ t, 0 ≤ S t) (o : ∀ t, 0 ≤ O t) :
    Magnitude (fun a b : ℝ => a - b) (fun t => S t + O t) ↔
      ∀ a b, S b - S a = -(O b - O a) := by
  have lower : BddBelow (Set.range (fun t => S t + O t)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact add_nonneg (s t) (o t)
  rw [invariant_iff_constant lower real_recenter]
  constructor <;> intro h a b <;> linarith only [h a b]

/-- The factor two cannot be improved for arbitrary comparison maps with
recentering. On the cycle of order three all nonzero shifts have contrasts
one and two. This example does not address optimality on the real line. -/
theorem sharp_cycle :
    ∃ g : Fin 3 → ℝ, BddBelow (Set.range g) ∧
      (∀ x y, Recenter (fun a b : Fin 3 => a - b) x y) ∧
      Defect (fun a b : Fin 3 => a - b) g 1 ∧ |g 2 - g 0| = 2 := by
  refine ⟨fun i => i.val, ?_, ?_, ?_, ?_⟩
  · refine ⟨0, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact Nat.cast_nonneg _
  · unfold Recenter
    decide
  · have h : ∀ x y z w : Fin 3, x-y=z-w →
        |(x.val:ℤ) - y.val| ≤ |(z.val:ℤ) - w.val| + 1 := by decide
    intro x y z w e
    change |(x.val:ℝ) - y.val| ≤ |(z.val:ℝ) - w.val| + 1
    exact_mod_cast h x y z w e
  · norm_num

/-- An unbounded reading can drift on the full real line. -/
theorem drift :
    ∃ g : ℝ → ℝ, Magnitude (fun a b : ℝ => a - b) g ∧ g 0 ≠ g 1 :=
  ⟨id, signed_magnitude (fun _ _ _ _ e => e), zero_ne_one⟩

/-- A lower bound and all forward translations are insufficient on a ray. -/
theorem ray :
    ∃ g : Set.Ici (0:ℝ) → ℝ, BddBelow (Set.range g) ∧
      Magnitude (fun a b : Set.Ici (0:ℝ) => a.val - b.val) g ∧
      ∃ x y, g x ≠ g y := by
  refine ⟨Subtype.val, ⟨0, ?_⟩, signed_magnitude (fun _ _ _ _ e => e),
    ⟨0, (le_rfl : (0:ℝ) ≤ 0)⟩, ⟨1, (zero_le_one : (0:ℝ) ≤ 1)⟩, zero_ne_one⟩
  rintro _ ⟨i, rfl⟩
  exact i.property

/-- Real translations preserve all separations. The squared coordinate,
a nonnegative scalar on the same state space, still changes. -/
theorem geometry_alone :
    (∀ a b t : ℝ, |(t + a) - (t + b)| = |a - b|) ∧
    (∀ x : ℝ, 0 ≤ x^2) ∧ ¬ Magnitude (fun a b : ℝ => a - b) (fun x => x^2) := by
  refine ⟨fun a b t => by rw [add_sub_add_left_eq_sub], fun x => sq_nonneg x, ?_⟩
  intro h
  have eq := h 2 1 1 0 (by norm_num)
  norm_num at eq

section Changes

variable {T : X → X}

/-- The label of a step itself gives an invariant whenever the dynamics
preserves the comparison. No real reading is needed for this statement. -/
theorem step_label (preserve : ∀ a b, δ (T a) (T b) = δ a b) (x : X) :
    δ (T (T x)) (T x) = δ (T x) x := preserve (T x) x

/-- The measured size of a single update. Its units are those of f. -/
noncomputable def jump (T : X → X) (f : X → ℝ) (x : X) : ℝ := |f (T x) - f x|

theorem jump_conserved (h : Magnitude δ f)
    (preserve : ∀ a b, δ (T a) (T b) = δ a b) (x : X) :
    jump T f (T x) = jump T f x :=
  h _ _ _ _ (step_label preserve x)

theorem jump_positive (T : X → X) (f : X → ℝ) (x : X) :
    0 < jump T f x ↔ f (T x) ≠ f x := by
  rw [jump, abs_pos, sub_ne_zero]

/-- The positive and negative parts split the jump without assigning a
physical interpretation to either part. At most one part is nonzero. -/
theorem jump_split (T : X → X) (f : X → ℝ) (x : X) :
    let p := max (f (T x) - f x) 0
    let n := max (f x - f (T x)) 0
    0 ≤ p ∧ 0 ≤ n ∧ p + n = jump T f x ∧ p * n = 0 := by
  dsimp only [jump]
  refine ⟨le_max_right _ _, le_max_right _ _, ?_⟩
  rcases le_total (f x) (f (T x)) with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
      abs_of_nonneg (sub_nonneg.mpr h), add_zero, mul_zero]
    exact ⟨rfl, rfl⟩
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h), neg_sub, zero_add, zero_mul]
    exact ⟨rfl, rfl⟩

end Changes

section QuarterTurn

/-! A calibrated planar example. Choose the comparison independently as a
quarter of squared Euclidean separation. Its one-step label for a quarter
turn yields the quadratic oscillator total. This calibration and dynamics
are choices. The two components need not be invariant separately. -/

noncomputable def turn (x : ℝ × ℝ) : ℝ × ℝ := (x.2, -x.1)
noncomputable def separation (x y : ℝ × ℝ) : ℝ :=
  ((x.1 - y.1)^2 + (x.2 - y.2)^2) / 4

theorem turn_preserves (x y : ℝ × ℝ) :
    separation (turn x) (turn y) = separation x y := by
  dsimp only [separation, turn]
  ring

theorem turn_label (x : ℝ × ℝ) :
    separation (turn x) x = x.1^2 / 2 + x.2^2 / 2 := by
  dsimp only [separation, turn]
  ring

theorem turn_total (x : ℝ × ℝ) :
    (turn x).1^2 / 2 + (turn x).2^2 / 2 = x.1^2 / 2 + x.2^2 / 2 := by
  rw [← turn_label, ← turn_label]
  exact step_label turn_preserves x

theorem turn_exchange :
    ∃ x : ℝ × ℝ, 0 < separation (turn x) x ∧
      (turn x).1^2 / 2 = x.2^2 / 2 ∧ (turn x).2^2 / 2 = x.1^2 / 2 ∧
      (turn x).1^2 / 2 ≠ x.1^2 / 2 := by
  refine ⟨(1,2), ?_⟩
  norm_num [turn, separation]

end QuarterTurn

end BalanceStudy
