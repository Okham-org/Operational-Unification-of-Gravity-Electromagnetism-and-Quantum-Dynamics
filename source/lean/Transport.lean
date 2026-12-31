import Protocol
import Mathlib.Tactic.LinearCombination

/-!
# Transport of equality between measured intervals

A comparison at two sites reports just whether two absolute differences
agree. This relation must persist under a common change of site, with
each trial pair independently replaced by another of the same label.
The test uses neither a logarithm nor a ratio. Individual absolute
differences may change when the site changes.
-/

namespace TransportStudy
noncomputable section
open Relational ClockStudy JointStudy ProtocolStudy

variable {X D : Type*} {δ : X → X → D} {W : ℝ → X → ℝ} {a : ℝ → X}

/-- Two sites may coincide. The shift and the common contrast may be zero. -/
def Matches (δ : X → X → D) (W : ℝ → X → ℝ) : Prop :=
  ∀ i j x y z w, |W i x - W i y| = |W j z - W j w| →
    ∀ d x' y' z' w', δ x y = δ x' y' → δ z w = δ z' w' →
      |W (i+d) x' - W (i+d) y'| = |W (j+d) z' - W (j+d) w'|

def reading (W : ℝ → X → ℝ) (a : ℝ → X) (i t : ℝ) := W i (a t) - W i (a 0)
def rate (W : ℝ → X → ℝ) (a : ℝ → X) (i : ℝ) := reading W a i 1

/-- The reference trajectory is repeatable. Its orientation and units
are fixed independently. Upper bounds are only local. -/
structure Reference (δ : X → X → D) (W : ℝ → X → ℝ) (a : ℝ → X) : Prop where
  repeatable : ∀ t s u v : ℝ, t - s = u - v → δ (a t) (a s) = δ (a u) (a v)
  forward : ∀ i, 0 < rate W a i
  unit : rate W a 0 = 1
  timeBound : ∀ i, LocalCeiling (reading W a i)
  siteBound : LocalCeiling (rate W a)

theorem at_site (law : Matches δ W) (i : ℝ) : Magnitude δ (W i) := by
  intro x y z w eq
  simpa only [add_zero] using law i i x y x y rfl 0 x y z w rfl eq

theorem linear_reading (law : Matches δ W) (c : Reference δ W a) (i t : ℝ) :
    reading W a i t = rate W a i * t := by
  apply slope _ (c.timeBound i) (sub_self _)
  intro x y z w e
  unfold reading
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
  exact at_site law i _ _ _ _ (c.repeatable x y z w e)

/-- At the origin every reading can be matched exactly by a point of
the reference trajectory. Equality with this point survives transport.
The chosen positive direction of the reference fixes the sign. -/
theorem transport (law : Matches δ W) (c : Reference δ W a) (i : ℝ) (x : X) :
    W i x - W i (a 0) = rate W a i * (W 0 x - W 0 (a 0)) := by
  let t := W 0 x - W 0 (a 0)
  have e := linear_reading law c 0 t
  rw [c.unit, one_mul] at e
  unfold reading at e
  have eq : W 0 x = W 0 (a t) := (sub_left_inj.mp e).symm
  have zero : |W 0 x - W 0 (a t)| = |W 0 x - W 0 x| := by rw [eq]
  have h := law 0 0 x (a t) x x zero i x (a t) x x rfl rfl
  rw [zero_add, sub_self, abs_zero, abs_eq_zero, sub_eq_zero] at h
  rw [h]
  exact linear_reading law c i t

/-- Moving a unit interval to the origin and moving both sites yields
the multiplication rule as a conclusion of the equality test. -/
theorem compose_rate (law : Matches δ W) (c : Reference δ W a) (i d : ℝ) :
    rate W a (i+d) = rate W a d * rate W a i := by
  let t := rate W a i
  have e : reading W a i 1 = reading W a 0 t := by
    rw [linear_reading law c 0 t, c.unit, one_mul]; rfl
  have h := law i 0 (a 1) (a 0) (a t) (a 0) (congrArg abs e)
    d (a 1) (a 0) (a t) (a 0) rfl rfl
  rw [zero_add] at h
  change |rate W a (i+d)| = |reading W a d t| at h
  rw [linear_reading law c, abs_of_pos (c.forward _),
    abs_of_pos (mul_pos (c.forward d) (c.forward i))] at h
  exact h

theorem exponential (law : Matches δ W) (c : Reference δ W a) :
    ∃ k : ℝ, ∀ i, rate W a i = Real.exp (k*i) := by
  apply rate_rigidity c.forward c.unit
  · apply (ratio_iff c.forward).mpr
    intro x y d
    rw [compose_rate law c x d, compose_rate law c y d,
      mul_div_cancel_right₀ _ (c.forward x).ne', mul_div_cancel_right₀ _ (c.forward y).ne']
  · obtain ⟨x, r, M, pos, b⟩ := c.siteBound
    refine ⟨x, r, Real.log M, pos, fun i h => ?_⟩
    exact Real.log_le_log (c.forward i) (b i h)

def Scaled (W : ℝ → X → ℝ) (o : X) (k : ℝ) : Prop :=
  ∀ i x, W i x - W i o = Real.exp (k*i) * (W 0 x - W 0 o)

theorem scaled_interval {o : X} {k : ℝ} (s : Scaled W o k) (i : ℝ) (x y : X) :
    |W i x - W i y| = Real.exp (k*i) * |W 0 x - W 0 y| := by
  have e : W i x - W i y = Real.exp (k*i) * (W 0 x - W 0 y) := by
    linarith only [s i x, s i y]
  rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]

theorem of_scaled {o : X} {k : ℝ} (inv : Magnitude δ (W 0)) (s : Scaled W o k) :
    Matches δ W := by
  intro i j x y z w same d x' y' z' w' e f
  rw [scaled_interval s i, scaled_interval s j] at same
  rw [scaled_interval s (i+d), scaled_interval s (j+d), ← inv _ _ _ _ e, ← inv _ _ _ _ f,
    mul_add, mul_add, Real.exp_add, Real.exp_add]
  linear_combination Real.exp (k*d) * same

theorem matches_iff (c : Reference δ W a) :
    Matches δ W ↔ Magnitude δ (W 0) ∧ ∃! k : ℝ, Scaled W (a 0) k := by
  constructor
  · intro law
    obtain ⟨k, hk⟩ := exponential law c
    refine ⟨at_site law 0, k, ?_, ?_⟩
    · intro i x
      rw [transport law c, hk]
    · intro l s
      have e := s 1 (a 1)
      change rate W a 1 = Real.exp (l*1) * rate W a 0 at e
      rw [hk 1, c.unit, mul_one, mul_one, mul_one, Real.exp_eq_exp] at e
      exact e.symm
  · rintro ⟨inv, k, h, _⟩
    exact of_scaled inv h

end
end TransportStudy
