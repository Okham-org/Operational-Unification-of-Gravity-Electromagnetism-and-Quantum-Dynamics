import TransportRates
import Modelos
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
Physical assumptions for a conditional energy argument about clock comparisons.

Each link transmits the same cycles over paired positive intervals. The given
clock factor relates the two intervals. A common positive constant converts
frequency to packet energy in local units. A complete return compares both
energies in the same base account. Only returns are steps of this account.
No algebraic reversal is counted as a physically available measurement.
-/

namespace EnergyLoops
open TransportRates DimensionModels

variable {I X : Type*} {E : I → I → ℝ → Prop} {a : Account X}
  {i j : I} {K p x y : ℝ}

/-- The duration at arrival is r times the emission duration d. -/
def Pulse (K r x y : ℝ) : Prop :=
  ∃ d f g : ℝ, 0 < d ∧ 0 < f ∧ 0 < g ∧ f * d = g * (r * d) ∧ x = K * f ∧ y = K * g

theorem pulse_balance (h : Pulse K p x y) : y * p = x := by
  obtain ⟨d, f, g, hd, _, _, cycles, rfl, rfl⟩ := h
  rw [← mul_assoc] at cycles
  rw [mul_assoc, ← mul_right_cancel₀ hd.ne' cycles]

/-- A packet carried along a finite sequence of measured directed links.
Intermediate energies match at each handoff, without extra work or losses. -/
inductive Trip (E : I → I → ℝ → Prop) (K : ℝ) : I → I → ℝ → ℝ → ℝ → Prop where
  | here (i : I) (x : ℝ) : Trip E K i i 1 x x
  | step {i j k : I} {p r x y z : ℝ} :
      Trip E K i j p x y → E j k r → Pulse K r y z → Trip E K i k (p * r) x z

theorem measured (t : Trip E K i j p x y) : Walk E i j p := by
  induction t with
  | here => exact Walk.here _
  | step _ e _ ih => exact Walk.step ih e

theorem trip_balance (t : Trip E K i j p x y) : y * p = x := by
  induction t with
  | here => exact mul_one _
  | step _ _ h ih => rw [← mul_assoc, mul_right_comm, pulse_balance h, ih]

/-- Each n refers to the same packet after n complete returns. The observer
share registers its full energy on return, in the fixed base units. -/
def Repeatable (E : I → I → ℝ → Prop) (K : ℝ) (a : Account X) (b : I) (p : ℝ) : Prop :=
  ∃ s : ℕ → X, 0 < a.observer (s 0) ∧
    ∀ n, a.step (s n) (s (n+1)) ∧ Trip E K b b p (a.observer (s n)) (a.observer (s (n+1)))

theorem repeated_bound (laws : Laws a) (hp : 0 < p) (run : Repeatable E K a i p) :
    ∃ B : ℝ, ∀ n : ℕ, (p⁻¹)^n ≤ B := by
  obtain ⟨s, start, step⟩ := run
  have fixed (n : ℕ) : a.energy (s n) = a.energy (s 0) := by
    induction n with
    | zero => rfl
    | succ n ih => exact (laws.conservation _ _ (step n).1).symm.trans ih
  have packet (n : ℕ) : a.observer (s n) = (p⁻¹)^n * a.observer (s 0) := by
    induction n with
    | zero => rw [pow_zero, one_mul]
    | succ n ih =>
      have next := (eq_div_iff hp.ne').mpr (trip_balance (step n).2)
      rw [next, ih, div_eq_mul_inv, pow_succ, mul_right_comm]
  refine ⟨a.energy (s 0) / a.observer (s 0), fun n => ?_⟩
  rw [le_div_iff₀ start, ← packet n, ← fixed n]
  obtain ⟨nonneg, _, balance⟩ := laws.shares (s n)
  exact balance ▸ le_add_of_nonneg_left nonneg

theorem no_gain (laws : Laws a) (hp : 0 < p) (run : Repeatable E K a i p) : 1 ≤ p := by
  obtain ⟨B, bound⟩ := repeated_bound laws hp run
  by_contra! h
  obtain ⟨n, large⟩ := pow_unbounded_of_one_lt B (one_lt_inv₀ hp |>.mpr h)
  exact (bound n).not_gt large

/-- Every cycle factor and reciprocal factor must each occur in an executable
return protocol on the original directed links. The start states can differ. -/
def Reusable (E : I → I → ℝ → Prop) (K : ℝ) (a : Account X) : Prop :=
  0 < K ∧ ∀ i p, Walk E i i p → Repeatable E K a i p ∧ Repeatable E K a i p⁻¹

theorem closure (laws : Laws a) (pos : Positive E) (runs : Reusable E K a) : Closed E := by
  intro i p path
  have hp := walk_positive pos path
  obtain ⟨forward, backward⟩ := runs.2 i p path
  have back := no_gain laws (inv_pos.mpr hp) backward
  exact le_antisymm ((one_le_inv₀ hp).mp back) (no_gain laws hp forward)

theorem normalized (b : I) (laws : Laws a) (pos : Positive E) (conn : Connected E)
    (runs : Reusable E K a) : ∃! N : I → ℝ, Fits E N ∧ N b = 1 :=
  (normalized_iff b pos conn).mp (closure laws pos runs)


/-- The idealized pulse equations allow arbitrary positive starting energies.
Setting d to one only chooses a unit for this existence argument. -/
theorem pulse_exists (hK : 0 < K) (hp : 0 < p) (hx : 0 < x) :
    Pulse K p x (x / p) := by
  refine ⟨1, x / K, (x / p) / K, one_pos, div_pos hx hK, div_pos (div_pos hx hp) hK,
    ?_, (mul_div_cancel₀ _ hK.ne').symm, (mul_div_cancel₀ _ hK.ne').symm⟩
  rw [mul_one, mul_one, div_right_comm x p K, div_mul_cancel₀ _ hp.ne']

theorem trip_exists (hK : 0 < K) (pos : Positive E) (path : Walk E i j p)
    (hx : 0 < x) : Trip E K i j p x (x / p) := by
  induction path with
  | here => rw [div_one]; exact Trip.here _ _
  | step prior e ih =>
    rw [← div_div]
    exact Trip.step ih e (pulse_exists hK (pos _ _ _ e) (div_pos hx (walk_positive pos prior)))

/-- Sharpness in the paper's bounded exchange account. The observer holds a
packet of energy (1/p)^n, while the other share retains the balance. This is
an abstract implementation of the equations at return instants alone. -/
theorem exchange_iff (hK : 0 < K) (pos : Positive E) (path : Walk E i i p) :
    Repeatable E K (exchange ℝ) i p ↔ 1 ≤ p := by
  have hp := walk_positive pos path
  constructor
  · exact no_gain (exchange_laws ℝ) hp
  · intro h
    let s (n : ℕ) := (p⁻¹)^n
    have hs (n : ℕ) : 0 < s n := pow_pos (inv_pos.mpr hp) n
    have norm (n : ℕ) : ‖s n‖ = s n := Real.norm_of_nonneg (hs n).le
    have bound (n : ℕ) : ‖s n‖ ≤ 1 := by
      rw [norm]
      exact pow_le_one₀ (inv_pos.mpr hp).le ((inv_le_one₀ hp).mpr h)
    refine ⟨s, ?_, ?_⟩
    · change 0 < ‖s 0‖
      rw [norm]
      exact hs 0
    intro n
    refine ⟨Or.inr ⟨bound n, bound (n+1)⟩, ?_⟩
    change Trip E K i i p ‖s n‖ ‖s (n+1)‖
    rw [norm, norm, show s (n+1) = s n / p by simp only [s, pow_succ, div_eq_mul_inv]]
    exact trip_exists hK pos path (hs n)

/-- An isolated account with unlimited forward returns need not close.
A strictly lossy cycle cannot support indefinitely repeated reciprocal gain. -/
theorem one_way (hK : 0 < K) (pos : Positive E) (path : Walk E i i p) (loss : 1 < p) :
    Laws (exchange ℝ) ∧ Repeatable E K (exchange ℝ) i p ∧
    ¬ Repeatable E K (exchange ℝ) i p⁻¹ ∧ ¬ Closed E := by
  have hp := walk_positive pos path
  refine ⟨exchange_laws ℝ, (exchange_iff hK pos path).mpr loss.le, ?_,
    fun hc => loss.ne' (hc _ _ path)⟩
  intro back
  exact loss.not_ge ((one_le_inv₀ hp).mp (no_gain (exchange_laws ℝ) (inv_pos.mpr hp) back))

/-- In this return-account model the extra two-sided requirement becomes
exactly the loop test. It is not independently supplied by the three laws. -/
theorem reusable_iff (hK : 0 < K) (pos : Positive E) :
    Reusable E K (exchange ℝ) ↔ Closed E := by
  constructor
  · exact closure (exchange_laws ℝ) pos
  · intro closed
    refine ⟨hK, fun i p path => ?_⟩
    have unit := closed i p path
    subst p
    have run := (exchange_iff hK pos path).mpr le_rfl
    exact ⟨run, by rw [inv_one]; exact run⟩


/-- Two distinct sites with actual links in both directions. Both measurements
stretch the interval by two, so each return halves packet energy twice. -/
def twoPorts (i j : Bool) (r : ℝ) : Prop := i ≠ j ∧ r = 2

theorem lossy_network (hK : 0 < K) :
    Positive twoPorts ∧ Connected twoPorts ∧ Laws (exchange ℝ) ∧
    (∀ i p, Walk twoPorts i i p → Repeatable twoPorts K (exchange ℝ) i p) ∧
    ¬ ∃ N, Fits twoPorts N := by
  have pos : Positive twoPorts := by
    rintro _ _ _ ⟨_, rfl⟩
    exact two_pos
  have reach : Connected twoPorts := by
    intro i j
    by_cases h : i = j
    · subst j
      exact ⟨_, Walk.here _⟩
    · exact ⟨2, single ⟨h, rfl⟩⟩
  have lower {i j : Bool} {p : ℝ} (path : Walk twoPorts i j p) : 1 ≤ p := by
    induction path with
    | here => exact le_rfl
    | step _ e ih =>
      rw [e.2]
      exact one_le_mul_of_one_le_of_one_le ih one_le_two
  refine ⟨pos, reach, exchange_laws ℝ, fun _ _ path =>
    (exchange_iff hK pos path).mpr (lower path), ?_⟩
  have there : Walk twoPorts false true 2 := single ⟨by decide, rfl⟩
  have back : Walk twoPorts true false 2 := single ⟨by decide, rfl⟩
  exact obstruction (append there back) (by norm_num)

end EnergyLoops
