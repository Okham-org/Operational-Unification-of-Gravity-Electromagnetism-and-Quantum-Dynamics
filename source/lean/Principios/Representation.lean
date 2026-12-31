import Principios.Records
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
A fixed transformation F and a representation G. An update of represented
states must be well defined on attainable values. This is a specialization
of the readout criterion. There is no physical existence assumption.
-/

namespace Principios

variable {X Y : Type*}

theorem representedStep_iff (G : X → Y) (F : X → X) :
    (∃! U : Set.range G → Set.range G, ∀ x,
      Set.rangeFactorization G (F x) = U (Set.rangeFactorization G x)) ↔
    (∀ x y, G x = G y → G (F x) = G (F y)) := by
  rw [rangeReadout_iff G (fun x => Set.rangeFactorization G (F x))]
  constructor
  · intro step x y eq
    exact congrArg Subtype.val (step x y eq)
  · intro step x y eq
    exact Subtype.ext (step x y eq)

theorem representedIterates (G : X → Y) (F : X → X) (U : Set.range G → Set.range G)
    (step : ∀ x, Set.rangeFactorization G (F x) = U (Set.rangeFactorization G x))
    (n : ℕ) (x : X) :
    Set.rangeFactorization G (F^[n] x) = U^[n] (Set.rangeFactorization G x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' U, step, ih]

/-- A representation with an autonomous update is useful for a specified
question exactly when its current record also determines the answer.
Iteration is a count of applications of the given map, with no clock input. -/
theorem representedAnswers_iff {V : Type*} (G : X → Y) (F : X → X) (Q : X → V) :
    (∃ (U : Set.range G → Set.range G) (L : Set.range G → V),
      (∀ x, Set.rangeFactorization G (F x) = U (Set.rangeFactorization G x)) ∧
      (∀ (n : ℕ) (x : X), Q (F^[n] x) = L (U^[n] (Set.rangeFactorization G x)))) ↔
    (∀ x y, G x = G y → G (F x) = G (F y) ∧ Q x = Q y) := by
  constructor
  · rintro ⟨U, L, step, read⟩ x y eq
    have same : Set.rangeFactorization G x = Set.rangeFactorization G y :=
      Subtype.ext eq
    exact ⟨congrArg Subtype.val ((step x).trans ((congrArg U same).trans (step y).symm)),
      (read 0 x).trans ((congrArg L same).trans (read 0 y).symm)⟩
  · intro compatible
    obtain ⟨U, step, _⟩ := (representedStep_iff G F).mpr
      (fun x y eq => (compatible x y eq).1)
    obtain ⟨L, read, _⟩ := (rangeReadout_iff G Q).mpr
      (fun x y eq => (compatible x y eq).2)
    refine ⟨U, L, step, fun n x => ?_⟩
    exact (read _).trans (congrArg L (representedIterates G F U step n x))

def quarterTurn (z : ℝ × ℝ) : ℝ × ℝ := (-z.2, z.1)

theorem quarterTurn_radius (z : ℝ × ℝ) :
    (quarterTurn z).1 ^ 2 + (quarterTurn z).2 ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
  unfold quarterTurn
  dsimp
  ring

theorem horizontal_collision :
    ¬ ∃ U : ℝ → ℝ, ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 = 1 →
      (quarterTurn z).1 = U z.1 := by
  rintro ⟨U, step⟩
  have up := step (0, 1) (by norm_num)
  have down := step (0, -1) (by norm_num)
  have eq := up.trans down.symm
  norm_num [quarterTurn] at eq

end Principios
