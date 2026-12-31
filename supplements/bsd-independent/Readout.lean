import Modelos
import ArithmeticSide

/-! Operational encoding is strictly weaker than quadratic composition. -/
noncomputable section
namespace Readout
open DimensionModels ArithmeticSide
variable {X : Type*} {w : X → ℝ}

/-- The two energy shares sum to one. The observer to source ratio is
unbounded even though both shares are bounded. This is a chosen encoding. -/
def ledger (w : X → ℝ) : Account X where
  step := fun _ _ => True
  energy := fun _ => 1
  source := fun x => 1 / (1 + w x)
  observer := fun x => w x / (1 + w x)
  memory := w
  detected := fun x y => w x ≠ w y
  tick := fun x y => w x < w y

def read (a : Account X) (x : X) := a.observer x / a.source x

theorem realizes (pos : ∀ x, 0 ≤ w x) :
    Laws (ledger w) ∧ read (ledger w) = w := by
  have p (x : X) : 0 < 1 + w x := by linarith [pos x]
  constructor
  · constructor
    · exact fun _ _ h => ⟨trivial, rfl, h⟩
    · exact fun _ => zero_lt_one
    · intro x
      exact ⟨div_nonneg zero_le_one (p x).le, div_nonneg (pos x) (p x).le,
        by simp only [ledger, ← add_div, div_self (p x).ne']⟩
    · exact fun _ _ _ => rfl
    · exact fun _ _ h => ne_of_lt h
  · funext x
    simp only [read, ledger]
    have hn := (p x).ne'
    field_simp

/-- The extra composition requirement is independent even for symmetric
nonnegative readings of active accounts calibrated at 0 and 1. -/
theorem quartic :
    ∃ a : Account ℤ, Laws a ∧ a.tick 0 1 ∧ a.detected 0 1 ∧
      read a 0 = 0 ∧ read a 1 = 1 ∧ Function.Even (read a) ∧
      mixed (read a) 0 1 1 = 14 ∧ mixed (read a) 1 1 1 = 50 ∧
      ¬ Parallel (read a) := by
  let w (n : ℤ) := (n : ℝ)^4
  obtain ⟨l,r⟩ := realizes (w := w) (fun n => by unfold w; positivity)
  refine ⟨ledger w, l, ?_, ?_, ?_⟩
  · norm_num [ledger,w]
  · norm_num [ledger,w]
  rw [r]
  have e : Function.Even w := fun n => by simp [w]; ring
  refine ⟨by norm_num [w], by norm_num [w], e, ?_, ?_, ?_⟩
  · norm_num [mixed,w]
  · norm_num [mixed,w]
  · intro hp
    have := hp 1 1
    norm_num [w] at this

/-- Once a group and the extra composition test are supplied, finite
readings of the ledger recover a determinant. No curve is presupposed. -/
theorem read_regulator {G : Type*} [AddCommGroup G] {a : Account G}
    (hz : read a 0 = 0) (he : Function.Even (read a))
    (bg : ∀ q x y, mixed (read a) q x y = mixed (read a) 0 x y) (P Q : G) :
    (gram (read a) P Q).det = read a P * read a Q -
      (read a (P + Q) - read a P - read a Q)^2 / 4 := by
  have hp := (parallel_iff hz he).mpr bg
  simp [gram, Matrix.det_fin_two, diagonal hz hp, symmetry (read a) Q P]
  unfold cross
  ring

end Readout
