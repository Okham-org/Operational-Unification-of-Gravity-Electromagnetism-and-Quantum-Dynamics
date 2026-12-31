import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An invariance condition on measured contrasts

The comparison map δ is specified before the reading f. The assertion
identifies the size of a reading difference, with no choice of orientation.
It imposes no additivity, order, regularity, or equation of motion on f.
-/

namespace Relational

variable {X D : Type*}

def Magnitude (δ : X → X → D) (f : X → ℝ) : Prop :=
  ∀ x y z w : X, δ x y = δ z w → |f x - f y| = |f z - f w|

def Signed (δ : X → X → D) (f : X → ℝ) : Prop :=
  ∀ x y z w : X, δ x y = δ z w → f x - f y = f z - f w

theorem signed_magnitude {δ : X → X → D} {f : X → ℝ} (h : Signed δ f) :
    Magnitude δ f := fun x y z w e => congrArg (fun r : ℝ => |r|) (h x y z w e)

end Relational
