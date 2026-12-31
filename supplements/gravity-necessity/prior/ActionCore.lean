import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A physical input specifies a family of paths through one preparation.
    d labels the perturbation, and t is the variation parameter, not time.
    Stationarity tests the derivative. It never uses a default value of deriv
    at a non-differentiable point. -/
namespace ActionCore

variable {D : Type*}

def Stationary (S : D → ℝ → ℝ) : Prop := ∀ d, HasDerivAt (S d) 0 0

theorem stationary_iff {S : D → ℝ → ℝ} {r : D → ℝ}
    (h : ∀ d, HasDerivAt (S d) (r d) 0) : Stationary S ↔ ∀ d, r d = 0 := by
  constructor
  · exact fun a d => (h d).unique (a d)
  · intro a d
    simpa only [a d] using h d

end ActionCore

