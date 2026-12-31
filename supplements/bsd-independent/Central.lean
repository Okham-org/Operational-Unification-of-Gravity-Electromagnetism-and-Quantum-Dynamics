import AnalyticSide
import Manin389

/-! No arithmetic side is imported. Here m(0) is normalized to f(0).
    The identification of the Manin symbol with the central integral,
    and the analytic representation, remain explicit mathematical inputs. -/
namespace Central
open Filter Topology AnalyticSide

theorem leading_of_symbols {f A C : ℝ → ℝ} {m : ℕ → ℝ}
    (hm : Manin389.Relations m) (pairing : m 0 = f 0)
    (smooth : ContDiff ℝ 2 A) (fc : ContDiff ℝ 2 f)
    (split : ∀ h, C h * f h = A h + A (-h))
    (hc : ContinuousAt C 0) (nc : C 0 = 1) (pos : 0 < iteratedDeriv 2 A 0) :
    f 0 = 0 ∧ iteratedDeriv 1 f 0 = 0 ∧
    Leading f 2 (iteratedDeriv 2 A 0) ∧
    iteratedDeriv 2 f 0 / 2 = iteratedDeriv 2 A 0 := by
  have zero : f 0 = 0 := pairing.symm.trans (Manin389.central hm)
  have z := split 0
  rw [zero, mul_zero, neg_zero] at z
  have h0 : A 0 = 0 := by linarith
  have lead := even_second smooth (f := f) (Eventually.of_forall split) hc
    (by rw [nc]; exact one_ne_zero) h0 pos.ne'
  rw [nc, div_one] at lead
  obtain ⟨eqs, val⟩ := derivatives fc lead
  refine ⟨zero, eqs 1 (by decide), lead, ?_⟩
  norm_num [Nat.factorial] at val
  exact val

end Central
