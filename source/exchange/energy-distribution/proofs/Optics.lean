import Cycle
import ExchangeLocal
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- A test of separable receiver weights, including source-dependent scaling.
No optical device or reported value is certified by this formalization. -/
noncomputable section
namespace Optics
open Set Refinement

theorem global {B C u v w : ℝ} {f g h : ℝ → ℝ → ℝ}
    (hb : 0 < B) (hc : 0 < C) (hu : u ∈ Icc 0 C) (hv : v ∈ Icc 0 C) (hw : w ∈ Icc 0 C)
    (F : Rule B C f) (G : Rule B C g) (H : Rule B C h) :
    f 0 v * g 0 w * h 0 u = f 0 w * g 0 u * h 0 v := by
  have hz : (0:ℝ) ∈ Icc 0 B := ⟨le_rfl,hb.le⟩
  rw [(coefficient hb hc F).2 _ hz _ hv,(coefficient hb hc G).2 _ hz _ hw,
      (coefficient hb hc H).2 _ hz _ hu,(coefficient hb hc F).2 _ hz _ hw,
      (coefficient hb hc G).2 _ hz _ hu,(coefficient hb hc H).2 _ hz _ hv]
  ring

/-- Only the other two receivers within each preparation have to be pooled. -/
theorem local_tests {u v w E F G : ℝ} {f g h : ℝ → ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hf : RouteGrouping.Tests (v+w) E f)
    (hg : RouteGrouping.Tests (w+u) F g)
    (hh : RouteGrouping.Tests (u+v) G h) :
    f v * g w * h u = f w * g u * h v := by
  have a := (LocalPool.split hv hw.le hf).2
  have b := (LocalPool.split hw hu.le hg).2
  have c := (LocalPool.split hu hv.le hh).2
  apply mul_left_cancel₀ (mul_pos (mul_pos hu hv) hw).ne'
  calc
    _ = (w * f v) * (u * g w) * (v * h u) := by ring
    _ = _ := by rw [← a, ← b, ← c]; ring

def db (x y : ℝ) : ℝ := (10 / Real.log 10) * (Real.log x - Real.log y)

theorem log_cycle {a b c d e f : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (h : a*b*c = d*e*f) :
    db a e + db b f + db c d = 0 := by
  have k := congrArg Real.log h
  rw [Real.log_mul (mul_pos ha hb).ne' hc.ne',Real.log_mul ha.ne' hb.ne',
      Real.log_mul (mul_pos hd he).ne' hf.ne',Real.log_mul hd.ne' he.ne'] at k
  unfold db
  rw [← mul_add, ← mul_add]
  exact mul_eq_zero_of_right _ (by linarith)

theorem exclusion {x y z : ℝ} (hx : |x - 173/10| ≤ 1) (hy : |y - 33| ≤ 1)
    (hz : |z - 23| ≤ 1) : 0 < x+y+z := by
  linarith [(abs_le.mp hx).1,(abs_le.mp hy).1,(abs_le.mp hz).1]

end Optics
