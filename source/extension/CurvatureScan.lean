import CurvatureFamily
import PairedScans

/-! The two readings use different gains and shears but a common reference
response. Radial integration giving N(Br)/N(r)=B^s is an explicit input. -/
noncomputable section
namespace CurvatureScan
open PairedScans CurvatureFamily Filter Topology

def reading (A B C d k z : ℝ) := extract (scan A B C d k z)
def estimate (first second : ℝ) := Real.sqrt (second/first) - 1

theorem scan_law (A B C k l z u q w : ℝ) (hw : 0 < w) (hq : 1 < q)
    (hk : k ≠ 0) (hl : l ≠ 0) (hc : C ≠ 0) (h : shape A B C ≠ 0) :
    estimate (reading A B C (q^CurvatureFamily.slope w-1) k z)
      (reading A B C ((q^CurvatureFamily.slope w)^2-1) l u) = q^CurvatureFamily.slope w := by
  have hs : 0 < CurvatureFamily.slope w := by unfold CurvatureFamily.slope; positivity
  exact identify A B C _ k l z u hk hl hc h (Real.one_lt_rpow hq hs)

-- Input t is the slope inferred without any measurement of the optical signal.
theorem joint {x y : ℝ → ℝ} {a w I t : ℝ}
    (flow : ∀ᶠ r in 𝓝 a, LinearFluidInvariant.Flow w x y r)
    (flat : ∀ᶠ r in 𝓝 a, LinearFluidInvariant.Ratio w (x r) (y r) = I)
    (ht : t = (x a+w*y a)/(2*(1-x a)))
    (A B C k l z u q : ℝ) (hq : 1 < q)
    (hk : k ≠ 0) (hl : l ≠ 0) (hc : C ≠ 0) (h : shape A B C ≠ 0) :
    I = indexRatio w ∧ t = CurvatureFamily.slope w ∧
    estimate (reading A B C (q^t-1) k z) (reading A B C ((q^t)^2-1) l u) =
      q^CurvatureFamily.slope w := by
  obtain ⟨hi,hs⟩ := constant_region flow flat
  have et := ht.trans hs
  refine ⟨hi,et,?_⟩
  rw [et]
  exact scan_law A B C k l z u q w flow.self_of_nhds.pressure hq hk hl hc h

theorem distinguish (A B C k l z u q w v : ℝ) (hw : 0 < w) (hv : 0 < v) (hq : 1 < q)
    (hk : k ≠ 0) (hl : l ≠ 0) (hc : C ≠ 0) (h : shape A B C ≠ 0) :
    estimate (reading A B C (q^CurvatureFamily.slope w-1) k z)
      (reading A B C ((q^CurvatureFamily.slope w)^2-1) l u) = q^CurvatureFamily.slope v ↔ w = v := by
  rw [scan_law _ _ _ _ _ _ _ _ _ hw hq hk hl hc h, clock_inj hw hv hq]
end CurvatureScan
