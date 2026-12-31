import SixPaths
import ForwardLimits

/-! No fitted readings. A closed feed-forward preparation at a fixed probe
and pump. The heated detunings are computed in causal order. This ideal
branch has one nonnegative stationary solution per drive. -/
noncomputable section
namespace DriveMap
open RelationalOptics SixPaths

/-- Total extension for use in formulas. Only a,F ≥ 0 are used. -/
def heat (a F : ℝ) : ℝ :=
  if h : 0 ≤ a ∧ 0 ≤ F then Classical.choose (steadyState h.1 h.2).exists else 0

theorem heat_spec {a F : ℝ} (ha : 0 ≤ a) (hf : 0 ≤ F) :
    0 ≤ heat a F ∧ drive a (heat a F) = F := by
  unfold heat
  rw [dite_eq_left (And.intro ha hf)]
  exact Classical.choose_spec (steadyState ha hf).exists

theorem strict_heat {a f g : ℝ} (ha : 0 ≤ a) (hf : 0 ≤ f) (hfg : f < g) :
    heat a f < heat a g := by
  obtain ⟨_,x⟩ := heat_spec ha hf
  obtain ⟨hg,y⟩ := heat_spec ha (hf.trans hfg.le)
  by_contra! h
  rcases h.eq_or_lt with he|hl
  · rw [he,x] at y
    exact hfg.ne y
  · have H := driveOrder ha hg hl
    rw [x,y] at H
    exact hfg.not_gt H

def det (a b F : ℝ) := b*(heat a F)^2

theorem mono_det {a b F G : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hf : 0 ≤ F) (hg : F < G) :
    0 ≤ det a b F ∧ det a b F < det a b G := by
  unfold det
  exact ⟨by positivity, mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ (strict_heat ha hf hg) (heat_spec ha hf).1 (by decide : 2 ≠ 0)) hb⟩

/-- F,G are the direct drives at ports 2,3. L combines the upper
split with the weaker coupling into R1. m is the minority drive fraction.
r scales the through feed into R2 by inter-ring loss and weaker coupling.
s includes inter-ring efficiency and the pump drop peak of R2. -/
def prepare (a b k e f d c A B U V F G L m r s h : ℝ) : Six :=
  let X := s * peak (det B B G)
  let Y := r * pass h (det A A F)
  forward e f d c a b k (det A U (L*F)) (det A U F) (det A U (X*F))
    (det B V (m*G)) (det B V (Y*G)) (det B V G)

theorem cascade {A B F G r s h : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hG : 0 < G)
    (hr : 0 < r) (hr' : r < 1) (hs : 0 < s) (hs' : s ≤ 1)
    (hh : 0 < h) (hh' : h ≤ 1) (hB' : 0 < B) :
    0 < s * peak (det B B G) ∧ s * peak (det B B G) < 1 ∧
    0 < r * pass h (det A A F) ∧ r * pass h (det A A F) < 1 := by
  have hhg := heat_spec hB hG.le
  have hx : 0 < heat B G := by
    rcases hhg.1.eq_or_lt with eq|lt
    · have h1 := hhg.2
      rw [← eq, drive,zero_mul] at h1
      exact False.elim (hG.ne h1)
    · exact lt
  have hd : 0 < det B B G := by unfold det; positivity
  have hy : 0 ≤ det A A F := by unfold det; positivity
  have hp : 0 < pass h (det A A F) := by unfold pass; positivity
  have hq := (ForwardLimits.floor_bound hh.le hh' hy).2
  refine ⟨by unfold peak; positivity, ?_,mul_pos hr hp, ?_⟩
  · rw [peak,← mul_div_assoc, mul_one,div_lt_one (by positivity)]
    linarith
  · exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left hq hr.le) hr'

theorem orientation {a b k e f d c A B U V F G L m r s h : ℝ}
    (he : 0 ≤ e) (he' : e < 1) (hf : f < 1) (hd : 0 < d) (hc : 0 < c)
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hA : 0 ≤ A) (hB : 0 < B) (hU : 0 < U) (hV : 0 < V)
    (hF : 0 < F) (hG : 0 < G)
    (hL : 0 < L) (hL' : L < 1) (hm : 0 < m) (hm' : m < 1)
    (hr : 0 < r) (hr' : r < 1) (hs : 0 < s) (hs' : s ≤ 1)
    (hh : 0 < h) (hh' : h ≤ 1) :
    (prepare a b k e f d c A B U V F G L m r s h).ordered := by
  obtain ⟨hx,hx',hy,hy'⟩ := cascade hA (F := F) hB.le hG hr hr' hs hs' hh hh' hB
  have l := mono_det hA hU (mul_pos hL hF).le (mul_lt_of_lt_one_left hF hL')
  have x := mono_det hA hU (mul_pos hx hF).le (mul_lt_of_lt_one_left hF hx')
  have n := mono_det hB.le hV (mul_pos hm hG).le (mul_lt_of_lt_one_left hG hm')
  have y := mono_det hB.le hV (mul_pos hy hG).le (mul_lt_of_lt_one_left hG hy')
  exact routeOrder he he' hf hd hc ha hb hk l.1 x.1 n.1 y.1 l.2 x.2 y.2 n.2

/-- The measured side of the inter-ring transmission is absent.
A change of the upper probe branch alone changes the 2→1 fraction. -/
theorem branch_freedom {a a' b k e f d c A B U V F G L m r s h : ℝ}
    (ha : a < a') (hd : 0 < d) (hu : 0 < U) :
    (prepare a b k e f d c A B U V F G L m r s h).t21 <
    (prepare a' b k e f d c A B U V F G L m r s h).t21 := by
  change a * dropPower d (det A U F) < a' * dropPower d (det A U F)
  exact mul_lt_mul_of_pos_right ha (by unfold dropPower peak det; positivity)

end DriveMap
