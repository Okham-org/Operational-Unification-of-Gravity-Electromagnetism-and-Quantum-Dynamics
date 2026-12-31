import ExponentialSite
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Sign of the third energy difference in the exponential source model

All controls, including boundary values, are fixed. The strict inequalities
apply inside every positive window. No series expansion or numerical
approximation to the implicit clock profile enters the argument.
-/
noncomputable section
namespace ExponentialInteraction
open ExponentialSite PacketResponse ResponseLaw
variable {x y u v H q a b z : ℝ} {U N : ℝ → ℝ}

/-- The logarithm bound gives a strict supporting line at every load. -/
theorem support (hx : 0 ≤ x) (hy : 0 ≤ y) (hne : x ≠ y)
    (s : Site x u) (t : Site y v) :
    0 < (1+x*u)*(v-u) + u^2*(y-x) := by
  have l := Real.log_le_sub_one_of_pos (div_pos t.1 s.1)
  rw [Real.log_div t.1.ne' s.1.ne', s.2, t.2, le_sub_iff_add_le,
      le_div_iff₀ s.1] at l
  have p : 0 < (y-x)*(u-v)*u := by
    apply mul_pos _ s.1
    rcases lt_or_gt_of_ne hne with h|h
    · exact mul_pos (sub_pos.mpr h) (sub_pos.mpr (decreasing hx h s t))
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (decreasing hy h t s))
  linarith only [l,p]

theorem chord (hq : 0 ≤ q) (ha : 0 < a) (hb : 0 < b)
    {w : ℝ} (s : Site q u) (t : Site (q+a) v) (e : Site (q+a+b) w) :
    (a+b)*v < b*u + a*w := by
  have l := support (by linarith) hq (by linarith) t s
  have r := support (by linarith) (by linarith) (by linarith) t e
  have p : 0 < 1+(q+a)*v := by have := t.1; positivity
  apply lt_of_mul_lt_mul_left _ p.le
  linarith only [mul_pos hb l,mul_pos ha r]

theorem rate_pair (c : Calibration U N H) (s : Law N H)
    (hq : 0 ≤ q) (ha : 0 < a) (hb : 0 < b) (hi : q+a+b ≤ H) :
    0 < pair N q a b := by
  have site (t) (l : 0 ≤ t) (h : t ≤ H) : Site t (N t) :=
    ⟨c.positive _ ⟨l,h⟩,s _ ⟨l,h⟩⟩
  have i := site q hq (by linarith)
  have f := site (q+a+b) (by linarith) hi
  have u := chord hq ha hb i (site (q+a) (by linarith) (by linarith)) f
  rw [show q+a+b = q+b+a by ring] at f
  have v := chord hq hb ha i (site (q+b) (by linarith) (by linarith)) f
  rw [show q+b+a = q+a+b by ring] at v
  unfold pair
  apply pos_of_mul_pos_right _ (add_pos ha hb).le
  linarith only [u,v]

theorem pair_derivative (c : Calibration U N H)
    (hq : 0 ≤ q) (ha : 0 < a) (hb : 0 < b) (hi : q+a+b ≤ H) :
    HasDerivAt (fun t => pair U t a b) (pair N q a b) q := by
  have shift (x) (l : 0 ≤ q+x) (h : q+x ≤ H) :
      HasDerivAt (fun t => U (t+x)) (N (q+x)) q := by
    simpa [Function.comp_def] using
      (c.marginal _ ⟨l,h⟩).comp q ((hasDerivAt_id' q).add_const x)
  have f := shift (a+b) (by linarith) (by linarith)
  simp only [← add_assoc] at f
  exact (f.fun_sub (shift a (by linarith) (by linarith))).fun_sub
    ((shift b (by linarith) (by linarith)).fun_sub (c.marginal q ⟨hq,by linarith⟩))

/-- The measured interaction between two positive packets strictly
increases when any positive third packet is added to the background. -/
theorem third_positive (c : Calibration U N H) (s : Law N H)
    (hq : 0 ≤ q) (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) (hi : q+z+a+b ≤ H) :
    0 < pair U (q+z) a b - pair U q a b := by
  have d (t) (ht : t ∈ Set.Icc q (q+z)) :=
    pair_derivative c (hq.trans ht.1) ha hb (by linarith [ht.2])
  have mono : StrictMonoOn (fun t => pair U t a b) (Set.Icc q (q+z)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t ht => (d t ht).continuousAt.continuousWithinAt
    · intro t ht
      have m := interior_subset ht
      rw [(d t m).deriv]
      exact rate_pair c s (hq.trans m.1) ha hb (by linarith [m.2])
  have l : q < q+z := by linarith
  exact sub_pos.mpr (mono ⟨le_rfl,l.le⟩ ⟨l.le,le_rfl⟩ l)


theorem negative (c : Calibration U N H) (s : Law N H)
    (hq : 0 ≤ q) (ha : 0 < a) (hb : 0 < b) (hi : q+a+b ≤ H) :
    pair U q a b < 0 := by
  let G (t : ℝ) := U (t+b) - U t
  have d (t) (ht : t ∈ Set.Icc q (q+a)) : HasDerivAt G (N (t+b) - N t) t := by
    have l := hq.trans ht.1
    have u := ht.2
    have r := (c.marginal (t+b) ⟨by linarith, by linarith⟩).comp t
      ((hasDerivAt_id' t).add_const b)
    simpa [G,Function.comp_def] using r.fun_sub (c.marginal t ⟨l,by linarith⟩)
  have f : StrictAntiOn G (Set.Icc q (q+a)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact fun t ht => (d t ht).continuousAt.continuousWithinAt
    · intro t ht
      have m := interior_subset ht
      rw [(d t m).deriv]
      have l := hq.trans m.1
      have u := m.2
      have i : inside H t := ⟨l,by linarith⟩
      have j : inside H (t+b) := ⟨by linarith,by linarith⟩
      exact sub_neg.mpr (decreasing l (by linarith : t < t+b)
        ⟨c.positive _ i,s _ i⟩ ⟨c.positive _ j,s _ j⟩)
  have l : q < q+a := by linarith
  exact sub_neg.mpr (f ⟨le_rfl,l.le⟩ ⟨l.le,le_rfl⟩ l)

/-- With fixed positive R the packet-based estimate is positive but
strictly decreases with the pre-existing load. No gravitational
interpretation is assumed for this source model. -/
theorem apparent_coefficient (c : Calibration U N H) (s : Law N H)
    {R : ℝ} (hr : 0 < R) (hq : 0 ≤ q) (ha : 0 < a) (hb : 0 < b)
    (hz : 0 < z) (hi : q+z+a+b ≤ H) :
    0 < -R * (pair U (q+z) a b / (a*b)) ∧
      -R * (pair U (q+z) a b / (a*b)) < -R * (pair U q a b / (a*b)) := by
  have n := negative c s (add_nonneg hq hz.le) ha hb hi
  have p := sub_pos.mp (third_positive c s hq ha hb hz hi)
  exact ⟨mul_pos_of_neg_of_neg (neg_lt_zero.mpr hr) (div_neg_of_neg_of_pos n (mul_pos ha hb)),
    mul_lt_mul_of_neg_left (div_lt_div_of_pos_right p (mul_pos ha hb)) (neg_lt_zero.mpr hr)⟩


/-- Four equally spaced energy measurements separate this site
from every background-independent packet model at every positive step. -/
theorem four_readings (c : Calibration U N H) (s : Law N H)
    (hx : 0 < x) (hi : 3*x ≤ H) : 0 < third U x := by
  have t := third_positive c s (q:=0) le_rfl hx hx hx (by linarith)
  unfold pair at t
  rw [zero_add, show x+x+x = 3*x by ring, show x+x = 2*x by ring] at t
  unfold third
  linarith only [t]

end ExponentialInteraction
