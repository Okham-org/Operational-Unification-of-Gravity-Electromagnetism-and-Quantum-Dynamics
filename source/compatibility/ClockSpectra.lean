import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Spectroscopic clocks with an unmeasured common rate.
    The input sensitivities are not derived from the relational axioms. -/
noncomputable section
namespace ClockSpectra

-- The same redshift factor multiplies *both* frequencies in the ratio.
theorem cancel_transfer {z a b : ℝ} (hz : 0 < z) :
    z*a / (z*b) = a/b := mul_div_mul_left a b hz.ne'

theorem log_ratio {f g : ℝ → ℝ} {a b t : ℝ}
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t)
    (pf : 0 < f t) (pg : 0 < g t) :
    HasDerivAt (fun s => Real.log (f s / g s)) (a / f t - b / g t) t := by
  apply ((hf.div hg pg.ne').log (div_pos pf pg).ne').congr_deriv
  simp only [Pi.div_apply]
  field_simp

-- A change of parameter multiplies *all* drift rates at one event.
theorem reparameterize {v r : ℝ → ℝ} {a k t : ℝ}
    (hv : HasDerivAt v a (r t)) (hr : HasDerivAt r k t) :
    HasDerivAt (v ∘ r) (a*k) t := hv.comp t hr

theorem drift_ratios {a b k : ℝ} (hk : 0 < k) :
    (a*k = 0 ↔ a = 0) ∧ (a*k)/(b*k) = a/b := by
  simp only [mul_eq_zero, hk.ne', or_false, true_and]
  exact mul_div_mul_right a b hk.ne'

section Linear
variable {I V : Type*} [AddCommGroup V] [Module ℝ V]

-- At one event x is the vector of log drifts of dimensionless constants.
-- S i is the assigned response of transition i. b is a common log drift.
def read (S : I → V →ₗ[ℝ] ℝ) (x : V) (b : ℝ) (i : I) := b + S i x

def hidden (S : I → V →ₗ[ℝ] ℝ) (h : V) :=
  ∀ i j, S i h = S j h

-- A fit is equivalent to fitting all ratios to any one reference.
theorem fit_iff (S : I → V →ₗ[ℝ] ℝ) (o : I) (y : I → ℝ) (x : V) :
    (∃ b, ∀ i, y i = read S x b i) ↔
      ∀ i, y i - y o = S i x - S o x := by
  constructor
  · rintro ⟨b,h⟩ i
    rw [h i,h o]
    unfold read
    ring
  · intro h
    refine ⟨y o - S o x, fun i => ?_⟩
    unfold read
    linear_combination h i

theorem aliases (S : I → V →ₗ[ℝ] ℝ) (o : I) (x y : V) (b : ℝ) :
    (∃ d, ∀ i, read S x b i = read S y d i) ↔ hidden S (x-y) := by
  constructor
  · rintro ⟨d,h⟩ i j
    rw [map_sub,map_sub]
    unfold read at h
    linear_combination h i - h j
  · intro h
    refine ⟨b + S o (x-y), fun i => ?_⟩
    unfold read
    rw [← h i o,map_sub]
    ring

-- Identifiability of only the requested combination, even if other drifts stay free.
theorem observable_iff (S : I → V →ₗ[ℝ] ℝ) (o : I) (L : V →ₗ[ℝ] ℝ) :
    (∀ x y b d, (∀ i, read S x b i = read S y d i) → L x = L y) ↔
      ∀ h, hidden S h → L h = 0 := by
  constructor
  · intro H h e
    obtain ⟨d,hd⟩ := (aliases S o h 0 0).mpr (by simpa only [sub_zero] using e)
    exact (H h 0 0 d hd).trans (map_zero L)
  · intro H x y b d h
    exact sub_eq_zero.mp ((map_sub L x y).symm.trans
      (H _ ((aliases S o x y b).mp ⟨d,h⟩)))

theorem all_iff (S : I → V →ₗ[ℝ] ℝ) (o : I) :
    (∀ x y b d, (∀ i, read S x b i = read S y d i) → x = y) ↔
      ∀ h, hidden S h → h = 0 := by
  constructor
  · intro H h e
    obtain ⟨d,hd⟩ := (aliases S o h 0 0).mpr (by simpa only [sub_zero] using e)
    exact H h 0 0 d hd
  · intro H x y b d h
    exact sub_eq_zero.mp (H _ ((aliases S o x y b).mp ⟨d,h⟩))

-- If every transition has a separate unconstrained nuisance, all drifts fit.
theorem independent_offsets (S : I → V →ₗ[ℝ] ℝ) (x : V) (y : I → ℝ) :
    ∃ b : I → ℝ, ∀ i, y i = read S x (b i) i :=
  ⟨fun i => y i - S i x, fun _ => (sub_add_cancel _ _).symm⟩

end Linear

-- A diagnostic using four *ratio* drifts. Coefficients treated as exact
-- inputs from the rounded Table 1 of arXiv:2508.18458, pp. 4–5.
-- a,u,g are drifts of log alpha, log mu and log g_p in that convention.
def optical (a : ℝ) := -695/100*a
def sr (a u g : ℝ) := 277/100*a + u - 127/100*g
def yb (a u g : ℝ) := 252/100*a + u - 127/100*g
def rb (a g : ℝ) := 49/100*a - 2*g

def alpha (o : ℝ) := -20/139*o
def proton (o r : ℝ) := (49/100*alpha o - r)/2
def massRatio (o s r : ℝ) := s - 277/100*alpha o + 127/100*proton o r

theorem reconstruct (o s r a u g : ℝ) :
    (o = optical a ∧ s = sr a u g ∧ r = rb a g) ↔
    (a = alpha o ∧ u = massRatio o s r ∧ g = proton o r) := by
  constructor
  · rintro ⟨rfl,rfl,rfl⟩
    unfold sr massRatio proton alpha optical rb
    exact ⟨by ring, by ring, by ring⟩
  · rintro ⟨rfl,rfl,rfl⟩
    unfold sr massRatio proton alpha optical rb
    exact ⟨by ring, by ring, by ring⟩

theorem invisible_iff (a u g b v h : ℝ) :
    (optical a = optical b ∧ sr a u g = sr b v h ∧ yb a u g = yb b v h) ↔
      a = b ∧ u-v = 127/100*(g-h) := by
  unfold optical sr yb
  constructor
  · rintro ⟨h₁,h₂,_⟩
    constructor <;> linarith
  · rintro ⟨h₁,h₂⟩
    exact ⟨by linarith, by linarith, by linarith⟩

theorem held_out (o s r y : ℝ) :
    (∃ a u g, (o = optical a ∧ s = sr a u g ∧ r = rb a g) ∧ y = yb a u g) ↔
    139*(y-s) = 5*o := by
  constructor
  · rintro ⟨a,u,g,⟨rfl,rfl,rfl⟩,rfl⟩
    unfold yb sr optical
    ring
  · intro h
    refine ⟨alpha o,massRatio o s r,proton o r,(reconstruct _ _ _ _ _ _).mpr ⟨rfl,rfl,rfl⟩,?_⟩
    unfold yb massRatio proton alpha
    linear_combination h / 139

-- The retained residual vanishes or fails independently of the local speed of time.
theorem change_rate (k o s y : ℝ) (hk : 0 < k) :
    139*(y*k-s*k) = 5*(o*k) ↔ 139*(y-s) = 5*o := by
  rw [← sub_mul, ← mul_assoc, ← mul_assoc]
  exact mul_left_inj' hk.ne'


-- Deterministic independent error boxes, not an assumption of Gaussian noise.
def boxes (o s r y eo es ey : ℝ) :=
  ∃ a u g, |optical a - o| ≤ eo ∧ |sr a u g - s| ≤ es ∧
        rb a g = r ∧ |yb a u g - y| ≤ ey

theorem within_unit (x e : ℝ) (he : 0 ≤ e) (h : |x| ≤ e) :
    ∃ t : ℝ, |t| ≤ 1 ∧ x = t * e := by
  rcases eq_or_lt_of_le he with hz|hp
  · rw [← hz] at h
    exact ⟨0, by norm_num, (abs_nonpos_iff.mp h).trans (zero_mul e).symm⟩
  · refine ⟨x/e,?_,(div_mul_cancel₀ _ hp.ne').symm⟩
    rwa [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]

theorem boxes_iff (o s r y eo es ey : ℝ) (ho : 0 ≤ eo) (hs : 0 ≤ es) (hy : 0 ≤ ey) :
    boxes o s r y eo es ey ↔ |y-s-5*o/139| ≤ ey+es+5*eo/139 := by
  constructor
  · rintro ⟨a,u,g,h₁,h₂,_,h₃⟩
    rw [abs_le] at h₁ h₂ h₃ ⊢
    unfold optical at h₁
    unfold sr at h₂
    unfold yb at h₃
    constructor <;> linarith
  · intro h
    obtain ⟨t,ht,eq⟩ := within_unit _ _ (by positivity) h
    obtain ⟨a,u,g,⟨h₁,h₂,h₃⟩,h₄⟩ :=
      (held_out (o+t*eo) (s+t*es) r (y-t*ey)).mpr (by linear_combination 139*eq)
    refine ⟨a,u,g,?_,?_,h₃.symm,?_⟩
    · rw [← h₁, add_sub_cancel_left, abs_mul, abs_of_nonneg ho]
      exact mul_le_of_le_one_left ho ht
    · rw [← h₂, add_sub_cancel_left, abs_mul, abs_of_nonneg hs]
      exact mul_le_of_le_one_left hs ht
    · rw [← h₄, sub_right_comm, sub_self, zero_sub, abs_neg, abs_mul, abs_of_nonneg hy]
      exact mul_le_of_le_one_left hy ht

-- The optical rate and reported error from Lange et al., Table II,
-- in units of 10^(-18) / year, treating -6.95 as fixed.
theorem optical_check :
    alpha (-6.8) = 136/139 ∧ |alpha 7.5| = 150/139 := by
  norm_num [alpha]

-- Values transcribed from the indicated subset of Martins, Table 1.
-- This is an algebraic consistency check of the table, not a significance test.
theorem retained_check :
    (0.42:ℝ) + 5*(-0.012)/139 = 1458/3475 ∧
    (0.49:ℝ)-0.42-5*(-0.012)/139 = 979/13900 ∧
    ¬ boxes (-0.012) 0.42 1.16 0.49 0 0 0 ∧
    boxes (-0.012) 0.42 1.16 0.49 0.018 0.33 0.36 := by
  rw [boxes_iff _ _ _ _ 0 0 0 le_rfl le_rfl le_rfl,
    boxes_iff _ _ _ _ 0.018 0.33 0.36 (by norm_num) (by norm_num) (by norm_num)]
  norm_num
end ClockSpectra
