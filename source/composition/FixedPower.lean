import SharpFeed
import Mathlib.Analysis.Real.Sqrt

/-! Minimum reverse transmission at a given positive direct transmission.
Only the algebraic restrictions in the two-feed model are imposed. -/
noncomputable section
namespace FixedPower
open RelationalOptics ForwardLimits

def response (b t : ℝ) : ℝ := t*b^3 / (b-t+b^2*t)

def root (t : ℝ) : ℝ := 3*t / (1 + Real.sqrt (1+3*t^2))

def optimal (M t : ℝ) : ℝ := min M (root t)

def lower (M t : ℝ) : ℝ := response (optimal M t) t

theorem root_spec {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    t < root t ∧ 2*root t + t*(root t)^2 = 3*t := by
  have hs : Real.sqrt (1+3*t^2) < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith)
  have he := Real.sq_sqrt (show 0 ≤ 1+3*t^2 by positivity)
  unfold root
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_left hs ht]
  · field_simp
    linarith only [he]

theorem optimal_spec {M t : ℝ} (ht : 0 < t) (htM : t < M) (hM : M ≤ 1) :
    let a := optimal M t
    t < a ∧ a ≤ M ∧ (2*a+t*a^2 = 3*t ∨ (a = M ∧ 2*a+t*a^2 ≤ 3*t)) := by
  obtain ⟨hr,he⟩ := root_spec ht (htM.trans_le hM)
  refine ⟨lt_min htM hr, min_le_left _ _, ?_⟩
  rcases le_total (root t) M with h|h
  · left
    rwa [optimal, min_eq_right h]
  · right
    rw [optimal, min_eq_left h]
    refine ⟨rfl, ?_⟩
    linarith only [h,he,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (ht.trans htM).le h 2) ht.le]

/-- Difference after clearing the two positive denominators and cancelling t. -/
theorem gap (a b t : ℝ) :
    b^3*(a-t+a^2*t) - a^3*(b-t+b^2*t) =
      (b-a)^2*((a-t)*b+t*a+a^2*b*t) + (b-a)*(2*a+t*a^2-3*t)*(a*b) := by
  ring

/-- The branch minimizer is unique, including when it lies at the cap. -/
theorem unique_min {M t b : ℝ} (ht : 0 < t) (htb : t < b) (hbM : b ≤ M)
    (hM : M ≤ 1) (hne : b ≠ optimal M t) :
    lower M t < response b t := by
  let a := optimal M t
  obtain ⟨ha,_,he⟩ := optimal_spec ht (htb.trans_le hbM) hM
  have ha' : 0 < a := ht.trans ha
  have hb' := ht.trans htb
  have h₁ : 0 < (b-a)^2*((a-t)*b+t*a+a^2*b*t) := by
    have hd : 0 < a-t := sub_pos.mpr ha
    exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by positivity)
  have h₂ : 0 ≤ (b-a)*(2*a+t*a^2-3*t) := by
    rcases he with h|⟨h,h'⟩
    · rw [show 2*a+t*a^2-3*t = 0 from sub_eq_zero.mpr h, mul_zero]
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hbM.trans h.ge)) (sub_nonpos.mpr h')
  have hg : 0 < b^3*(a-t+a^2*t) - a^3*(b-t+b^2*t) := by
    rw [gap]
    exact add_pos_of_pos_of_nonneg h₁ (mul_nonneg h₂ (by positivity))
  change response a t < response b t
  have hd : 0 < a-t := sub_pos.mpr ha
  have hd' := sub_pos.mpr htb
  unfold response
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos ht hg]

/-- A nonzero direct reading forces t < b, including for e = 0. -/
theorem direct_lt {e z b t : ℝ} (hf : e < 1) (hz : 0 ≤ z)
    (hb : 0 ≤ b) (ht : 0 < t) (heq : t = b*pass e z) : t < b := by
  have hb' : 0 < b := hb.lt_of_ne (by intro h; rw [← h,zero_mul] at heq; exact ht.ne heq.symm)
  rw [heq]
  apply mul_lt_of_lt_one_right hb'
  unfold pass
  exact (div_lt_one (by positivity)).mpr (by linarith)

/-- Bound for a fixed branch. Since w ≥ m²z ≥ b²z we can apply the
ring floor inequality directly with b in place of m. -/
theorem fixed_branch {e z w m b t : ℝ} (he : 0 ≤ e) (hf : e < 1) (hz : 0 ≤ z)
    (hb : 0 ≤ b) (hbm : b ≤ m) (hm : m ≤ 1) (hw : m^2*z ≤ w)
    (ht : 0 < t) (heq : t = b*pass e z) :
    response b t ≤ b*pass e w := by
  have hd := sub_pos.mpr (direct_lt hf hz hb ht heq)
  have hw' := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hbm 2) hz).trans hw
  have h := stronger_floor he hf hz hb (hbm.trans hm) hw'
  rw [response, div_le_iff₀ (by positivity), heq]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg b)]

theorem reverse_bound {e z w m M b t : ℝ} (he : 0 ≤ e) (hf : e < 1)
    (hz : 0 ≤ z) (hb : 0 ≤ b) (hbm : b ≤ m) (hmM : m ≤ M) (hM : M ≤ 1)
    (hw : m^2*z ≤ w) (ht : 0 < t) (heq : t = b*pass e z) :
    lower M t ≤ b*pass e w := by
  apply le_trans _ (fixed_branch he hf hz hb hbm (hmM.trans hM) hw ht heq)
  by_cases h : b = optimal M t
  · rw [h, lower]
  · exact (unique_min ht (direct_lt hf hz hb ht heq) (hbm.trans hmM) hM h).le

/-- Exact, finite nonzero equality for every t in (0,M). -/
theorem attained {M t : ℝ} (ht : 0 < t) (htM : t < M) (hM : M ≤ 1) :
    let a := optimal M t
    let z := t / (a-t)
    t < a ∧ a ≤ M ∧ 0 < z ∧ a*pass 0 z = t ∧ a*pass 0 (a^2*z) = lower M t := by
  let a := optimal M t
  obtain ⟨ha,ha',_⟩ := optimal_spec ht htM hM
  have hd : 0 < a-t := sub_pos.mpr ha
  have hp : 0 < a := ht.trans ha
  refine ⟨ha,ha',div_pos ht hd,?_,?_⟩
  · change a*pass 0 (t / (a-t)) = t
    unfold pass
    field_simp
    ring
  · change a*pass 0 (a^2*(t / (a-t))) = response a t
    unfold pass response
    field_simp
    ring

/-- Feasible reverse readings in the inclusive algebraic domain. -/
def readings (M t : ℝ) : Set ℝ :=
  {u | ∃ e z w b m : ℝ, 0 ≤ e ∧ e < 1 ∧ 0 ≤ z ∧ 0 ≤ b ∧ b ≤ m ∧ m ≤ M ∧
                         m^2*z ≤ w ∧ t = b*pass e z ∧ u = b*pass e w}

theorem exact_minimum {M t : ℝ} (ht : 0 < t) (htM : t < M) (hM : M ≤ 1) :
    IsLeast (readings M t) (lower M t) := by
  constructor
  · obtain ⟨ha,ha',hz,he,hu⟩ := attained ht htM hM
    exact ⟨0,_,_,optimal M t,optimal M t,le_rfl,zero_lt_one,hz.le,
      (ht.trans ha).le,le_rfl,ha',le_rfl,he.symm,hu.symm⟩
  · rintro u ⟨e,z,w,b,m,he,hf,hz,hb,hbm,hmM,hw,heq,rfl⟩
    exact reverse_bound he hf hz hb hbm hmM hM hw ht heq

theorem feasible_iff {M t : ℝ} (ht : 0 < t) (hM : M ≤ 1) :
    (readings M t).Nonempty ↔ t < M := by
  constructor
  · rintro ⟨u,e,z,w,b,m,_,hf,hz,hb,hbm,hmM,_,heq,_⟩
    exact (direct_lt hf hz hb ht heq).trans_le (hbm.trans hmM)
  · intro htM
    exact ⟨_,(exact_minimum ht htM hM).1⟩

/-- Fixing the direct transmission recovers at least the uniform cubic bound. -/
theorem cubic_comparison {M t : ℝ} (ht : 0 < t) (htM : t < M) (hM : M ≤ 1) :
    SharpFeed.coefficient M * t^3 ≤ lower M t := by
  obtain ⟨ha,ha',hz,he,hu⟩ := attained ht htM hM
  have hp := ht.trans ha
  have h := SharpFeed.reverse_bound le_rfl zero_lt_one hz.le hp ha' hM le_rfl hp.le le_rfl
  rwa [he,hu] at h

theorem contact_at_cap {M t : ℝ} (ht : 0 < t) (htM : t < M) (hc : 3*M^2 < 1) :
    SharpFeed.coefficient M * t^3 = response M t ↔ 3*(1-M^2)*t = 2*M := by
  have hp := ht.trans htM
  have hd := sub_pos.mpr htM
  have hx : 0 < 1-M^2 := by linarith
  rw [SharpFeed.coefficient_formula, ite_eq_left hc, response, eq_div_iff (by positivity)]
  constructor
  · intro he
    by_contra hne
    have hg := mul_pos (mul_pos ht (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
      (show 0 < 3*(1-M^2)*t+M by positivity)
    linarith only [he,hg]
  · intro he
    have h : 0 = t*(3*(1-M^2)*t-2*M)^2*(3*(1-M^2)*t+M) := by
      rw [he, sub_self]
      ring
    linarith only [h]

/-- At every other positive direct reading the fixed-power lower bound
is strictly stronger than the best uniform cubic. -/
theorem cubic_contact {M t : ℝ} (ht : 0 < t) (htM : t < M) (hM : M ≤ 1) :
    SharpFeed.coefficient M * t^3 = lower M t ↔
      3*M^2 < 1 ∧ 3*(1-M^2)*t = 2*M := by
  obtain ⟨ha,ha',hz,he,hu⟩ := attained ht htM hM
  have hp := ht.trans ha
  constructor
  · intro h
    have hc : 3*M^2 < 1 := by
      by_contra! hge
      have hh := SharpFeed.strict_boundary le_rfl zero_lt_one hz.le hp ha' hM hge
        le_rfl hp le_rfl (by unfold pass; positivity)
      rw [he,hu] at hh
      exact hh.ne h
    have heq : optimal M t = M := by
      rcases ha'.eq_or_lt with heq|hlt
      · exact heq
      have h₁ := SharpFeed.reverse_bound le_rfl zero_lt_one hz.le hp le_rfl
        (ha'.trans hM) le_rfl hp.le le_rfl
      rw [he,hu] at h₁
      exact False.elim ((lt_of_lt_of_le (mul_lt_mul_of_pos_right
        (SharpFeed.coefficient_strict hp hlt) (pow_pos ht 3)) h₁).ne h)
    rw [lower,heq] at h
    exact ⟨hc,(contact_at_cap ht htM hc).mp h⟩
  · rintro ⟨hc,h⟩
    refine le_antisymm (cubic_comparison ht htM hM) ?_
    rw [(contact_at_cap ht htM hc).mpr h]
    by_cases hne : M = optimal M t
    · exact le_of_eq (congrArg (fun x => response x t) hne.symm)
    · exact (unique_min ht htM le_rfl hM hne).le

end FixedPower
