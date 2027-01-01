import Eta

/-! Effective bounds for the even pendulum truncation on Re s > 0.
The complex estimate is for eta itself. Zeta requires a nonzero factor. -/
noncomputable section
namespace Okham.Eta
open Filter Set Finset
open scoped Topology

theorem power_gap {a x y : ℝ} (ha : 0 < a) (hx : 0 < x) (hxy : x < y) :
    (y - x) * a * y ^ (-a - 1) ≤ x ^ (-a) - y ^ (-a) := by
  have hd : ∀ t : ℝ, x ≤ t → HasDerivAt (fun z : ℝ => z ^ (-a))
      (-a * t ^ (-a - 1)) t :=
    fun _ ht => Real.hasDerivAt_rpow_const (Or.inl (hx.trans_le ht).ne')
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => z ^ (-a))
      (fun z => -a * z ^ (-a - 1)) hxy
      (fun _ hz => (hd _ hz.1).continuousAt.continuousWithinAt)
      (fun _ hz => hd _ hz.1.le)
  have he' := (eq_div_iff (sub_pos.mpr hxy).ne').mp he
  have h := Real.rpow_le_rpow_of_nonpos (hx.trans ht.1) ht.2.le
    (by linarith : -a - 1 ≤ 0)
  calc
    _ ≤ (y - x) * a * t ^ (-a - 1) :=
      mul_le_mul_of_nonneg_left h (mul_pos (sub_pos.mpr hxy) ha).le
    _ = _ := by linarith

theorem pair_gap {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : 1 ≤ n) :
    ‖pair n s‖ ≤ ‖s‖ / s.re * (n:ℝ) ^ (-s.re) -
                   ‖s‖ / s.re * (↑(n+1 : ℕ) : ℝ) ^ (-s.re) := by
  have h := power_gap hs (show (0:ℝ) < n by positivity)
    (show (n:ℝ) < ↑(n+1 : ℕ) by exact_mod_cast n.lt_succ_self)
  rw [Nat.cast_add_one, add_sub_cancel_left, one_mul] at h
  refine (pair_bound n hs le_rfl le_rfl).trans ?_
  rw [Nat.cast_add_one, ← mul_sub]
  have z := mul_le_mul_of_nonneg_left h (div_nonneg (norm_nonneg s) hs.le)
  rwa [← mul_assoc, div_mul_cancel₀ _ hs.ne'] at z

theorem tail_by_gap {s : ℂ} (hs : 0 < s.re) (N : ℕ) (B : ℕ → ℝ)
    (pos : ∀ n ≥ N, 0 ≤ B n) (gap : ∀ n ≥ N, ‖pair n s‖ ≤ B n - B (n+1)) :
    ‖eta s - ∑ i ∈ range (2*N), arm s i‖ ≤ B N := by
  rw [even_partial]
  refine le_of_tendsto (((pair_summable hs).hasSum.tendsto_sum_nat.sub_const
    (∑ i ∈ range N, pair i s)).norm) ?_
  filter_upwards [eventually_ge_atTop N] with m hm
  refine le_trans ?_ (sub_le_self (B N) (pos m hm))
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_range_succ, add_sub_right_comm]
    exact (norm_add_le _ _).trans ((add_le_add ih (gap m hm)).trans (by linarith))

theorem even_tail {s : ℂ} (hs : 0 < s.re) {N : ℕ} (hN : 1 ≤ N) :
    ‖eta s - ∑ i ∈ range (2*N), arm s i‖ ≤ ‖s‖ / s.re * (N:ℝ) ^ (-s.re) :=
  tail_by_gap hs N (fun n => ‖s‖ / s.re * (n:ℝ) ^ (-s.re))
    (fun _ _ => by positivity) (fun _ hn => pair_gap hs (hN.trans hn))

/-- Keep the actual left endpoint of the pair when estimating the derivative. -/
theorem pair_left {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ‖pair n s‖ ≤ ‖s‖ * (2*(n:ℝ)+1) ^ (-s.re-1) := by
  let l : ℝ := ↑(2*n+1 : ℕ)
  let r : ℝ := ↑(2*n+2 : ℕ)
  have hl : 0 < l := by unfold l; positivity
  have hr : r - l = 1 := by unfold r l; push_cast; ring
  have hder : ∀ x ∈ Icc l r, HasDerivWithinAt (fun y : ℝ => (y : ℂ) ^ (-s))
      (-s * (x : ℂ) ^ (-s - 1)) (Icc l r) x := by
    intro x hx
    exact (hasDerivAt_ofReal_cpow_const (hl.trans_le hx.1).ne'
      (neg_ne_zero.mpr (Complex.ne_zero_of_re_pos hs))).hasDerivWithinAt
  have hb : ∀ x ∈ Ico l r, ‖-s * (x : ℂ) ^ (-s - 1)‖ ≤
      ‖s‖ * l ^ (-s.re-1) := by
    intro x hx
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (hl.trans_le hx.1),
      Complex.sub_re, Complex.neg_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hl hx.1
      (by linarith : -s.re - 1 ≤ 0)) (norm_nonneg _)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hder hb r
    (right_mem_Icc.mpr (by linarith : l ≤ r))
  rw [hr, mul_one, norm_sub_rev] at h
  have hh : ‖pair n s‖ ≤ ‖s‖ * l ^ (-s.re-1) := by
    simpa only [pair, r, l, Complex.ofReal_natCast] using h
  rwa [show l = 2*(n:ℝ)+1 by unfold l; push_cast; ring] at hh

def tailRadius (s : ℂ) (N : ℕ) : ℝ :=
  ‖s‖ / (2*s.re) * (2*(N:ℝ)-1) ^ (-s.re)

theorem even_tail_tighter {s : ℂ} (hs : 0 < s.re) {N : ℕ} (hN : 1 ≤ N) :
    ‖eta s - ∑ i ∈ range (2*N), arm s i‖ ≤ tailRadius s N := by
  have pos (n : ℕ) (hn : N ≤ n) : 0 < 2*(n:ℝ)-1 := by
    have hh : (1:ℝ) ≤ n := by exact_mod_cast hN.trans hn
    linarith
  refine tail_by_gap hs N (tailRadius s) ?_ ?_
  · intro n hn
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (pos n hn).le _)
  · intro n hn
    have h := power_gap hs (pos n hn) (show 2*(n:ℝ)-1 < 2*(n:ℝ)+1 by linarith)
    rw [show 2*(n:ℝ)+1-(2*(n:ℝ)-1) = 2 by ring] at h
    refine (pair_left hs n).trans ?_
    unfold tailRadius
    rw [Nat.cast_add_one, show 2*((n:ℝ)+1)-1 = 2*(n:ℝ)+1 by ring, ← mul_sub]
    have h2 : 0 < 2*s.re := by positivity
    have z := mul_le_mul_of_nonneg_left h (div_nonneg (norm_nonneg s) h2.le)
    rwa [← mul_assoc, div_mul_cancel₀ _ h2.ne'] at z

/-- A strict separation from the truncation disk excludes a zeta zero at s.
The converse is not asserted. -/
theorem excludes_zero {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1)
    {N : ℕ} (hN : 1 ≤ N)
    (sep : tailRadius s N < ‖∑ i ∈ range (2*N), arm s i‖) : riemannZeta s ≠ 0 := by
  intro hz
  have h := even_tail_tighter hs hN
  rw [eta_eq hs h1, hz, mul_zero, zero_sub, norm_neg] at h
  exact (not_lt.mpr h) sep

#print axioms pair_left
#print axioms even_tail_tighter
#print axioms excludes_zero
#print axioms power_gap
#print axioms pair_gap
#print axioms tail_by_gap
#print axioms even_tail
end Okham.Eta
