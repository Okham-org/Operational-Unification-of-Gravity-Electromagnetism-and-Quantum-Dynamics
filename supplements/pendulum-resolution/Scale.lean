import TailBound

/-! Dyadic refinement for the alternating series on Re s > 0.
Roundoff below is a hypothesis on each decoded complex arm. The addition
of the decoded arms is exact. No independence of the errors is required. -/
noncomputable section
namespace Okham.Eta
open Filter Finset
open scoped Topology

variable {s : ℂ} {ε : ℝ}

/-- The radius contracts at least geometrically when the pair count doubles. -/
theorem dyadic_step (hs : 0 < s.re) (k : ℕ) :
    tailRadius s (2^(k+1)) ≤ (2:ℝ)^(-s.re) * tailRadius s (2^k) := by
  have hk : (1:ℝ) ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have hp : 0 < 2*(2:ℝ)^k-1 := by linarith
  have h := Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num : (0:ℝ) < 2) hp)
    (show 2*(2*(2:ℝ)^k-1) ≤ 2*(2:ℝ)^(k+1)-1 by rw [pow_succ]; linarith)
    (neg_nonpos.mpr hs.le)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le] at h
  unfold tailRadius
  push_cast
  rw [mul_left_comm ((2:ℝ)^(-s.re))]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem dyadic_geometric (hs : 0 < s.re) (k : ℕ) :
    tailRadius s (2^k) ≤ ((2:ℝ)^(-s.re))^k * tailRadius s 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine (dyadic_step hs k).trans ?_
    rw [pow_succ' ((2:ℝ)^(-s.re)), mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (by positivity)

theorem dyadic_limit (hs : 0 < s.re) :
    Tendsto (fun k : ℕ => tailRadius s (2^k)) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ (2:ℝ)^(-s.re))
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hs))).mul_const
      (tailRadius s 1)
  rw [zero_mul] at h
  refine tendsto_const_nhds.squeeze h ?_ (dyadic_geometric hs)
  intro k
  have hk : (1:ℝ) ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  unfold tailRadius
  push_cast
  exact mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)

theorem dyadic_tolerance (hs : 0 < s.re) (hε : 0 < ε) :
    ∃ k : ℕ, tailRadius s (2^k) < ε :=
  ((dyadic_limit hs).eventually (eventually_lt_nhds hε)).exists

/-- Twice 2^k arms and b = 2k + 1 bits in the absolute per-arm error bound. -/
theorem dyadic_budget (k : ℕ) :
    ((2*2^k : ℕ) : ℝ) * ((2:ℝ)^(2*k+1))⁻¹ = (1/2:ℝ)^k := by
  push_cast
  rw [show 2*k+1 = k+k+1 by omega, pow_succ, pow_add, one_div, inv_pow]
  field_simp

theorem dyadic_total_limit (hs : 0 < s.re) :
    Tendsto (fun k : ℕ => tailRadius s (2^k) + (1/2:ℝ)^k) atTop (𝓝 0) := by
  simpa only [add_zero] using (dyadic_limit hs).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))

theorem dyadic_total_tolerance (hs : 0 < s.re) (hε : 0 < ε) :
    ∃ k : ℕ, tailRadius s (2^k) + (1/2:ℝ)^k < ε :=
  ((dyadic_total_limit hs).eventually (eventually_lt_nhds hε)).exists

/-- Deterministic errors of the decoded complex terms can all align. -/
theorem uniform_arm_error (s : ℂ) (M : ℕ) (u : ℕ → ℂ)
    (hu : ∀ i < M, ‖arm s i - u i‖ ≤ ε) :
    ‖(∑ i ∈ range M, arm s i) - ∑ i ∈ range M, u i‖ ≤ (M:ℝ) * ε := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  simpa only [card_range, nsmul_eq_mul] using
    sum_le_card_nsmul (range M) (fun i => ‖arm s i - u i‖) ε
      (fun i hi => hu i (mem_range.mp hi))

theorem dyadic_error (hs : 0 < s.re) (k : ℕ) (u : ℕ → ℂ)
    (hu : ∀ i < 2*2^k, ‖arm s i - u i‖ ≤ ((2:ℝ)^(2*k+1))⁻¹) :
    ‖eta s - ∑ i ∈ range (2*2^k), u i‖ ≤ tailRadius s (2^k) + (1/2:ℝ)^k := by
  have he := uniform_arm_error s (2*2^k) u hu
  rw [dyadic_budget] at he
  have h := dist_triangle (eta s) (∑ i ∈ range (2*2^k), arm s i)
    (∑ i ∈ range (2*2^k), u i)
  simp only [dist_eq_norm] at h
  exact h.trans (add_le_add (even_tail_tighter hs (Nat.one_le_pow k 2 (by decide))) he)

#print axioms dyadic_step
#print axioms dyadic_geometric
#print axioms dyadic_limit
#print axioms dyadic_tolerance
#print axioms dyadic_budget
#print axioms dyadic_total_limit
#print axioms dyadic_total_tolerance
#print axioms uniform_arm_error
#print axioms dyadic_error
end Okham.Eta
