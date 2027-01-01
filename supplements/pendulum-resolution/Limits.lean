import ClosedLoop

/-! A sufficient refinement schedule for the finite pilot. The whole bank is
rounded afresh at each depth. Addition of the decoded complex terms is exact. -/
noncomputable section
namespace ArmPlan
open Filter Okham.Eta
open scoped Topology

def depth (k : ℕ) := 2*k+1
def stepSize (k : ℕ) := ((2:ℝ)^(depth k))⁻¹
def lastHeight (s : ℂ) (k : ℕ) := (ArmCube.point s (count k-1)).2

/-- The absolute resolution of each arm tends to zero. -/
theorem step_limit : Tendsto stepSize atTop (𝓝 0) := by
  have grow : Tendsto depth atTop atTop := by
    refine tendsto_atTop_mono (f := id) ?_ tendsto_id
    intro k
    unfold depth
    simp only [id_eq]
    omega
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp grow
  unfold stepSize
  simpa only [Function.comp_def, one_div, inv_pow] using h

/-- The total deterministic grid bound is exactly 2^(-k), even when
the errors in all arms point in the same direction. -/
theorem grid_limit : Tendsto (fun k => grid k (depth k)) atTop (𝓝 0) := by
  simp only [grid, count, depth, dyadic_budget]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- At fixed s the multiplier converting the last sampled height into
the tail bound is strictly positive in the open right half-plane. -/
theorem last_limit {s : ℂ} (hs : 0 < s.re) : Tendsto (lastHeight s) atTop (𝓝 0) := by
  let c := factor (ArmCube.point s 2).2 (phase s)
  have hc : 0 < c := by
    have hn : s ≠ 0 := by
      intro eq
      simp [eq] at hs
    simp only [c, factor, recover]
    exact div_pos (norm_pos_iff.mpr hn) (by positivity)
  have h := (dyadic_limit hs).div_const c
  rw [zero_div] at h
  apply h.congr'
  filter_upwards with k
  apply (div_eq_iff hc.ne').mpr
  rw [mul_comm]
  exact (sensed s (Nat.one_le_pow k 2 (by decide))).symm

/-- This limit concerns eta directly. No division by the zeta conversion
factor is needed, including at a zero of that factor. -/
theorem readout_limit {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun k => readout s k (depth k)) atTop (𝓝 (Okham.Eta.eta s)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_const_nhds.squeeze (dyadic_total_limit hs) (fun _ => dist_nonneg) ?_
  intro k
  dsimp only
  rw [dist_comm, dist_eq_norm]
  simpa only [grid, count, depth, dyadic_budget] using eta_bound hs k (depth k)

#print axioms step_limit
#print axioms grid_limit
#print axioms last_limit
#print axioms readout_limit
end ArmPlan
