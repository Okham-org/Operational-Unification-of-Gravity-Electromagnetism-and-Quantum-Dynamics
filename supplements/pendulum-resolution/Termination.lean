import FinitePilot
import Limits

/-! Termination with finite coordinate measurements and an unwrapped phase.
The diagonal schedule is a witness. Any cheaper passing pair can replace it. -/
noncomputable section
namespace ArmPlan
open ArmCube Okham.Eta Filter
open scoped Topology

theorem snap_limit {u : ℕ → ℝ} {a : ℝ} (h : Tendsto u atTop (𝓝 a)) :
    Tendsto (fun k => snapCoord (depth k) (u k)) atTop (𝓝 a) := by
  have t : Tendsto (fun k => snapCoord (depth k) (u k) - u k) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hh := step_limit.div_const 2
    rw [zero_div] at hh
    refine tendsto_const_nhds.squeeze hh (fun _ => dist_nonneg) ?_
    intro k
    simp only [Real.dist_eq, sub_zero, abs_sub_comm (snapCoord _ _)]
    exact snapCoord_error _ _
  simpa only [sub_add_cancel, zero_add] using! t.add h

theorem upper_limit {u : ℕ → ℝ} {a : ℝ} (h : Tendsto u atTop (𝓝 a)) :
    Tendsto (fun k => upper (depth k) (u k)) atTop (𝓝 a) := by
  simpa only [zero_div, add_zero] using! (snap_limit h).add (step_limit.div_const 2)

theorem H_limit (s : ℂ) :
    Tendsto (fun k => pilotH s (depth k)) atTop (𝓝 (point s 2).2) :=
  upper_limit (u := fun _ => (point s 2).2) tendsto_const_nhds

theorem P_limit (s : ℂ) :
    Tendsto (fun k => pilotP s (depth k)) atTop (𝓝 |phase s|) := by
  have h := snap_limit (u := fun _ => phase s) tendsto_const_nhds
  simpa only [zero_div, add_zero] using! h.abs.add (step_limit.div_const 2)

theorem delta_limit : Tendsto (fun k => delta (depth k)) atTop (𝓝 0) := by
  simpa only [mul_zero] using! step_limit.const_mul 2

variable {s : ℂ} {ε : ℝ}

theorem V_limit (hs : 0 < s.re) :
    Tendsto (fun k => pilotV s (depth k)) atTop (𝓝 (1-(2:ℂ)^(1-s))) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_const_nhds.squeeze delta_limit (fun _ => dist_nonneg) ?_
  intro k
  dsimp only
  rw [dist_comm, dist_eq_norm]
  exact finite_divisor hs _

theorem below_one (hs : 0 < s.re) : (point s 2).2 < 1 := by
  simpa only [point, Nat.cast_one, Real.one_rpow] using!
    height_decreases hs (by decide : 1 ≤ (1:ℕ)) (by decide : (1:ℕ) < 2)

theorem pilot_limit (hs : 0 < s.re) :
    Tendsto (fun k => pilotTail s k (depth k)) atTop (𝓝 0) := by
  have h := (P_limit s).div
    (tendsto_const_nhds.sub (H_limit s)) (sub_pos.mpr (below_one hs)).ne'
  simpa only [mul_zero] using! ((h.const_add 1).div_const 2).mul (upper_limit (last_limit hs))

theorem radius_limit (hs : 0 < s.re) (hd : (1-(2:ℂ)^(1-s)) ≠ 0) :
    Tendsto (fun k => radius s k (depth k)) atTop (𝓝 0) := by
  have hv := (readout_limit hs).div (V_limit hs) hd
  have hn := ((pilot_limit hs).add grid_limit).add (delta_limit.mul hv.norm)
  have hp := (norm_pos_iff.mpr hd).ne'
  simpa only [zero_mul, add_zero, zero_div] using!
    hn.div ((V_limit hs).norm.sub delta_limit) (by rwa [sub_zero])

theorem eventually_pass (hs : 0 < s.re) (hd : (1-(2:ℂ)^(1-s)) ≠ 0) (he : 0 < ε) :
    ∀ᶠ k in atTop, Pass s ε k (depth k) := by
  filter_upwards [(H_limit s).eventually (eventually_lt_nhds (below_one hs)),
    ((V_limit hs).norm.sub delta_limit).eventually (eventually_gt_nhds
      (show 0 < ‖1-(2:ℂ)^(1-s)‖ - 0 by rw [sub_zero]; exact norm_pos_iff.mpr hd)),
    (radius_limit hs hd).eventually (eventually_lt_nhds he)] with k h d r
  exact ⟨h,sub_pos.mp d,r.le⟩

theorem first_pass (hs : 0 < s.re) (hd : (1-(2:ℂ)^(1-s)) ≠ 0) (he : 0 < ε) :
    ∃ k, Pass s ε k (depth k) ∧ (∀ j < k, ¬Pass s ε j (depth j)) ∧
      ‖riemannZeta s - value s k (depth k)‖ ≤ ε := by
  classical
  have good := (eventually_pass hs hd he).exists
  have ok := Nat.find_spec good
  exact ⟨_,ok,fun _ hj => Nat.find_min good hj,(finite_safe ok).2.2⟩

theorem finite_optimum (hs : 0 < s.re) (hd : (1-(2:ℂ)^(1-s)) ≠ 0) (he : 0 < ε) :
    ∃ k b, Pass s ε k b ∧ ‖riemannZeta s - value s k b‖ ≤ ε ∧
      ∀ j c, Pass s ε j c → cost k b ≤ cost j c := by
  classical
  obtain ⟨u,ok⟩ := (eventually_pass hs hd he).exists
  have good : ∃ n : ℕ, ∃ k b, Pass s ε k b ∧ cost k b = n :=
    ⟨cost u (depth u),u,depth u,ok,rfl⟩
  obtain ⟨k,b,h,e⟩ := Nat.find_spec good
  exact ⟨k,b,h,(finite_safe h).2.2,fun j c fits =>
    e.le.trans (Nat.find_min' good ⟨j,c,fits,rfl⟩)⟩

#print axioms snap_limit
#print axioms upper_limit
#print axioms H_limit
#print axioms P_limit
#print axioms delta_limit
#print axioms V_limit
#print axioms below_one
#print axioms pilot_limit
#print axioms radius_limit
#print axioms eventually_pass
#print axioms first_pass
#print axioms finite_optimum
end ArmPlan
