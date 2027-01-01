import Termination

/-! A necessary condition for passing. A coarse measurement can eliminate
an entire arm count or several bit depths without summing the bank. -/
noncomputable section
namespace ArmPlan
open ArmCube

def lower (r : ℕ) (x : ℝ) := snapCoord r x - ((2:ℝ)^r)⁻¹/2

theorem upper_bounds (b : ℕ) (x : ℝ) : lower b x ≤ x ∧ x ≤ upper b x := by
  obtain ⟨hl,hu⟩ := abs_le.mp (snapCoord_error b x)
  unfold lower upper
  constructor <;> linarith

theorem necessary {s : ℂ} {ε : ℝ} {k b : ℕ} (he : 0 < ε) (ok : Pass s ε k b) (r : ℕ) :
    lower r (lastHeight s k)/2 + grid k b ≤ ε * (‖pilotV s r‖ + delta r) := by
  obtain ⟨hs,_,_⟩ := finite_safe ok
  obtain ⟨hh,hv,hr⟩ := ok
  have hp : 0 ≤ pilotP s b := by unfold pilotP upperAbs; positivity
  have hf := div_nonneg hp (sub_pos.mpr hh).le
  have ht : 0 ≤ lastHeight s k := by
    have hc : 1 ≤ count k - 1 := by
      have h := Nat.one_le_pow k 2 (by decide)
      unfold count
      omega
    exact (on_boundary hs hc).2.1.le
  have hL : lastHeight s k ≤ pilotL s k b := (upper_bounds b _).2
  have hT : lower r (lastHeight s k)/2 ≤ pilotTail s k b := by
    have h := mul_nonneg hf (ht.trans hL)
    unfold pilotTail
    linarith [(upper_bounds r (lastHeight s k)).1]
  have hV := (divisor_margin (finite_divisor hs b) hv).2.1
  have hv' : ‖1-(2:ℂ)^(1-s)‖ ≤ ‖pilotV s r‖ + delta r := by
    have h := norm_le_insert (pilotV s r) (1-(2:ℂ)^(1-s))
    rw [norm_sub_rev (pilotV s r)] at h
    exact h.trans (add_le_add le_rfl (finite_divisor hs r))
  have hd : 0 ≤ delta b := by unfold delta; positivity
  unfold radius at hr
  have hh' := (div_le_iff₀ (sub_pos.mpr hv)).mp hr
  exact (add_le_add hT le_rfl).trans
    ((le_add_of_nonneg_right (mul_nonneg hd (norm_nonneg _))).trans
      (hh'.trans (mul_le_mul_of_nonneg_left (hV.trans hv') he.le)))

theorem finite_cost {k b c : ℕ} (h : cost k b ≤ c) : k < c ∧ b < c := by
  have hm : k < count k := by
    have ht := Nat.lt_two_pow_self (n := k)
    unfold count
    omega
  unfold cost at h
  have hc := (Nat.le_mul_of_pos_right (count k) (Nat.succ_pos b)).trans h
  have hb := (Nat.le_mul_of_pos_left (b+1) (show 0 < count k by omega)).trans h
  omega

#print axioms upper_bounds
#print axioms necessary
#print axioms finite_cost
end ArmPlan
