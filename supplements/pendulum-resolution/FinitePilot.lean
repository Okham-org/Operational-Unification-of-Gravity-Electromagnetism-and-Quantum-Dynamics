import ClosedLoop
import Probe
import Ratio

/-! A finite pilot and a post-measurement stopping rule. The controller reads
only snapped data. Decoding, arithmetic and comparisons are ideal. -/
noncomputable section
namespace ArmPlan
open ArmCube Okham.Eta

def upper (b : ℕ) (x : ℝ) := snapCoord b x + ((2:ℝ)^b)⁻¹/2
def upperAbs (b : ℕ) (x : ℝ) := |snapCoord b x| + ((2:ℝ)^b)⁻¹/2
def pilotH (s : ℂ) (b : ℕ) := upper b (point s 2).2
def pilotP (s : ℂ) (b : ℕ) := upperAbs b (phase s)
def pilotL (s : ℂ) (k b : ℕ) := upper b (point s (count k-1)).2
def pilotV (s : ℂ) (b : ℕ) := divisor (decode (snap b (point s 2)))
def delta (b : ℕ) : ℝ := 2 * ((2:ℝ)^b)⁻¹
def pilotTail (s : ℂ) (k b : ℕ) :=
  ((1 + pilotP s b / (1 - pilotH s b))/2) * pilotL s k b
def value (s : ℂ) (k b : ℕ) := readout s k b / pilotV s b
def radius (s : ℂ) (k b : ℕ) :=
  (pilotTail s k b + grid k b + delta b * ‖value s k b‖) / (‖pilotV s b‖ - delta b)
def Pass (s : ℂ) (ε : ℝ) (k b : ℕ) :=
  pilotH s b < 1 ∧ delta b < ‖pilotV s b‖ ∧ radius s k b ≤ ε

theorem finite_tail {s : ℂ} {b : ℕ} (k : ℕ) (h : pilotH s b < 1) :
    0 < s.re ∧ tailRadius s (2^k) ≤ pilotTail s k b :=
  probe_measured (s := s) (Nat.one_le_pow k 2 (by decide)) (snapCoord_error b _) h
    (snapCoord_error b _) (snapCoord_error b _)

theorem finite_divisor {s : ℂ} (hs : 0 < s.re) (b : ℕ) :
    ‖(1-(2:ℂ)^(1-s)) - pilotV s b‖ ≤ delta b := by
  rw [← from_two, pilotV, divisor, divisor, sub_sub_sub_cancel_left, ← mul_sub,
    norm_mul, show ‖(2:ℂ)‖ = 2 by simp, norm_sub_rev]
  exact mul_le_mul_of_nonneg_left (snap_point b hs (by decide : 1 ≤ (2:ℕ))) (by norm_num)

theorem finite_safe {s : ℂ} {ε : ℝ} {k b : ℕ} (ok : Pass s ε k b) :
    0 < s.re ∧ (1-(2:ℂ)^(1-s)) ≠ 0 ∧ ‖riemannZeta s - value s k b‖ ≤ ε := by
  obtain ⟨hh,hv,he⟩ := ok
  obtain ⟨hs,ht⟩ := finite_tail k hh
  have hdv := finite_divisor hs b
  have hd := (divisor_margin hdv hv).2.2.1
  have h1 : s ≠ 1 := by
    rintro rfl
    simp at hd
  have hx := (eta_bound hs k b).trans (add_le_add ht le_rfl)
  have hz := (ratio_error hx hdv hv).trans he
  rw [eta_eq hs h1, mul_comm, mul_div_cancel_right₀ _ hd] at hz
  exact ⟨hs,hd,hz⟩

#print axioms finite_tail
#print axioms finite_divisor
#print axioms finite_safe
end ArmPlan
