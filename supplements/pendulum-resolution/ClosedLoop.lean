import Plan
import Grid

/-! A selected uniform grid is applied to every term, including earlier ones.
The resulting complex sum and division are evaluated exactly here. -/
noncomputable section
namespace ArmPlan
open ArmCube ArmCalculator Okham.Eta Finset

def rounded (s : ℂ) (b i : ℕ) :=
  (-1:ℂ)^i * decode (snap b (point s (i+1)))

def readout (s : ℂ) (k b : ℕ) := ∑ i ∈ range (count k), rounded s b i

def estimate (s : ℂ) (k b : ℕ) :=
  readout s k b / divisor (decode (point s 2))

variable {s : ℂ} {ε : ℝ}

theorem arm_error (hs : 0 < s.re) (b i : ℕ) :
    ‖arm s i - rounded s b i‖ ≤ ((2:ℝ)^b)⁻¹ := by
  rw [eta_arm, rounded, ← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact snap_point b hs (Nat.succ_pos i)

theorem measured (hs : 0 < s.re) (k b : ℕ) :
    ‖output (bank s (2*2^k)) - readout s k b‖ ≤ grid k b := by
  rw [bank_correct]
  exact uniform_arm_error s (count k) (rounded s b) (fun i _ => arm_error hs b i)

theorem eta_bound (hs : 0 < s.re) (k b : ℕ) :
    ‖eta s - readout s k b‖ ≤ tailRadius s (2^k) + grid k b :=
  combined_error hs (Nat.one_le_pow k 2 (by decide)) _ _ (measured hs k b)

theorem certified (hs : 0 < s.re) (h1 : s ≠ 1) (hd : (1-(2:ℂ)^(1-s)) ≠ 0)
    {k b : ℕ} (ok : Fits s ε k b) : ‖riemannZeta s - estimate s k b‖ ≤ ε := by
  rw [estimate, from_two]
  exact (zeta_error hs h1 (Nat.one_le_pow k 2 (by decide)) _ _ (measured hs k b) hd).trans
    ((div_le_iff₀ (norm_pos_iff.mpr hd)).mpr ok)

theorem closed_loop (hs : 0 < s.re) (h1 : s ≠ 1) (hd : (1-(2:ℂ)^(1-s)) ≠ 0)
    (he : 0 < ε) :
    ∃ k b, Test (point s 2).2 (phase s) (decode (point s 2)) (point s (count k-1)).2 ε k b ∧
      ‖riemannZeta s - estimate s k b‖ ≤ ε ∧
      ∀ j c, Fits s ε j c → cost k b ≤ cost j c := by
  obtain ⟨k,b,h,minimal⟩ := optimum hs he hd
  exact ⟨k,b,(test_iff _ _ _ _).mpr h,certified hs h1 hd h,minimal⟩

#print axioms arm_error
#print axioms measured
#print axioms eta_bound
#print axioms certified
#print axioms closed_loop
end ArmPlan
