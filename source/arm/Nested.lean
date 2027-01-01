import Calculator
import TailBound
import CubeProduct

/-! Plug the alternating arm series into the same calculus. The coordinate
and summation error budget must be supplied separately from truncation. -/
noncomputable section
namespace ArmCalculator
open ArmCube ArmSquare ArmFeedback Okham.Eta Finset

def term (s : ℂ) (i : ℕ) : Signal :=
  combine (input ((-1 : ℝ)^i) 0)
    (input (point s (i+1)).2 (-s.im * Real.log ((i+1 : ℕ) : ℝ)))

def bank (s : ℂ) : ℕ → List Signal
  | 0 => []
  | n+1 => bank s n ++ [term s n]

theorem term_correct (s : ℂ) (i : ℕ) : read (term s i) = arm s i := by
  rw [term, combine_law, real_input, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one, eta_arm]
  rfl

theorem bank_correct (s : ℂ) (n : ℕ) :
    output (bank s n) = ∑ i ∈ range n, arm s i := by
  induction n with
  | zero => simp [bank, output]
  | succ n ih =>
    rw [bank, append_law, ih, output, output, term_correct, add_zero, sum_range_succ]

theorem nested (s : ℂ) (n : ℕ) (xs ys : List Signal) :
    output (distribute (bank s n ++ xs) ys) =
      ((∑ i ∈ range n, arm s i) + output xs) * output ys := by
  rw [product_law, append_law, bank_correct]

theorem exact_truncation {s : ℂ} (hs : 0 < s.re) {N : ℕ} (hn : 1 ≤ N) :
    ‖eta s - output (bank s (2*N))‖ ≤ tailRadius s N := by
  rw [bank_correct]
  exact even_tail_tighter hs hn

theorem combined_error {s : ℂ} (hs : 0 < s.re) {N : ℕ} (hn : 1 ≤ N)
    (v : ℂ) (δ : ℝ) (measurement : ‖output (bank s (2*N)) - v‖ ≤ δ) :
    ‖eta s - v‖ ≤ tailRadius s N + δ := by
  exact (norm_sub_le_norm_sub_add_norm_sub _ (output (bank s (2*N))) _).trans
    (add_le_add (exact_truncation hs hn) measurement)

theorem zeta_error {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1)
    {N : ℕ} (hn : 1 ≤ N) (v : ℂ) (δ : ℝ)
    (measurement : ‖output (bank s (2*N)) - v‖ ≤ δ)
    (hd : (1 - (2 : ℂ) ^ (1-s)) ≠ 0) :
    ‖riemannZeta s - v / (1 - (2 : ℂ) ^ (1-s))‖ ≤
      (tailRadius s N + δ) / ‖1 - (2 : ℂ) ^ (1-s)‖ := by
  have bound := combined_error hs hn v δ measurement
  rw [eta_eq hs h1, mul_comm] at bound
  rw [← mul_div_cancel_right₀ (riemannZeta s) hd, ← sub_div, norm_div]
  exact div_le_div_of_nonneg_right bound (norm_nonneg _)

#print axioms term_correct
#print axioms bank_correct
#print axioms nested
#print axioms exact_truncation
#print axioms combined_error
#print axioms zeta_error
end ArmCalculator
