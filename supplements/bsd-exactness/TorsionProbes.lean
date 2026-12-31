import Readout
import HiddenKernel

/-! A real polynomial response of any finite difference degree is blind
to each torsion direction. No projection hypothesis is needed here. -/
noncomputable section
namespace TorsionProbes
open DimensionModels ArithmeticSide HiddenKernel
variable {G : Type*} [AddCommGroup G]

def delta (h : G → ℝ) (t x : G) := h (x+t) - h x

def diff (h : G → ℝ) (t : G) : ℕ → G → ℝ
  | 0 => h
  | k+1 => delta (diff h t k) t

theorem orbit (h : G → ℝ) (t : G) (flat : ∀ x, delta (delta h t) t x = 0)
    (x : G) (n : ℕ) :
    delta h t (x + n • t) = delta h t x ∧
    h (x + n • t) = h x + (n : ℝ) * delta h t x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ← add_assoc, Nat.cast_succ]
    constructor
    · exact (sub_eq_zero.mp (flat (x + n • t))).trans ih.1
    · have step : h (x + n • t + t) - h (x + n • t) = delta h t x := ih.1
      linarith [ih.2]

theorem periodic_flat {h : G → ℝ} {t : G} {n : ℕ}
    (hn : 0 < n) (ht : n • t = 0) (flat : ∀ x, delta (delta h t) t x = 0) :
    ∀ x, delta h t x = 0 := by
  intro x
  have jump := (orbit h t flat x n).2
  rw [ht, add_zero] at jump
  have z : (n : ℝ) * delta h t x = 0 := by linarith
  exact (mul_eq_zero.mp z).resolve_left (by positivity)

theorem periodic_vanish {h : G → ℝ} {t : G} {n : ℕ}
    (hn : 0 < n) (ht : n • t = 0) (k : ℕ)
    (polynomial : ∀ x, diff h t (k+1) x = 0) : ∀ x, h (x+t) = h x := by
  induction k with
  | zero => exact fun x => sub_eq_zero.mp (polynomial x)
  | succ k ih => exact ih (periodic_flat (h := diff h t k) hn ht polynomial)

/-- Only the repeated direction t is needed. No parity or base value is assumed. -/
theorem stationary_invisible (h : G → ℝ) {t : G} {n : ℕ}
    (hn : 0 < n) (ht : n • t = 0)
    (bg : ∀ x, mixed h (x+t) t t = mixed h x t t) :
    ∀ x, h (x+t) = h x := by
  apply periodic_vanish hn ht 2
  intro x
  have e := bg x
  simp only [diff, delta, mixed] at e ⊢
  linarith

theorem silent_shift {a : Account G} (ha : Laws a)
    (bg : ∀ q x y, mixed a.memory q x y = mixed a.memory 0 x y)
    {t : G} {n : ℕ} (hn : 0 < n) (ht : n • t = 0) (x : G) :
    ¬ a.detected x (x+t) ∧ ¬ a.tick x (x+t) := by
  have e := stationary_invisible a.memory hn ht
    (fun q => (bg (q+t) t t).trans (bg q t t).symm) x
  have d : ¬ a.detected x (x+t) := fun h => (ha.identification _ _ h).2.2 e.symm
  exact ⟨d,fun h => d (ha.relational _ _ h)⟩

/-- On a product with a finite hidden plane, stationary mixed
interactions force factorization even for readings defined on the full product. -/
theorem factors {n : ℕ} [NeZero n] (h : G × Hidden n → ℝ)
    (bg : ∀ q x y, mixed h q x y = mixed h 0 x y) :
    ∃ f : G → ℝ, ∀ x k, h (x,k) = f x := by
  refine ⟨fun x => h (x,0), ?_⟩
  intro x k
  have kill : n • ((0,k) : G × Hidden n) = 0 := by
    ext <;> simp [nsmul_eq_mul]
  simpa using stationary_invisible h (NeZero.pos n) kill
    (fun q => (bg (q+(0,k)) _ _).trans (bg q _ _).symm) (x,0)

end TorsionProbes
