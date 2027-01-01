import Pulse
import WorkRates

/- Optional physical inputs. The additive response below is a hypothesis
about an independent two-component instrument, not about all clocks. -/
noncomputable section
namespace ExchangeRate
open Real Pulse

structure Response (R : ℝ →+ ℝ) (c x v : ℝ) where
  a : ℝ
  b : ℝ
  excited : a ≠ 0
  first : v*a = c*b
  second : v*b = R x * a

theorem frequency {R : ℝ →+ ℝ} (hc : Continuous R) {c x v : ℝ}
    (m : Response R c x v) : v^2 = c * R 1 * x := by
  have he : R x = x * R 1 := by
    simpa [smul_eq_mul] using map_real_smul R hc x 1
  apply mul_right_cancel₀ m.excited
  calc v^2 * m.a = v*(v*m.a) := by ring
       _ = c*(v*m.b) := by rw [m.first]; ring
       _ = c*R 1*x*m.a := by rw [m.second,he]; ring

theorem ratio {R : ℝ →+ ℝ} (hc : Continuous R) {c a b u v : ℝ}
    (m : Response R c a u) (n : Response R c b v) (hu : 0 < u) (ha : 0 < a) :
    (v/u)^2 = b/a := by
  rw [div_pow, div_eq_div_iff (pow_ne_zero 2 hu.ne') ha.ne', frequency hc m, frequency hc n]
  ring

/-- This imports the equilibrium result, with no spacetime data. -/
theorem price {σ : ℝ → ℝ} {a b w A B r : ℝ}
    (h : WorkRates.Law σ w a b) (stable : IsLocalMax (EntropyLink.path σ σ a b r) 0)
    (ca : 0 < A) (cb : 0 < B) (P : WorkRates.Carrier A B r) :
    (1+w)*log (B/A) = -w*log (b/a) := by
  have hp := h.low
  have hq := hp.trans_le h.order
  rw [WorkRates.finite_log h stable ca cb P, log_div hp.ne' hq.ne', log_div hq.ne' hp.ne']
  ring

theorem instruments {σ : ℝ → ℝ} {a b w A B r : ℝ}
    (h : WorkRates.Law σ w a b) (stable : IsLocalMax (EntropyLink.path σ σ a b r) 0)
    (ca : 0 < A) (cb : 0 < B) (P : WorkRates.Carrier A B r)
    {R : ℝ →+ ℝ} (hc : Continuous R) {c u v : ℝ}
    (m : Response R c a u) (n : Response R c b v) (hu : 0 < u)
    {t : Row} (den : t.density = b/a) (clock : t.price = B/A) (mode : t.rate = v/u)
    (signal : t.signal = (b/a)^2) : t.Calibrated w := by
  constructor
  · rw [den,clock]
    exact price h stable ca cb P
  · rw [mode,den]
    exact ratio hc m n hu h.low
  · rw [den,signal]

#print axioms frequency
#print axioms ratio
#print axioms price
#print axioms instruments
end ExchangeRate
