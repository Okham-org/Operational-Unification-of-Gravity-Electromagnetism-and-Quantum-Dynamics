import EntropyLink
import Mathlib

/- First-order reversible work and calibrated energy exchange.
   V is a positive additive capacity, with reference unit 1.
   The interpretation as material volume is a separate assumption.
   No spatial geometry, spectral exponent or temperature law is used. -/
noncomputable section
namespace WorkRates
open Set Filter Real Topology

def entropy (σ : ℝ → ℝ) (e v : ℝ) := v * σ (e/v)

/-- A tangent to an adiabatic variation through (energy x, capacity 1).
    Positive pressure is energy delivered per unit increase in capacity. -/
def work (σ : ℝ → ℝ) (x p h : ℝ) := entropy σ (x + (-p)*h) (1+h)

structure Law (σ : ℝ → ℝ) (w a b : ℝ) : Prop where
  positive : 0 < w
  low : 0 < a
  order : a ≤ b
  regular : ∀ x ∈ Icc a b, DifferentiableAt ℝ σ x
  increasing : ∀ x ∈ Icc a b, 0 < deriv σ x
  adiabatic : ∀ x ∈ Icc a b, HasDerivAt (work σ x (w*x)) 0 0

variable {σ : ℝ → ℝ} {w a b x p : ℝ}

theorem work_identity (hd : DifferentiableAt ℝ σ x)
    (balance : HasDerivAt (work σ x p) 0 0) :
    σ x = (x + p) * deriv σ x := by
  have t := hasDerivAt_id' (0:ℝ)
  have he := (t.const_mul (-p)).const_add x
  have hv := t.const_add 1
  have hz := he.fun_div hv (by simp)
  have hs := hd.hasDerivAt.comp_of_eq 0 hz (by simp)
  have val := (hv.fun_mul hs).unique balance
  simp only [Function.comp_apply, mul_zero, add_zero, div_one, mul_one, one_mul, one_pow] at val
  linear_combination val

theorem euler (h : Law σ w a b) (hx : x ∈ Icc a b) :
    σ x = (1+w) * x * deriv σ x := by
  rw [work_identity (h.regular x hx) (h.adiabatic x hx)]
  ring

theorem pos (h : Law σ w a b) (hx : x ∈ Icc a b) : 0 < σ x := by
  have h1 := h.positive
  have h2 := h.increasing x hx
  have h3 := h.low.trans_le hx.1
  rw [euler h hx]
  positivity

def defect (σ : ℝ → ℝ) (w x : ℝ) := (1+w)*log (σ x) - log x

theorem flat (h : Law σ w a b) (hx : x ∈ Icc a b) :
    HasDerivAt (defect σ w) 0 x := by
  have h1 := h.positive
  have h2 := h.increasing x hx
  have h3 := h.low.trans_le hx.1
  have G := ((h.regular x hx).hasDerivAt.log (pos h hx).ne').const_mul (1+w)
  apply (G.fun_sub ((hasDerivAt_id' x).log h3.ne')).congr_deriv
  rw [euler h hx]
  field_simp
  ring

theorem entropy_ratio (h : Law σ w a b) :
    (1+w)*log (σ a/σ b) = log (a/b) := by
  have d := constant_of_has_deriv_right_zero
    (fun z hz => (flat h hz).continuousAt.continuousWithinAt)
    (fun z hz => (flat h (Ico_subset_Icc_self hz)).hasDerivWithinAt)
    b (right_mem_Icc.mpr h.order)
  have pa := pos h (left_mem_Icc.mpr h.order)
  have pb := pos h (right_mem_Icc.mpr h.order)
  rw [Real.log_div pa.ne' pb.ne', Real.log_div h.low.ne' (h.low.trans_le h.order).ne']
  unfold defect at d
  linear_combination -d

/-- r is local energy removed at b per unit added to a. Stability is for a
    two-sided perturbation at unit capacities. Its first-order consequence
    uses the original entropy exchange path from section 16.25. -/
theorem price {r : ℝ} (h : Law σ w a b)
    (stable : IsLocalMax (EntropyLink.path σ σ a b r) 0) :
    deriv σ a = r * deriv σ b := by
  exact sub_eq_zero.mp (stable.hasDerivAt_eq_zero (EntropyLink.derivative
    (h.regular a (left_mem_Icc.mpr h.order)).hasDerivAt
    (h.regular b (right_mem_Icc.mpr h.order)).hasDerivAt r))

theorem exchange (h : Law σ w a b) :
    (1+w)*log (deriv σ b/deriv σ a) = w*log (a/b) := by
  have A := left_mem_Icc.mpr h.order
  have B := right_mem_Icc.mpr h.order
  have s := entropy_ratio h
  have ha := h.low
  have hb := ha.trans_le h.order
  have da := h.increasing a A
  have db := h.increasing b B
  have hw := h.positive
  rw [Real.log_div (pos h A).ne' (pos h B).ne', euler h A, euler h B,
      Real.log_mul (by positivity) da.ne', Real.log_mul (by positivity) db.ne',
      Real.log_mul (by positivity) ha.ne', Real.log_mul (by positivity) hb.ne',
      Real.log_div ha.ne' hb.ne'] at s
  rw [Real.log_div db.ne' da.ne', Real.log_div ha.ne' hb.ne']
  linear_combination -s

/-- f,g are continuous probe energy laws, additive in signed frequency.
At ν,μ the cycle counts agree on increments A,B. The same energy price
r holds for that mode as in the reversible exchange. -/
structure Carrier (A B r : ℝ) where
  f : ℝ →+ ℝ
  g : ℝ →+ ℝ
  cont_f : Continuous f
  cont_g : Continuous g
  common : f 1 = g 1
  nonzero : f 1 ≠ 0
  ν : ℝ
  μ : ℝ
  freq : 0 < ν
  cycles : ν*A = μ*B
  energy : r * f ν = g μ

variable {A B r : ℝ}

theorem calibrated (P : Carrier A B r) : r * B = A := by
  have h := P.energy
  have fa : P.f P.ν = P.ν * P.f 1 := by
    simpa [smul_eq_mul] using map_real_smul P.f P.cont_f P.ν 1
  have gb : P.g P.μ = P.μ * P.g 1 := by
    simpa [smul_eq_mul] using map_real_smul P.g P.cont_g P.μ 1
  rw [fa, gb, ← P.common, ← mul_assoc] at h
  have rm := mul_right_cancel₀ P.nonzero h
  apply mul_left_cancel₀ P.freq.ne'
  rw [← mul_assoc, mul_comm P.ν, rm, ← P.cycles]

theorem finite_log (h : Law σ w a b)
    (stable : IsLocalMax (EntropyLink.path σ σ a b r) 0)
    (ca : 0 < A) (_cb : 0 < B) (P : Carrier A B r) :
    (1+w)*log (B/A) = w*log (a/b) := by
  have da := h.increasing a (left_mem_Icc.mpr h.order)
  have heal : B/A = deriv σ b / deriv σ a := by
    rw [div_eq_div_iff ca.ne' da.ne', price h stable, ← calibrated P]
    ring
  rw [heal]
  exact exchange h

theorem finite_law (h : Law σ w a b)
    (stable : IsLocalMax (EntropyLink.path σ σ a b r) 0)
    (ca : 0 < A) (cb : 0 < B) (P : Carrier A B r) :
    B/A = (a/b) ^ (w/(1+w)) := by
  have hw := h.positive
  have pos := div_pos h.low (h.low.trans_le h.order)
  apply Real.log_injOn_pos (div_pos cb ca) (Real.rpow_pos_of_pos pos _)
  change log (B/A) = log ((a/b) ^ (w/(1+w)))
  rw [Real.log_rpow pos, div_mul_eq_mul_div, eq_div_iff (by positivity), mul_comm]
  exact finite_log h stable ca cb P

theorem inverse (h : Law σ w a b)
    (stable : IsLocalMax (EntropyLink.path σ σ a b r) 0)
    (ca : 0 < A) (cb : 0 < B) (P : Carrier A B r) (diff : a < b) :
    w = log (B/A) / (log (a/b) - log (B/A)) := by
  have eq := finite_log h stable ca cb P
  have nl := Real.log_neg (div_pos h.low (h.low.trans_le h.order))
      ((div_lt_one (h.low.trans_le h.order)).mpr diff)
  have nz : log (a/b) - log (B/A) ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he] at eq nl
    linarith
  rw [eq_div_iff nz]
  linear_combination -eq

/-- Composition along measured paths adds no new calibration. -/
theorem compose {I : Type*} {E : I → I → ℝ → Prop} {ρ : I → ℝ}
    (hp : ∀ i, 0 < ρ i) (hpE : TransportRates.Positive E)
    (link : ∀ i j r, E i j r → (1+w)*log r = w*log (ρ i/ρ j))
    {i j : I} (path : TransportRates.Walk E i j r) :
    (1+w)*log r = w*log (ρ i/ρ j) := by
  induction path with
  | here => simp [div_self (hp i).ne']
  | @step j k u v p e ih =>
    have t := link j k v e
    rw [log_mul (TransportRates.walk_positive hpE p).ne' (hpE j k v e).ne',
        mul_add, ih, t, log_div (hp i).ne' (hp j).ne', log_div (hp j).ne' (hp k).ne',
        log_div (hp i).ne' (hp k).ne']
    ring

#print axioms work_identity
#print axioms euler
#print axioms pos
#print axioms flat
#print axioms entropy_ratio
#print axioms price
#print axioms exchange
#print axioms calibrated
#print axioms finite_log
#print axioms finite_law
#print axioms inverse
#print axioms compose
end WorkRates
