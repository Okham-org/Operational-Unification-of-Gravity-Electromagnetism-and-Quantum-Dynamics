import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring

/-! Classical charged scalar in an orthonormal frame of signature (-+++).
Indices on D, H, F are lower. H μ ν is Dμ Dν φ. Differentiation at
the base point uses parallel transport in the frame and the charge line.
The results are local identities of covariant jets, without quantization. -/

noncomputable section
namespace GaugeMatter
open scoped ComplexConjugate

abbrev Ix := Fin 4

def sign (μ : Ix) : ℝ := if μ = 0 then -1 else 1

structure Jet where
  φ : ℂ
  D : Ix → ℂ
  H : Ix → Ix → ℂ
  F : Ix → Ix → ℝ

def Comm (j : Jet) (q : ℝ) : Prop :=
  ∀ μ ν, j.H μ ν - j.H ν μ = -Complex.I * q * (j.F μ ν) * j.φ

def box (j : Jet) := ∑ μ, sign μ • j.H μ μ

def KG (j : Jet) (m : ℝ) : Prop := box j = (m^2) • j.φ

/-- Ordinary scalar derivatives and the potential at a normal frame point. -/
structure Data where
  φ : ℂ
  u : Ix → ℂ
  h : Ix → Ix → ℂ
  symm : ∀ μ ν, h μ ν = h ν μ
  A : Ix → ℝ
  dA : Ix → Ix → ℝ

def lift (a : Data) (q : ℝ) : Jet where
  φ := a.φ
  D μ := a.u μ - Complex.I * q * (a.A μ) * a.φ
  H μ ν := a.h μ ν - Complex.I * q * (a.dA μ ν * a.φ + a.A ν * a.u μ) -
    Complex.I * q * a.A μ * (a.u ν - Complex.I * q * a.A ν * a.φ)
  F μ ν := a.dA μ ν - a.dA ν μ

theorem commutator (a : Data) (q : ℝ) : Comm (lift a q) q := by
  intro μ ν
  simp only [lift, Complex.ofReal_sub, a.symm μ ν]
  ring

def R (x y : ℂ) := (conj x * y).re

def J (x y : ℂ) := (conj x * y).im

theorem swap (x y : ℂ) : R x y = R y x := by simp [R]; ring

theorem diagonal (x : ℂ) : R x x = ‖x‖^2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [R, Complex.normSq_apply]

def lag (j : Jet) (m : ℝ) :=
  -(∑ μ, sign μ * R (j.D μ) (j.D μ)) - m^2 * R j.φ j.φ

def current (j : Jet) (q : ℝ) (μ : Ix) :=
  -2*q*sign μ * J j.φ (j.D μ)

/-- Mixed stress tensor with upper first index. -/
def stress (j : Jet) (m : ℝ) (μ ν : Ix) :=
  2*sign μ * R (j.D μ) (j.D ν) + if μ = ν then lag j m else 0

def move (j : Jet) (z : ℂ) (u : Ix → ℂ) (t : ℝ) : Jet :=
  { j with φ := j.φ + t • z, D := fun μ => j.D μ + t • u μ }

def along (j : Jet) (μ : Ix) := move j (j.D μ) (j.H μ)

def divCurrent (j : Jet) (q : ℝ) :=
  ∑ μ, deriv (fun t => current (along j μ t) q μ) 0

def divStress (j : Jet) (m : ℝ) (ν : Ix) :=
  ∑ μ, deriv (fun t => stress (along j μ t) m μ ν) 0

theorem linear_path (x y : ℂ) : HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
  simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const y).const_add x)

theorem product (x y a b : ℂ) :
    HasDerivAt (fun t : ℝ => conj (x + t • a) * (y + t • b))
      (conj a * y + conj x * b) 0 := by
  have hc : HasDerivAt (fun t : ℝ => conj (x + t • a)) (conj a) 0 :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ (linear_path x a)
  simpa only [zero_smul,add_zero] using hc.fun_mul (linear_path y b)

theorem real_path (x y a b : ℂ) :
    HasDerivAt (fun t : ℝ => R (x + t • a) (y + t • b)) (R a y + R x b) 0 :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (product x y a b)

theorem imag_path (x y a b : ℂ) :
    HasDerivAt (fun t : ℝ => J (x + t • a) (y + t • b)) (J a y + J x b) 0 :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt _ (product x y a b)

def dLag (j : Jet) (m : ℝ) (z : ℂ) (u : Ix → ℂ) :=
  -(∑ μ, sign μ * (2 * R (u μ) (j.D μ))) - m^2 * (2 * R z j.φ)

theorem square_path (x a : ℂ) :
    HasDerivAt (fun t : ℝ => R (x + t • a) (x + t • a)) (2 * R a x) 0 := by
  rw [two_mul, swap a x]
  have h := real_path x x a a
  rw [swap a x] at h
  exact h

theorem lag_path (j : Jet) (m : ℝ) (z : ℂ) (u : Ix → ℂ) :
    HasDerivAt (fun t => lag (move j z u t) m) (dLag j m z u) 0 := by
  have hs := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun μ t => sign μ * R (j.D μ + t • u μ) (j.D μ + t • u μ))
    (A' := fun μ => sign μ * (2 * R (u μ) (j.D μ)))
    (fun μ _ => (square_path (j.D μ) (u μ)).const_mul _)
  exact hs.fun_neg.fun_sub ((square_path j.φ z).const_mul (m^2))

theorem trace_real (j : Jet) (z : ℂ) :
    R (box j) z = ∑ μ, sign μ * R (j.H μ μ) z := by
  simp only [R, box, map_sum, Finset.sum_mul, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro μ _
  simp
  ring

theorem trace_imag (j : Jet) (z : ℂ) :
    J z (box j) = ∑ μ, sign μ * J z (j.H μ μ) := by
  simp only [J, box, Finset.mul_sum, Complex.im_sum]
  apply Finset.sum_congr rfl
  intro μ _
  simp
  ring

theorem divergence_current (j : Jet) (q : ℝ) :
    divCurrent j q = -2*q * J j.φ (box j) := by
  rw [trace_imag, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro μ _
  have h : HasDerivAt (fun t => current (along j μ t) q μ)
      (-2*q*sign μ * (J (j.D μ) (j.D μ) + J j.φ (j.H μ μ))) 0 :=
    (imag_path j.φ (j.D μ) (j.D μ) (j.H μ μ)).const_mul _
  rw [h.deriv]
  simp [J]
  ring

theorem conservation (j : Jet) (q m : ℝ) (hk : KG j m) :
    divCurrent j q = 0 := by
  rw [divergence_current, hk]
  simp only [J, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem stress_path (j : Jet) (m : ℝ) (μ ν : Ix) :
    HasDerivAt (fun t => stress (along j μ t) m μ ν)
      (2*sign μ * (R (j.H μ μ) (j.D ν) + R (j.D μ) (j.H μ ν)) +
        if μ = ν then dLag j m (j.D μ) (j.H μ) else 0) 0 := by
  have h := (real_path (j.D μ) (j.D ν) (j.H μ μ) (j.H μ ν)).const_mul (2*sign μ)
  unfold stress
  by_cases e : μ = ν
  · simp only [ite_eq_left e]
    exact h.fun_add (lag_path j m (j.D μ) (j.H μ))
  · simp only [ite_eq_right e, add_zero]
    exact h

theorem force_term (j : Jet) (q : ℝ) (hc : Comm j q) (μ ν : Ix) :
    2*sign μ * R (j.D μ) (j.H μ ν) - sign μ * (2 * R (j.H ν μ) (j.D μ)) =
      -(j.F ν μ * current j q μ) := by
  have e := hc ν μ
  have eq := sub_eq_iff_eq_add.mp e
  rw [eq]
  simp [R, current, J]
  ring

theorem divergence_stress (j : Jet) (q m : ℝ) (hc : Comm j q) (ν : Ix) :
    divStress j m ν =
      2 * R (box j - (m^2) • j.φ) (j.D ν) - ∑ μ, j.F ν μ * current j q μ := by
  have residual : R (box j - (m^2) • j.φ) (j.D ν) =
      R (box j) (j.D ν) - m^2 * R (j.D ν) j.φ := by
    simp only [R, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have force : (∑ μ, 2*sign μ * R (j.D μ) (j.H μ ν)) -
      (∑ μ, sign μ * (2 * R (j.H ν μ) (j.D μ))) =
      -(∑ μ, j.F ν μ * current j q μ) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun μ _ => force_term j q hc μ ν
  unfold divStress
  simp only [(stress_path j m _ ν).deriv, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [residual, trace_real, sub_eq_add_neg, ← force]
  unfold dLag
  simp only [mul_add, Finset.sum_add_distrib, mul_assoc]
  simp only [← Finset.mul_sum]
  ring

theorem exchange (j : Jet) (q m : ℝ) (hc : Comm j q) (hk : KG j m) (ν : Ix) :
    divStress j m ν = -(∑ ρ, j.F ν ρ * current j q ρ) := by
  rw [divergence_stress j q m hc, hk, sub_self]
  simp [R]

/-- At fixed scalar and ordinary scalar derivative, perturb the potential
by a real covector. The matter action contributes minus the source. -/
theorem source (a : Data) (q m : ℝ) (b : Ix → ℝ) :
    HasDerivAt (fun t : ℝ => lag (lift { a with A := fun μ => a.A μ + t*b μ } q) m)
      (-(∑ μ, current (lift a q) q μ * b μ)) 0 := by
  let u := fun μ => -Complex.I * q * (b μ) * a.φ
  have paths : (fun t : ℝ => lag (lift { a with A := fun μ => a.A μ + t*b μ } q) m) =
      (fun t : ℝ => lag (move (lift a q) 0 u t) m) := by
    funext t
    have dd : ∀ μ, (lift { a with A := fun ν => a.A ν + t*b ν } q).D μ =
        (move (lift a q) 0 u t).D μ := by
      intro μ
      simp only [lift, move, u, Complex.ofReal_add, Complex.ofReal_mul, ← Complex.coe_smul,
        smul_eq_mul]
      ring
    simp only [lag, dd]
    simp [move, lift]
  rw [paths]
  have e : dLag (lift a q) m 0 u = -(∑ μ, current (lift a q) q μ * b μ) := by
    unfold dLag
    have zero : R 0 (lift a q).φ = 0 := by simp [R]
    rw [zero, mul_zero, mul_zero, sub_zero, neg_inj]
    apply Finset.sum_congr rfl
    intro μ _
    change sign μ * (2 * R (-Complex.I * q * (b μ) * (lift a q).φ) ((lift a q).D μ)) = _
    simp [current, R, J]
    ring
  rw [← e]
  exact lag_path _ _ _ _

def mixedD (j : Jet) (m : ℝ) (a μ ν : Ix) :=
  deriv (fun t => stress (along j a t) m μ ν) 0

def covD (j : Jet) (m : ℝ) (a μ ν : Ix) := sign μ * mixedD j m a μ ν

theorem lower_eq (j : Jet) (m : ℝ) (ν : Ix) :
    (∑ μ, sign μ * covD j m μ μ ν) = divStress j m ν := by
  apply Finset.sum_congr rfl
  intro μ _
  unfold covD mixedD sign
  split <;> simp

/-- Divergence of the real pairing of a test field with the raised
scalar derivative, evaluated using the two first jets. -/
def flux (j : Jet) (z : ℂ) (u : Ix → ℂ) :=
  ∑ μ, sign μ * deriv (fun t : ℝ => R (z + t • u μ) ((along j μ t).D μ)) 0

theorem variation (j : Jet) (m : ℝ) (z : ℂ) (u : Ix → ℂ) :
    deriv (fun t => lag (move j z u t) m) 0 + 2 * flux j z u =
      2 * R (box j - (m^2) • j.φ) z := by
  have e : flux j z u =
      (∑ μ, sign μ * R (u μ) (j.D μ)) + R (box j) z := by
    rw [trace_real, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro μ _
    have h : HasDerivAt (fun t : ℝ => R (z + t • u μ) ((along j μ t).D μ))
        (R (u μ) (j.D μ) + R z (j.H μ μ)) 0 :=
      real_path z (j.D μ) (u μ) (j.H μ μ)
    rw [h.deriv, mul_add, swap z (j.H μ μ)]
  have e₂ : R (box j - (m^2) • j.φ) z = R (box j) z - m^2 * R z j.φ := by
    simp only [R, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [(lag_path j m z u).deriv, e, e₂]
  unfold dLag
  simp only [mul_left_comm (sign _) 2, ← Finset.mul_sum]
  ring

/-- Pointwise Euler equation after separating the divergence term.
This is a local variational identity, without any boundary hypothesis. -/
theorem euler_iff (j : Jet) (m : ℝ) : KG j m ↔
    ∀ z u, deriv (fun t => lag (move j z u t) m) 0 + 2 * flux j z u = 0 := by
  simp only [variation]
  constructor
  · intro hk z u
    rw [hk, sub_self]
    simp [R]
  · intro h
    have e := h (box j - (m^2) • j.φ) 0
    rw [diagonal] at e
    simpa [KG, sub_eq_zero] using e

/-- Variation of the contravariant metric about the orthonormal frame. -/
def lagMetric (j : Jet) (m : ℝ) (k : Ix → Ix → ℝ) (t : ℝ) :=
  -(∑ μ, ∑ ν, ((if μ = ν then sign μ else 0) + t*k μ ν) * R (j.D μ) (j.D ν)) -
    m^2 * R j.φ j.φ

theorem metric_affine (j : Jet) (m : ℝ) (k : Ix → Ix → ℝ) (t : ℝ) :
    lagMetric j m k t = lag j m -
      t * ∑ μ, ∑ ν, k μ ν * R (j.D μ) (j.D ν) := by
  unfold lagMetric lag
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc, ← Finset.mul_sum]
  ring

/-- Assume the first variation of the metric volume factor. Under that
explicit assumption the density derivative is minus one half the lower
stress contracted against the inverse-metric variation. -/
theorem metric_variation (j : Jet) (m : ℝ) (k : Ix → Ix → ℝ)
    (vol : ℝ → ℝ) (h0 : vol 0 = 1)
    (hv : HasDerivAt vol (-(∑ μ, sign μ * k μ μ)/2) 0) :
    HasDerivAt (fun t => vol t * lagMetric j m k t)
      (-(∑ μ, ∑ ν, k μ ν * (sign μ * stress j m μ ν))/2) 0 := by
  let c := ∑ μ, ∑ ν, k μ ν * R (j.D μ) (j.D ν)
  have e : (∑ μ, ∑ ν, k μ ν * (sign μ * stress j m μ ν)) =
      2*c + (∑ μ, sign μ * k μ μ)*lag j m := by
    unfold c
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro μ _
    have ss : sign μ * sign μ = 1 := by unfold sign; split <;> norm_num
    unfold stress
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    congr 1
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ν _
      rw [← mul_assoc (sign μ) (2 * sign μ), mul_left_comm (sign μ) 2,
        ss, mul_one]
      ring
    · ring
  have hl : HasDerivAt (lagMetric j m k) (-c) 0 := by
    have a : lagMetric j m k = fun t => lag j m - t*c := funext (metric_affine j m k)
    rw [a]
    simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const c).const_sub (lag j m))
  rw [e]
  convert hv.fun_mul hl using 1
  rw [metric_affine, h0]
  unfold c
  ring

end GaugeMatter
