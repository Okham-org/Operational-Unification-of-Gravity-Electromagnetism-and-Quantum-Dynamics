import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Two affine differential comparisons at conductor 389.

The calculation uses the equations of the three curves in OKHAM v0.3,
section 2. A real logarithmic degree is then computed from the rational
square of the product of multipliers, with all finite places included.
The connection to other local metrics is a separate hypothesis below.
-/

noncomputable section

namespace OKHAM.Conductor389

open Complex

/-- Left side minus right side in each of the three affine equations. -/
def E (x y : ℂ) : ℂ := y^2 + y - (x^3 + x^2 - 2*x)
def F₀ (x y : ℂ) : ℂ := y^2 - (x^3 - 2*x^2 - 8*x - 2)
def F₁ (x y : ℂ) : ℂ := y^2 - (x^3 - 4*x^2 - 32*x - 16)

def s : ℂ := ↑(Real.sqrt 2)

theorem s_sq : s^2 = 2 := by
  rw [s, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem s_ne : s ≠ 0 := by
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'

theorem e_change (x y : ℂ) :
    F₁ (-4*x) (-8*I*(y + 1/2)) = -64 * E x y := by
  unfold F₁ E
  rw [mul_pow, mul_pow, I_sq]
  ring

theorem f_change (x y : ℂ) :
    F₁ (2*x) (2*s*y) = 8 * F₀ x y := by
  unfold F₁ F₀
  rw [mul_pow, mul_pow, s_sq]
  ring

/-- The diagonal affine substitution with a translation in the second coordinate. -/
def change (a b t : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) : (ℂ × ℂ) ≃ (ℂ × ℂ) where
  toFun p := (a*p.1, b*(p.2 + t))
  invFun q := (q.1/a, q.2/b - t)
  left_inv p := by simp [ha, hb]
  right_inv q := by simp [mul_div_cancel₀ _ ha, mul_div_cancel₀ _ hb]

/-- These equivalences concern affine point sets over ℂ. -/
def points (P : ℂ → ℂ → ℂ) := {p : ℂ × ℂ // P p.1 p.2 = 0}

def eEquiv : points E ≃ points F₁ :=
  (change (-4) (-8*I) (1/2) (by norm_num) (mul_ne_zero (by norm_num) I_ne_zero)).subtypeEquiv
    (by
      intro p
      change E p.1 p.2 = 0 ↔ F₁ (-4*p.1) (-8*I*(p.2 + 1/2)) = 0
      rw [e_change, mul_eq_zero]
      norm_num)

def fEquiv : points F₀ ≃ points F₁ :=
  (change 2 (2*s) 0 (by norm_num) (mul_ne_zero (by norm_num) s_ne)).subtypeEquiv
    (by
      intro p
      change F₀ p.1 p.2 = 0 ↔ F₁ (2*p.1) (2*s*(p.2 + 0)) = 0
      rw [add_zero, f_change, mul_eq_zero]
      norm_num)

/-- Coefficient of the invariant differential on an affine tangent vector.
When the denominator of dx is zero, use dy divided by the derivative
of the cubic. Both formulas make sense as rational expressions in Lean. -/
def form (den deriv dx dy : ℂ) : ℂ := if den = 0 then dy / deriv else dx / den

theorem form_scale (den deriv dx dy a b c r : ℂ) (hb : b ≠ 0)
    (hx : a/b = r) (hy : b/c = r) :
    form (b*den) (c*deriv) (a*dx) (b*dy) = r * form den deriv dx dy := by
  unfold form
  simp only [mul_eq_zero, hb, false_or]
  split
  · rw [← hy, div_mul_div_comm]
  · rw [← hx, div_mul_div_comm]

def μE : ℂ := 1 / (2*I)
def μ₀ : ℂ := 1 / s

theorem e_pullback (x y dx dy : ℂ) :
    form (2*(-8*I*(y+1/2))) (3*(-4*x)^2 - 8*(-4*x) - 32) (-4*dx) (-8*I*dy) =
      μE * form (2*y+1) (3*x^2 + 2*x - 2) dx dy := by
  rw [show 2*(-8*I*(y+1/2)) = -8*I*(2*y+1) by ring,
      show 3*(-4*x)^2 - 8*(-4*x) - 32 = 16*(3*x^2 + 2*x - 2) by ring]
  apply form_scale _ _ _ _ _ _ _ _ (mul_ne_zero (by norm_num) I_ne_zero)
  · unfold μE
    field_simp [I_ne_zero]
    ring
  · unfold μE
    field_simp [I_ne_zero]
    rw [I_sq]
    norm_num

theorem f_pullback (x y dx dy : ℂ) :
    form (2*(2*s*y)) (3*(2*x)^2 - 8*(2*x) - 32) (2*dx) (2*s*dy) =
      μ₀ * form (2*y) (3*x^2 - 4*x - 8) dx dy := by
  rw [show 2*(2*s*y) = 2*s*(2*y) by ring,
      show 3*(2*x)^2 - 8*(2*x) - 32 = 4*(3*x^2 - 4*x - 8) by ring]
  apply form_scale _ _ _ _ _ _ _ _ (mul_ne_zero (by norm_num) s_ne)
  · unfold μ₀
    field_simp [s_ne]
  · unfold μ₀
    field_simp [s_ne]
    rw [s_sq]
    norm_num

/-- Rational representative of the squared determinant. -/
def q : ℚ := -(1/8)

theorem multiplier_square : (μE * μ₀)^2 = (q : ℂ) := by
  unfold μE μ₀ q
  rw [mul_pow, div_pow, div_pow, mul_pow, I_sq, s_sq]
  norm_num

/-- All places of ℚ, writing none for the real place. -/
abbrev Place := Option Nat.Primes

def two : Nat.Primes := ⟨2, Nat.prime_two⟩
def three : Nat.Primes := ⟨3, Nat.prime_three⟩

/-- Each complex differential factor was squared before descent to ℚ,
so we divide the corresponding logarithm by two. -/
def localScale (r : ℚ) : Place → ℝ
  | none => Real.log |(r : ℝ)| / 2
  | some p => Real.log (padicNorm p.val r : ℝ) / 2

def shift : Place → ℝ := localScale q

theorem finite_norm (p : Nat.Primes) : padicNorm p.val q = if p = two then 8 else 1 := by
  let : Fact p.val.Prime := ⟨p.property⟩
  have two_norm : padicNorm p.val (2 : ℚ) = if p = two then 2⁻¹ else 1 := by
    split
    · next eq =>
      subst p
      simpa only [two, Nat.cast_ofNat] using padicNorm.padicNorm_p_of_prime (p := 2)
    · next ne =>
      have h : p.val ≠ 2 := fun e => ne (Subtype.ext e)
      simpa only [Nat.cast_ofNat] using padicNorm.padicNorm_of_prime_of_ne h
  rw [show q = -(1 / ((2:ℚ)*2*2)) by norm_num [q], padicNorm.neg, padicNorm.div,
      padicNorm.one, padicNorm.mul, padicNorm.mul, two_norm]
  split <;> norm_num

theorem at_two : shift (some two) = 3/2 * Real.log 2 := by
  rw [shift, localScale, finite_norm, ite_eq_left rfl]
  norm_num
  rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
  norm_num
  ring

theorem at_other_primes (p : Nat.Primes) (h : p ≠ two) : shift (some p) = 0 := by
  rw [shift, localScale, finite_norm, ite_eq_right h]
  norm_num

theorem at_three : shift (some three) = 0 :=
  at_other_primes three (by decide)

theorem at_infinity : shift none = -(3/2) * Real.log 2 := by
  rw [shift, localScale, show |(q:ℝ)| = (2^3 : ℝ)⁻¹ by norm_num [q], Real.log_inv, Real.log_pow]
  norm_num
  ring

/-- The infinite sum is certified by an explicit decomposition into two impulses. -/
theorem sum_shift : HasSum shift 0 := by
  let c : ℝ := 3/2 * Real.log 2
  have repr : shift = fun v : Place =>
      (if v = some two then c else 0) - (if v = none then c else 0) := by
    funext v
    cases v with
    | none => simp [at_infinity, c]
    | some p =>
      by_cases h : p = two
      · subst p
        simp [at_two, c]
      · simp [at_other_primes p h, h]
  rw [repr]
  simpa only [sub_self] using
    (hasSum_ite_eq (some two) c).sub (hasSum_ite_eq (none : Place) c)

theorem squared_factors :
    μE^2 = (((-(1/4) : ℚ)) : ℂ) ∧ μ₀^2 = (((1/2 : ℚ)) : ℂ) := by
  constructor
  · rw [μE, div_pow, mul_pow, I_sq]
    norm_num
  · rw [μ₀, div_pow, s_sq]
    norm_num

theorem localScale_mul {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (v : Place) :
    localScale (a*b) v = localScale a v + localScale b v := by
  cases v with
  | none =>
    rw [localScale, localScale, localScale, Rat.cast_mul, abs_mul,
      Real.log_mul (abs_ne_zero.mpr (Rat.cast_ne_zero.mpr ha))
        (abs_ne_zero.mpr (Rat.cast_ne_zero.mpr hb)), add_div]
  | some p =>
    let : Fact p.val.Prime := ⟨p.property⟩
    rw [localScale, localScale, localScale, padicNorm.mul, Rat.cast_mul,
      Real.log_mul (Rat.cast_ne_zero.mpr (padicNorm.ne_zero ha))
        (Rat.cast_ne_zero.mpr (padicNorm.ne_zero hb)), add_div]

/-- Every pair of rational representatives of the two squared
pullback factors gives the same null total contribution. -/
theorem sum_pulled_factors (a b : ℚ) (ha : μE^2 = (a : ℂ)) (hb : μ₀^2 = (b : ℂ)) :
    HasSum (fun v => localScale a v + localScale b v) 0 := by
  have h : a*b = q := by
    apply Rat.cast_injective (α := ℂ)
    rw [Rat.cast_mul, ← ha, ← hb, ← mul_pow, multiplier_square]
  have hq : a*b ≠ 0 := by rw [h]; norm_num [q]
  apply sum_shift.congr_fun
  intro v
  rw [shift, ← h, localScale_mul (left_ne_zero_of_mul hq) (right_ne_zero_of_mul hq)]

/-- A relative degree theorem for any three systems of real local weights.
The two weight transport laws are explicit hypotheses. This statement
does not identify the weights with L-values or canonical heights. -/
theorem degree_balance {e f g : Place → ℝ} {a b c : ℝ}
    (he : HasSum e a) (hf : HasSum f b) (hg : HasSum g c)
    (te : ∀ v, e v - g v = localScale (-(1/4)) v)
    (tf : ∀ v, f v - g v = localScale (1/2) v) :
    a + b = 2*c := by
  have sum := sum_pulled_factors _ _ squared_factors.1 squared_factors.2
  have same : HasSum (fun v => (e v - g v) + (f v - g v)) 0 :=
    sum.congr_fun (fun v => by rw [te, tf])
  have z := ((he.sub hg).add (hf.sub hg)).unique same
  linear_combination z

/-- The determinant alone suffices when only the combined local transport
is known. The separate transport laws of degree_balance are dispensable. -/
theorem degree_balance_combined {e f g : Place → ℝ} {a b c : ℝ}
    (he : HasSum e a) (hf : HasSum f b) (hg : HasSum g c)
    (transport : ∀ v, e v + f v - 2*g v = shift v) :
    a + b = 2*c := by
  have same : HasSum (fun v => e v + f v - 2*g v) 0 :=
    sum_shift.congr_fun transport
  exact sub_eq_zero.mp (((he.add hf).sub (hg.mul_left 2)).unique same)

/-- Let x, y, z be positive normalized leading coefficients. If the
relative logarithm is represented by the combined transport above,
unit calibration on the two twists fixes the remaining coefficient.
Identifying the arithmetic logarithm with this sum is the missing input. -/
theorem calibrated {x y z : ℝ} (hx : 0 < x) (hy : y = 1) (hz : z = 1)
    (bridge : HasSum shift (Real.log (x * y / z^2))) :
    x = 1 := by
  have h := bridge.unique sum_shift
  rw [hy, hz, one_pow, div_one, mul_one] at h
  exact Real.log_injOn_pos (show x ∈ Set.Ioi (0 : ℝ) from hx)
    (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) from (zero_lt_one : (0:ℝ) < 1)) (h.trans Real.log_one.symm)

/-- Even with exact local cancellation, the published precision bound
alone leaves admissible numerical candidates with no such bridge.
This is a numerical counterexample to that inference, not a curve. -/
theorem precision_gap {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℝ, 0 < x ∧ |x - 1| < ε ∧ x ≠ 1 ∧
      HasSum shift 0 ∧ ¬ HasSum shift (Real.log (x * 1 / 1^2)) := by
  let x : ℝ := 1 + ε / 2
  have hx1 : 1 < x := lt_add_of_pos_right _ (half_pos hε)
  have hx : 0 < x := lt_trans zero_lt_one hx1
  refine ⟨x, hx, ?_, hx1.ne', sum_shift, ?_⟩
  · rw [abs_of_pos (sub_pos.mpr hx1), show x - 1 = ε / 2 from add_sub_cancel_left _ _]
    exact half_lt_self hε
  · intro h
    exact hx1.ne' (calibrated (x := x) (y := 1) (z := 1) hx rfl rfl h)

#print axioms eEquiv
#print axioms fEquiv
#print axioms e_pullback
#print axioms f_pullback
#print axioms multiplier_square
#print axioms at_three
#print axioms sum_shift
#print axioms sum_pulled_factors
#print axioms degree_balance
#print axioms degree_balance_combined
#print axioms calibrated
#print axioms precision_gap

end OKHAM.Conductor389

