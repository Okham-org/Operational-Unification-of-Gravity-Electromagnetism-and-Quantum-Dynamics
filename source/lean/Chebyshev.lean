import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four independent samples on the nonnegative axis

Multiplication by (1+x) exp x turns the four-column relation into a sum
of two exponential terms and an affine term. Applying Rolle's theorem twice
eliminates the affine term. The remaining ratio is strictly increasing.
-/

namespace ChebyshevStudy
noncomputable section

open Real Set

def scaled (A B C D x : ℝ) : ℝ :=
  A * ((1+x) * exp x) + B * (1+x) + C * exp (-x) + D*x

def first (A B C D x : ℝ) : ℝ :=
  A * ((2+x) * exp x) + B - C * exp (-x) + D

def second (A C x : ℝ) : ℝ := A * ((3+x) * exp x) + C * exp (-x)

theorem scaled_zero {A B C D x : ℝ} (hx : 0 ≤ x)
    (h : A + B * exp (-x) + C * exp (-2*x) / (1+x) + D * x * exp (-x) / (1+x) = 0) :
    scaled A B C D x = 0 := by
  have hn : 1 + x ≠ 0 := by linarith
  have once : exp (-x) * exp x = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have twice : exp (-2*x) * exp x = exp (-x) := by
    rw [← exp_add, show -2*x + x = -x by ring]
  have b : B * exp (-x) * ((1+x)*exp x) = B*(1+x) := by
    calc
      _ = B*(1+x)*(exp (-x)*exp x) := by ring
      _ = _ := by rw [once, mul_one]
  have c : C * exp (-2*x) / (1+x) * ((1+x)*exp x) = C * exp (-x) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hn, mul_assoc, twice]
  have d : D * x * exp (-x) / (1+x) * ((1+x)*exp x) = D * x := by
    rw [← mul_assoc, div_mul_cancel₀ _ hn, mul_assoc, once, mul_one]
  have z := congrArg (fun t : ℝ => t * ((1+x)*exp x)) h
  change (_ + _ + _ + _) * ((1+x)*exp x) = 0 * ((1+x)*exp x) at z
  rw [add_mul, add_mul, add_mul, b, c, d, zero_mul] at z
  exact z

theorem first_derivative (A B C D x : ℝ) :
    HasDerivAt (scaled A B C D) (first A B C D x) x := by
  have dx := hasDerivAt_id' x
  have a := (((dx.const_add 1).mul (hasDerivAt_exp x)).const_mul A)
  have b := (dx.const_add 1).const_mul B
  have c := dx.neg.exp.const_mul C
  have d := dx.const_mul D
  apply (((a.add b).add c).add d).congr_deriv
  simp only [first, Pi.neg_apply]
  ring

theorem second_derivative (A B C D x : ℝ) :
    HasDerivAt (first A B C D) (second A C x) x := by
  have dx := hasDerivAt_id' x
  have a := (((dx.const_add 2).mul (hasDerivAt_exp x)).const_mul A)
  have c := dx.neg.exp.const_mul C
  apply (((a.add_const B).sub c).add_const D).congr_deriv
  simp only [second, Pi.neg_apply]
  ring

theorem between_zeros {f d : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (d t) t)
    {a b : ℝ} (hab : a < b) (ha : f a = 0) (hb : f b = 0) :
    ∃ t ∈ Ioo a b, d t = 0 := by
  have c : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  exact exists_hasDerivAt_eq_zero hab c.continuousOn (ha.trans hb.symm) fun t _ => hd t

def ratio (x : ℝ) : ℝ := (3+x) * exp (2*x)

theorem ratio_increases {x y : ℝ} (h0 : 0 ≤ x) (h : x < y) : ratio x < ratio y := by
  calc
    ratio x < (3+y)*exp (2*x) := mul_lt_mul_of_pos_right (by linarith) (exp_pos _)
    _ < ratio y := mul_lt_mul_of_pos_left (exp_lt_exp.mpr (by linarith)) (by linarith)

theorem second_zero {A C x : ℝ} (h : second A C x = 0) : A * ratio x + C = 0 := by
  calc
    _ = A * ((3+x) * (exp x * exp x)) + C * (exp (-x) * exp x) := by
      rw [ratio, two_mul, exp_add, ← exp_add (-x), neg_add_cancel, exp_zero, mul_one]
    _ = second A C x * exp x := by unfold second; ring
    _ = 0 := by rw [h, zero_mul]

theorem two_second_zeros {A C x y : ℝ} (h0 : 0 ≤ x) (h : x < y)
    (hx : second A C x = 0) (hy : second A C y = 0) : A = 0 ∧ C = 0 := by
  have l := second_zero hx
  have r := second_zero hy
  have prod : A * (ratio x - ratio y) = 0 := by linarith only [l, r]
  have ha := (mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr (ratio_increases h0 h).ne)
  exact ⟨ha, by simpa [ha] using l⟩

/-- At four distinct ordered sites, the only linear combination vanishing
at all sites has zero coefficients. No spacing condition is required. -/
theorem four_sites {x₀ x₁ x₂ x₃ A B C D : ℝ}
    (h0 : 0 ≤ x₀) (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (z0 : A + B * exp (-x₀) + C * exp (-2*x₀) / (1+x₀) + D * x₀ * exp (-x₀) / (1+x₀) = 0)
    (z1 : A + B * exp (-x₁) + C * exp (-2*x₁) / (1+x₁) + D * x₁ * exp (-x₁) / (1+x₁) = 0)
    (z2 : A + B * exp (-x₂) + C * exp (-2*x₂) / (1+x₂) + D * x₂ * exp (-x₂) / (1+x₂) = 0)
    (z3 : A + B * exp (-x₃) + C * exp (-2*x₃) / (1+x₃) + D * x₃ * exp (-x₃) / (1+x₃) = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  have f0 := scaled_zero h0 z0
  have f1 := scaled_zero (h0.trans h01.le) z1
  have f2 := scaled_zero (h0.trans (h01.trans h12).le) z2
  have f3 := scaled_zero (h0.trans ((h01.trans h12).trans h23).le) z3
  have df := first_derivative A B C D
  have dd := second_derivative A B C D
  obtain ⟨r, hr, fr⟩ := between_zeros df h01 f0 f1
  obtain ⟨s, hs, fs⟩ := between_zeros df h12 f1 f2
  obtain ⟨t, ht, ft⟩ := between_zeros df h23 f2 f3
  obtain ⟨u, hu, fu⟩ := between_zeros dd (hr.2.trans hs.1) fr fs
  obtain ⟨v, hv, fv⟩ := between_zeros dd (hs.2.trans ht.1) fs ft
  obtain ⟨ha, hc⟩ := two_second_zeros (h0.trans (hr.1.trans hu.1).le) (hu.2.trans hv.1) fu fv
  have sum : B + D = 0 := by simpa [first, ha, hc] using fr
  have hd : D = -B := by linarith only [sum]
  unfold scaled at f0
  rw [ha, hc, hd] at f0
  have hb : B = 0 := by linarith only [f0]
  exact ⟨ha, hb, hc, by linarith only [sum, hb]⟩

end
end ChebyshevStudy
