import PhaseTorus
import Modulus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Quadratic loss of the phase-referenced real quadrature. Which response
    is used as the metric, and which way the periods are marked, are inputs. -/
noncomputable section
namespace PhaseResponse
open PhaseTorus LanglandsModulus

def fringe (p : ℝ) (z : Pair) : ℂ :=
  (p : ℂ) * z.1 + ((1-p : ℝ) : ℂ) * z.2
theorem balanced (z : Pair) : fringe (1/2) z = F z := by
  simp [fringe, F]
  ring

def loss (p u v : ℝ) (t : ℝ) := 1 - (fringe p (e (t*u,t*v))).re

theorem quadrature (p u v : ℝ) : loss p u v =
    fun t => 1 - (p * Real.cos (t*u) + (1-p)*Real.cos (t*v)) := by
  funext t
  simp [loss,fringe,e,Circle.coe_exp, -Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]

def Q (p u v : ℝ) := deriv (deriv (loss p u v)) 0

theorem response (p u v : ℝ) : Q p u v = p*u^2 + (1-p)*v^2 := by
  have h (t a : ℝ) : HasDerivAt (fun x : ℝ => x*a) a t := by
    simpa using (hasDerivAt_id' t).mul_const a
  have h' : deriv (loss p u v) =
      fun t => -(p * (-Real.sin (t*u)*u) + (1-p) * (-Real.sin (t*v)*v)) := by
    rw [quadrature]
    funext t
    exact ((((h t u).cos.const_mul p).add
      ((h t v).cos.const_mul (1-p))).const_sub 1).deriv
  unfold Q
  rw [h']
  have hd := (((((h 0 u).sin.neg.mul_const u).const_mul p).add
    (((h 0 v).sin.neg.mul_const v).const_mul (1-p))).neg).deriv
  simp only [zero_mul,Real.cos_zero] at hd
  refine hd.trans ?_
  ring

-- Read the squared lengths of the second and diagonal directions
-- relative to the first. The common full turn (2π) cancels.
def Fits (p : ℝ) (τ : ℂ) : Prop :=
  0 < τ.im ∧ sqLength τ = Q p 0 1 / Q p 1 0 ∧
    sqLength (1+τ) = Q p 1 1 / Q p 1 0

theorem unique_shape {p : ℝ} {τ σ : ℂ} (ht : Fits p τ) (hs : Fits p σ) :
    τ = σ := two_ratios_select ht.1 hs.1
      (ht.2.1.trans hs.2.1.symm) (ht.2.2.trans hs.2.2.symm)

theorem rectangle (p s : ℝ) (hp : 0 < p) (hs : 0 < s) (h : p*s^2 = 1-p) :
    Fits p (s*Complex.I) := by
  simp only [Fits, sqLength, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_re, Complex.add_im,response]
  constructor
  · simpa using hs
  constructor <;> simp only [zero_pow (by decide : 2 ≠ 0), one_pow, mul_zero,
    mul_one, sub_zero, add_zero, zero_add] <;> field_simp <;> nlinarith

theorem selected (p : ℝ) (hp : 0 < p) (h1 : p < 1) (τ : ℂ) :
    Fits p τ ↔ τ = (Real.sqrt ((1-p)/p) : ℂ)*Complex.I := by
  have hv : 0 < (1-p)/p := div_pos (sub_pos.mpr h1) hp
  have hs : p*(Real.sqrt ((1-p)/p))^2 = 1-p := by
    rw [Real.sq_sqrt (le_of_lt hv), mul_div_cancel₀ _ (ne_of_gt hp)]
  have he := rectangle p _ hp (Real.sqrt_pos.mpr hv) hs
  exact ⟨fun ht => unique_shape ht he, by rintro rfl; exact he⟩

theorem square_iff (τ : ℂ) : Fits (1/2) τ ↔ τ = Complex.I := by
  have h : Fits (1/2) Complex.I := by
    norm_num [Fits, sqLength, response]
  exact ⟨fun ht => unique_shape ht h, by rintro rfl; exact h⟩

theorem tall_iff (τ : ℂ) : Fits (1/5) τ ↔ τ = 2*Complex.I := by
  have h : Fits (1/5) (2*Complex.I) := by
    norm_num [Fits, sqLength, response]
  exact ⟨fun ht => unique_shape ht h, by rintro rfl; exact h⟩
end PhaseResponse

