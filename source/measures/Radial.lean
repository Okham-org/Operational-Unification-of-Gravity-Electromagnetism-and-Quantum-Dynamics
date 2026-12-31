import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- Conditional extensions of §§16.24–27. Ricci scalar, not the Riemann tensor.
   No assertion of global existence or time stability is made in this file. -/
noncomputable section
namespace Radial
variable {N ρ p C R κ Λ n : ℝ}

/-- The trace law is a hypothesis; its signature is (-,+,+,+). -/
theorem invariant (hc : N*((n-1)*p-ρ) = C)
    (ht : R-4*Λ = κ*(ρ-3*p)) :
    N*((n-1)*(R-4*Λ)-(n-4)*κ*ρ) = -3*κ*C := by
  rw [ht, ← hc]
  ring

theorem fourth (hc : N*(3*p-ρ) = C) (ht : R-4*Λ = κ*(ρ-3*p)) :
    N*(R-4*Λ) = -κ*C := by
  rw [ht, ← hc]
  ring

theorem ratio {N₁ N₂ R₁ R₂ : ℝ}
    (h₁ : N₁*(R₁-4*Λ) = -κ*C) (h₂ : N₂*(R₂-4*Λ) = -κ*C)
    (hn : N₁ ≠ 0) (hr : R₂-4*Λ ≠ 0) :
    N₂/N₁ = (R₁-4*Λ)/(R₂-4*Λ) := by
  rw [div_eq_div_iff hn hr, mul_comm (R₁-4*Λ)]
  exact h₂.trans h₁.symm

/-- Surface density ρs, u=N(surface)/N. The star model assumes zero
    pressure on one side of the matching surface. -/
theorem surface {Ns ρs u : ℝ} (hn : N ≠ 0)
    (url : Ns = N*u) (hc : N*(3*p-ρ) = -Ns*ρs)
    (hr : ρ = ρs*u^4) : p = ρs*(u^4-u)/3 := by
  apply mul_left_cancel₀ hn
  rw [url, hr] at hc
  linear_combination hc / 3

def coeffA (w : ℝ) := (1+5*w)/(2*w)
def coeffB (w : ℝ) := (1+w)/2
def point (w : ℝ) := 4*w/(1+6*w+w^2)
def slope (w : ℝ) := 2*w/(1+w)
variable {x y w a b c : ℝ}

theorem reduction (hw : w > 0) (hx : x < 1) :
    2 - (1+w)/w*((x+w*y)/(2*(1-x))) =
    (2-coeffA w*x-coeffB w*y)/(1-x) := by
  unfold coeffA coeffB
  have hh : 1-x ≠ 0 := (sub_pos.mpr hx).ne'
  field_simp
  ring

theorem point_eq (hw : w > 0) :
    (coeffA w+coeffB w)*point w = 2 := by
  unfold coeffA coeffB point
  field_simp
  ring

theorem slope_eq (hw : w > 0) :
    point w / (1-point w) = slope w*(2-slope w) := by
  unfold point slope
  have hh : 1-4*w/(1+6*w+w^2) ≠ 0 := by
    apply ne_of_gt
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    nlinarith
  rw [div_eq_iff hh]
  field_simp
  ring

def potential (a c x y : ℝ) :=
  a*((c-x)-(1-c)*Real.log ((1-x)/(1-c))) + (y-c)-c*Real.log (y/c)

/-- Strict dissipation under outward change of log radius. -/
theorem decay {X Y : ℝ → ℝ} {t : ℝ} (hc : 0 < c) (hcl : c < 1)
    (hx : X t < 1) (hy : Y t > 0)
    (dx : HasDerivAt X (Y t-X t) t)
    (dy : HasDerivAt Y (Y t*(-a*(X t-c)-b*(Y t-c))/(1-X t)) t) :
    HasDerivAt (fun z => potential a c (X z) (Y z))
      (-(a*(X t-c)^2+b*(Y t-c)^2)/(1-X t)) t := by
  have hc' : 0 < 1-c := sub_pos.mpr hcl
  have hx' : 0 < 1-X t := sub_pos.mpr hx
  have lx := (((dx.const_sub 1).div_const (1-c)).log (by dsimp; positivity))
  have ly := ((dy.div_const c).log (by dsimp; positivity))
  have dl := ((((dx.const_sub c).sub (lx.const_mul (1-c))).const_mul a).add
    (dy.sub_const c)).sub (ly.const_mul c)
  convert dl using 1
  · rfl
  field_simp
  ring

theorem strict (ha : a > 0) (hb : b > 0) (hx : x < 1)
    (neq : x ≠ c ∨ y ≠ c) :
    -(a*(x-c)^2+b*(y-c)^2)/(1-x) < 0 := by
  apply div_neg_of_neg_of_pos _ (sub_pos.mpr hx)
  rw [neg_neg_iff_pos]
  rcases neq with h|h
  · exact add_pos_of_pos_of_nonneg (mul_pos ha (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))
      (mul_nonneg hb.le (sq_nonneg _))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sq_nonneg _))
      (mul_pos hb (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))

theorem radiation : point (1/3) = 3/7 ∧ slope (1/3) = 1/2 := by
  norm_num [point,slope]

theorem nonnegative (ha : a > 0) (hc : 0 < c) (hcl : c < 1)
    (hx : x < 1) (hy : y > 0) : 0 ≤ potential a c x y := by
  have hc' : 0 < 1-c := sub_pos.mpr hcl
  have hx' : 0 < 1-x := sub_pos.mpr hx
  have lx := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (div_pos hx' hc')) hc'.le
  have ly := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (div_pos hy hc)) hc.le
  rw [sub_mul, div_mul_cancel₀ _ hc'.ne'] at lx
  rw [sub_mul, div_mul_cancel₀ _ hc.ne'] at ly
  unfold potential
  have aux : 0 ≤ c-x-(1-c)*Real.log ((1-x)/(1-c)) := by linarith
  linarith [mul_nonneg ha.le aux]

/-- At the regular center the average density is the central density.
    When density is nonincreasing, y ≤ 3x. P=8πr²p. Derivatives use log radius.
    This guards against hitting a horizon while density is bounded below. -/
theorem barrier {X D : ℝ → ℝ} {t P : ℝ}
    (hx : X t < 1) (hd : 0 < D t) (hp : 0 ≤ P) (hav : y ≤ 3 * X t)
    (dx : HasDerivAt X (y-X t) t)
    (dd : HasDerivAt D (-2*D t*(X t + P)/(1-X t)) t) :
    ∃ slope : ℝ, slope ≤ 0 ∧ HasDerivAt (fun z => D z / (1 - X z)) slope t := by
  have hf : 0 < 1 - X t := sub_pos.mpr hx
  refine ⟨D t*(y-3*X t-2*P)/(1-X t)^2, ?_, ?_⟩
  · exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hd.le (by linarith)) (sq_nonneg _)
  · have H := dd.div (dx.const_sub 1) (by exact hf.ne')
    convert H using 1
    field_simp
    ring

/-- Dimensionless contractions r^4*Riemann^2 and r^4*Ricci^2 after
    substituting the static spherical perfect-fluid equations, Λ=0.
    Inputs x=2m/r, y=8πr²ρ, P=8πr²p. The contraction formulas are assumed. -/
def kretsch (x y P : ℝ) :=
  (P+y-2*x)^2 + 2*(x+P)^2 + 2*(y-x)^2 + 4*x^2

def ricciSq (y P : ℝ) := y^2+3*P^2

theorem kretsch_form (P : ℝ) :
    kretsch x y P = 12*(x-y/3)^2 + 2*ricciSq y P - (y-3*P)^2/3 := by
  unfold kretsch ricciSq
  ring

theorem radiation_invariants (hy : 0 < y) :
    kretsch x y (y/3) / ricciSq y (y/3) = 2 + (3*x/y-1)^2 := by
  unfold kretsch ricciSq
  field_simp
  ring

theorem radiation_profile :
    kretsch (3/7) (3/7) ((3/7)/3) = 72/49 ∧
    ricciSq (3/7) ((3/7)/3) = 12/49 ∧
    kretsch (3/7) (3/7) ((3/7)/3) / ricciSq (3/7) ((3/7)/3) = 6 := by
  norm_num [kretsch,ricciSq]

/-- With Q_i=Ricci²_i. The physical Q_i, not the scaled one. -/
theorem clock {N₁ N₂ ρ₁ ρ₂ Q₁ Q₂ k : ℝ}
    (hn : N₁ ≠ 0) (hq : Q₂ ≠ 0) (h₁ : Q₁ = k*ρ₁^2) (h₂ : Q₂ = k*ρ₂^2)
    (ht : ρ₁*N₁^4 = ρ₂*N₂^4) :
    (N₂/N₁)^8 = Q₁/Q₂ := by
  rw [div_pow, div_eq_div_iff (pow_ne_zero _ hn) hq, h₁, h₂]
  calc
    _ = k*(ρ₂*N₂^4)^2 := by ring
    _ = _ := by rw [←ht]; ring

/-- D is the ratio of enclosed mean to local density. Only its
    nonnegative difference from 1 is identifiable without a sign ambiguity. -/
theorem branch {D E : ℝ} (hd : 1 ≤ D) (he : 1 ≤ E)
    (hh : 2 + (D - 1)^2 = 2 + (E - 1)^2) : D = E := by
  nlinarith [sq_nonneg (D-E)]

/-- Given B=8πρ, A=proper acceleration squared, D=3x/y, S=r², use
    4 A S (1-x)=(x+y/3)² and positive radius to identify S. -/
theorem recover {S B A D : ℝ}
    (hs : 0 < S) (hb : 0 < B) (ha : 0 < A) (hd : 0 < D)
    (hy : y = B*S) (hx : x = D*y/3)
    (hf : 4*A*S*(1-x) = (x+y/3)^2) :
    S = 36*A/(12*A*D*B+(D+1)^2*B^2) := by
  rw [eq_div_iff (by positivity)]
  apply mul_left_cancel₀ hs.ne'
  rw [hx,hy] at hf
  linear_combination -9*hf

theorem contraction (P : ℝ) :
    kretsch x y P = 3*y^2 + 3*P^2 + 2*P*y - 8*x*y + 12*x^2 := by
  unfold kretsch
  ring

/-- B=8πρ=1 and A=acceleration²=1. With only annular data, two
    different local radii have the same K/Q and the same Q. -/
def sameSensor (x S : ℝ) : Prop :=
  0 < x ∧ x < 1 ∧ 0 < S ∧
  4*S*(1-x) = (x+S/3)^2 ∧
  ricciSq S (S/3) / S^2 = 4/3 ∧
  kretsch x S (S/3) / ricciSq S (S/3) = 9/4

theorem twoRadii : sameSensor (8/11) (48/11) ∧ sameSensor (72/97) (144/97)
    ∧ (48/11:ℝ) ≠ 144/97 := by
  norm_num [sameSensor,ricciSq,kretsch]

end Radial
