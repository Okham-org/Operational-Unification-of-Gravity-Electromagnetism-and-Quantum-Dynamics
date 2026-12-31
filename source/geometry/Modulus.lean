import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
The same additive plane and integer periods have many complex charts.
This file proves the chart, translation, character, and modular calculations.
The analytic classification of complex tori is a separate input.
-/
namespace LanglandsModulus
open Complex

abbrev Plane := ℝ × ℝ
abbrev Cycles := ℤ × ℤ

def shift (n : Cycles) : Plane := (n.1, n.2)
def chart (τ : ℂ) (v : Plane) : ℂ := v.1 + (v.2 : ℂ) * τ
noncomputable def invChart (τ z : ℂ) : Plane :=
  (z.re - (z.im / τ.im) * τ.re, z.im / τ.im)
def period (τ : ℂ) (n : Cycles) : ℂ := chart τ (shift n)

theorem shift_add (m n : Cycles) : shift (m+n) = shift m + shift n := by
  simp [shift]

-- The additive coordinates can be regrouped.
theorem shear (a b c d : ℤ) :
    ((a+c)+(b+d), b+d) = ((a+b)+(c+d), b+d) := by
  apply Prod.ext
  · dsimp; ring
  · rfl

theorem chart_add (τ : ℂ) (u v : Plane) :
    chart τ (u+v) = chart τ u + chart τ v := by
  simp [chart]
  ring

theorem chart_scale (τ : ℂ) (v : Plane) (s : ℝ) :
    chart τ (s • v) = (s : ℂ) * chart τ v := by
  simp [chart]
  ring

theorem left_inv {τ : ℂ} (ht : 0 < τ.im) (v : Plane) :
    invChart τ (chart τ v) = v := by
  apply Prod.ext <;> simp [invChart,chart,ht.ne']

theorem right_inv {τ : ℂ} (ht : 0 < τ.im) (z : ℂ) :
    chart τ (invChart τ z) = z := by
  apply Complex.ext <;> simp [invChart,chart,ht.ne']

theorem chart_bijective {τ : ℂ} (ht : 0 < τ.im) :
    Function.Bijective (chart τ) :=
  ⟨(show Function.LeftInverse (invChart τ) (chart τ) from left_inv ht).injective,
   (show Function.RightInverse (invChart τ) (chart τ) from right_inv ht).surjective⟩

theorem period_add (τ : ℂ) (m n : Cycles) :
    period τ (m+n) = period τ m + period τ n := by
  simp only [period, shift_add, chart_add]

theorem period_injective {τ : ℂ} (ht : 0 < τ.im) :
    Function.Injective (period τ) := by
  intro m n e
  have h : shift m = shift n := (chart_bijective ht).1 e
  simpa [shift, Prod.ext_iff] using h

-- The lattice equivalence relation is independent of the complex chart.
theorem quotient_iff {τ : ℂ} (ht : 0 < τ.im) (u v : Plane) :
    (∃ n : Cycles, u = v + shift n) ↔
    (∃ n : Cycles, chart τ u = chart τ v + period τ n) := by
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨n,chart_add _ _ _⟩
  · rintro ⟨n,e⟩
    exact ⟨n,(chart_bijective ht).1 (e.trans (chart_add τ v (shift n)).symm)⟩

-- The character on every presented cycle can be kept fixed.
theorem same_holonomy {G : Type*} [Monoid G] (χ : Cycles → G)
    (hχ : ∀ m n, χ (m+n) = χ m * χ n) (τ σ : ℂ) (m n : Cycles) :
    (period τ (m+n),χ (m+n)) = (period τ m + period τ n,χ m * χ n) ∧
    (period σ (m+n),χ (m+n)) = (period σ m + period σ n,χ m * χ n) := by
  simp only [period_add,hχ, and_self]

noncomputable def J (τ : ℂ) (v : Plane) : Plane := invChart τ (I * chart τ v)

theorem J_add {τ : ℂ} (ht : 0 < τ.im) (u v : Plane) :
    J τ (u+v) = J τ u + J τ v := by
  apply (chart_bijective ht).1
  unfold J
  rw [right_inv ht, chart_add τ u v, chart_add, right_inv ht, right_inv ht, mul_add]

theorem J_scale {τ : ℂ} (ht : 0 < τ.im) (s : ℝ) (v : Plane) :
    J τ (s • v) = s • J τ v := by
  apply (chart_bijective ht).1
  unfold J
  rw [right_inv ht, chart_scale, chart_scale, right_inv ht, mul_left_comm]

theorem J_square {τ : ℂ} (ht : 0 < τ.im) (v : Plane) :
    J τ (J τ v) = -v := by
  apply (chart_bijective ht).1
  unfold J
  rw [right_inv ht, right_inv ht, ← mul_assoc, I_mul_I]
  simp [chart,add_comm]

theorem distinct_J : J I (1,0) ≠ J (2*I) (1,0) := by
  intro h
  have e := congrArg Prod.snd h
  norm_num [J, invChart, chart] at e

-- If (a*i+b)/(c*i+d) = 2*i, then a=2*d and b=-2*c.
-- Thus ad-bc=2*(d^2+c^2), impossible for determinant one.
theorem modular_obstruction (a b c d : ℤ) (h : a*d-b*c=1) :
    ((a : ℂ)*I + b) / ((c : ℂ)*I + d) ≠ 2*I := by
  intro he
  have hn : (c : ℂ)*I + d ≠ 0 := by
    intro hz
    rw [hz, div_zero] at he
    have e := congrArg Complex.im he
    norm_num at e
  have eq := (div_eq_iff hn).mp he
  have hr := congrArg Complex.re eq
  have hi := congrArg Complex.im eq
  simp at hr hi
  have ha : a = 2*d := by
    have ha' : (a : ℝ) = 2*(d : ℝ) := by linarith
    exact_mod_cast ha'
  have hb : b = -(2*c) := by
    have hb' : (b : ℝ) = -(2*(c : ℝ)) := by linarith
    exact_mod_cast hb'
  rw [ha,hb] at h
  have e : 2*(d*d+c*c)=1 := by nlinarith
  omega

def quarter {R : Type*} [Neg R] (v : R × R) : R × R := (-v.2,v.1)

theorem quarter_shift (n : Cycles) :
    shift (quarter n) = quarter (shift n) := by
  simp [quarter,shift]

theorem quarter_I (v : Plane) :
    chart I (quarter v) = I * chart I v := by
  simp [chart,quarter]
  rw [mul_add,mul_comm I ((v.2:ℂ)*I),mul_assoc, I_mul_I]
  ring

theorem square_period_rotation (n : Cycles) :
    period I (quarter n) = I * period I n := by
  simp only [period, quarter_shift, quarter_I]

theorem tall_misses_I : ¬ ∃ n : Cycles, period (2*I) n = I := by
  rintro ⟨n,h⟩
  have e := congrArg Complex.im h
  simp [period,chart,shift] at e
  have d : (n.2 : ℝ) * 2 = 1 := by linarith
  have f : n.2 * 2 = 1 := by exact_mod_cast d
  omega

-- A second proof avoiding any assumption on which lattice basis to compare.
theorem no_complex_scaling :
    ¬ ∃ lambda : ℂ, ∀ z : ℂ,
      (∃ n : Cycles, lambda * period I n = z) ↔ (∃ n : Cycles, period (2*I) n = z) := by
  rintro ⟨l,h⟩
  obtain ⟨n,hn⟩ := (h 1).mpr ⟨(1,0), by simp [period,chart,shift]⟩
  apply tall_misses_I
  apply (h I).mp
  refine ⟨quarter n, ?_⟩
  rw [square_period_rotation, mul_left_comm, hn, mul_one]

-- If a marked quarter turn is required to act by a complex scalar on the
-- covering plane, it selects the square modulus, even among sheared shapes.
theorem rotation_selects_square {τ : ℂ} (ht : 0 < τ.im) :
    (∃ μ : ℂ, ∀ v : Plane, chart τ (quarter v) = μ * chart τ v) ↔ τ = I := by
  constructor
  · rintro ⟨μ,h⟩
    have hu := h (1,0)
    have hv := h (0,1)
    simp [chart,quarter] at hu hv
    subst μ
    have hprod : (τ-I)*(τ+I)=0 := by
      calc
        _ = τ*τ-I*I := by ring
        _ = 0 := by rw [I_mul_I, ← hv]; ring
    rcases mul_eq_zero.mp hprod with a|b
    · exact sub_eq_zero.mp a
    · have hneg := congrArg Complex.im b
      simp at hneg
      linarith
  · rintro rfl
    exact ⟨I,quarter_I⟩

-- It is enough to check compatibility on the marked cycles.
theorem rotation_on_cycles {τ : ℂ} (ht : 0 < τ.im) :
    (∃ μ : ℂ, ∀ n : Cycles, period τ (quarter n) = μ * period τ n) ↔ τ = I := by
  constructor
  · rintro ⟨μ,h⟩
    have hu := h (1,0)
    have hv := h (0,1)
    simp [period,chart,shift,quarter] at hu hv
    subst μ
    apply (rotation_selects_square ht).mp
    refine ⟨τ,fun v => ?_⟩
    simp [chart,quarter]
    rw [mul_add,mul_comm τ ((v.2:ℂ)*τ),mul_assoc, ← hv]
    ring
  · rintro rfl
    exact ⟨I,square_period_rotation⟩

-- Marked squared lengths with |first period| normalized to one.
def sqLength (z : ℂ) : ℝ := z.re^2 + z.im^2

theorem two_ratios_select {τ σ : ℂ} (ht : 0 < τ.im) (hs : 0 < σ.im)
    (h₂ : sqLength τ = sqLength σ)
    (h₃ : sqLength (1+τ) = sqLength (1+σ)) : τ=σ := by
  apply Complex.ext
  · simp [sqLength] at h₂ h₃
    nlinarith
  · simp [sqLength] at h₂ h₃
    have he : τ.re = σ.re := by nlinarith
    rw [he] at h₂
    have hp : (τ.im-σ.im)*(τ.im+σ.im)=0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right (ne_of_gt (add_pos ht hs)))

end LanglandsModulus

#print axioms LanglandsModulus.shift_add
#print axioms LanglandsModulus.shear
#print axioms LanglandsModulus.chart_add
#print axioms LanglandsModulus.chart_scale
#print axioms LanglandsModulus.left_inv
#print axioms LanglandsModulus.right_inv
#print axioms LanglandsModulus.chart_bijective
#print axioms LanglandsModulus.period_add
#print axioms LanglandsModulus.period_injective
#print axioms LanglandsModulus.quotient_iff
#print axioms LanglandsModulus.same_holonomy
#print axioms LanglandsModulus.J_add
#print axioms LanglandsModulus.J_scale
#print axioms LanglandsModulus.J_square
#print axioms LanglandsModulus.distinct_J
#print axioms LanglandsModulus.modular_obstruction
#print axioms LanglandsModulus.quarter_shift
#print axioms LanglandsModulus.quarter_I
#print axioms LanglandsModulus.square_period_rotation
#print axioms LanglandsModulus.tall_misses_I
#print axioms LanglandsModulus.no_complex_scaling
#print axioms LanglandsModulus.rotation_selects_square
#print axioms LanglandsModulus.rotation_on_cycles
#print axioms LanglandsModulus.two_ratios_select
