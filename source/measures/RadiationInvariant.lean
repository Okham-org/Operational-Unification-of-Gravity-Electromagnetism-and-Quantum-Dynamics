import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Conditional on the dimensionless TOV equations in t = log r.
    The metric computation linking Q to the curvature ratio is external. -/
noncomputable section
namespace RadiationInvariant
open Filter
open scoped Topology

def Q (u v : ℝ) := 2 + (3 * (u/v) - 1)^2

structure Flow (u v : ℝ → ℝ) (x : ℝ) : Prop where
  positive : 0 < v x
  staticRegion : u x < 1
  du : HasDerivAt u (v x - u x) x
  dv : HasDerivAt v (v x * (2 - 2 * (u x + v x/3) / (1 - u x))) x

variable {u v : ℝ → ℝ} {a x k : ℝ}

theorem freezeRatio (s : Flow u v x)
    (flat : ∀ᶠ t in 𝓝 x, Q (u t) (v t) = k) :
    ∀ᶠ t in 𝓝 x, u t = u x / v x * v t := by
  let q := u x / v x
  have pos := s.dv.continuousAt.eventually (lt_mem_nhds s.positive)
  have f : ∀ᶠ t in 𝓝 x, u t/v t = q := by
    have split : ∀ᶠ t in 𝓝 x, u t / v t = q ∨ u t / v t = 2/3 - q := by
      filter_upwards [flat] with t h
      have eq : Q (u t) (v t) = Q (u x) (v x) := h.trans flat.self_of_nhds.symm
      unfold Q at eq
      have hzero : (u t/v t-q)*(u t/v t-(2/3-q))=0 := by
        dsimp [q]
        linear_combination eq / 9
      rcases mul_eq_zero.mp hzero with h1|h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (sub_eq_zero.mp h2)
    by_cases h : q = 2/3-q
    · filter_upwards [split] with t ht
      exact ht.elim id (fun e => e.trans h.symm)
    · have c := (s.du.continuousAt.div s.dv.continuousAt s.positive.ne')
      filter_upwards [split, c.eventually_ne h] with t ht hn
      exact ht.resolve_right hn
  filter_upwards [pos, f] with t ht hq
  exact (div_eq_iff ht.ne').mp hq

theorem affine (s : Flow u v x)
    (fixed : ∀ᶠ t in 𝓝 x, u t = a * v t) :
    3 - 9*a + (15*a-1) * u x = 0 := by
  have eq := s.du.unique (HasDerivAt.congr_of_eventuallyEq (s.dv.const_mul a) fixed)
  have h := fixed.self_of_nhds
  have d : 1 - u x ≠ 0 := (sub_pos.mpr s.staticRegion).ne'
  field_simp at eq
  rw [h] at eq ⊢
  apply mul_left_cancel₀ s.positive.ne'
  linear_combination eq

theorem forced (flow : ∀ᶠ t in 𝓝 x, Flow u v t)
    (flat : ∀ᶠ t in 𝓝 x, Q (u t) (v t) = k) :
    u x = 3/7 ∧ v x = 3/7 ∧ k = 6 := by
  have s := flow.self_of_nhds
  let a := u x / v x
  have fixed := freezeRatio s flat
  have lin : ∀ᶠ t in 𝓝 x, 3-9*a+(15*a-1)*u t = 0 := by
    filter_upwards [flow, eventually_eventually_nhds.mpr fixed] with t st ft
    exact affine st ft
  have h := lin.self_of_nhds
  have nonzero : 15*a-1 ≠ 0 := by
    intro e
    rw [e] at h
    linarith
  have cons : ∀ᶠ t in 𝓝 x, u t = u x := by
    filter_upwards [lin] with t ht
    apply mul_left_cancel₀ nonzero
    linarith
  have der := s.du.unique (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const x (u x)) cons)
  have same := (sub_eq_zero.mp der).symm
  have one : a = 1 := by rw [show a = u x / v x from rfl, same,div_self s.positive.ne']
  rw [one] at h
  refine ⟨by linarith, by linarith, ?_⟩
  rw [← flat.self_of_nhds,Q,same,div_self s.positive.ne']
  norm_num

/-- The orbital derivative once the gradient of the logarithmic
    function has been supplied. -/
theorem dissipation {U V : ℝ} (h : U < 1) (p : 0 < V) :
    4*((1-3/7)/(1-U)-1)*(V-U)
    + (1-(3/7)/V)*(V*(2 - 2*(U+V/3)/(1-U))) =
    -(4*(U-3/7)^2+2/3*(V-3/7)^2)/(1-U) := by
  have d := sub_pos.mpr h
  field_simp
  ring

#print axioms forced
#print axioms dissipation
end RadiationInvariant
