import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Conditional on the dimensionless TOV equations for a fixed but unknown w > 0 in t = log r.
    The metric computation linking Q to the curvature ratio is external. -/
noncomputable section
namespace LinearFluidInvariant
open Filter
open scoped Topology

def Ratio (w u v : ℝ) :=
  (3+3*w^2+2*w-8*(u/v)+12*(u/v)^2)/(1+3*w^2)

structure Flow (w : ℝ) (u v : ℝ → ℝ) (x : ℝ) : Prop where
  pressure : 0 < w
  positive : 0 < v x
  staticRegion : u x < 1
  du : HasDerivAt u (v x - u x) x
  dv : HasDerivAt v (v x * ((4*w - (1+5*w)*u x - w*(1+w)*v x)/(2*w*(1-u x)))) x

variable {u v : ℝ → ℝ} {a x k w : ℝ}

theorem freezeRatio (s : Flow w u v x)
    (flat : ∀ᶠ t in 𝓝 x, Ratio w (u t) (v t) = k) :
    ∀ᶠ t in 𝓝 x, u t = u x / v x * v t := by
  let q := u x / v x
  have pos := s.dv.continuousAt.eventually (lt_mem_nhds s.positive)
  have f : ∀ᶠ t in 𝓝 x, u t/v t = q := by
    have split : ∀ᶠ t in 𝓝 x, u t / v t = q ∨ u t / v t = 2/3 - q := by
      filter_upwards [flat] with t h
      have eq : Ratio w (u t) (v t) = Ratio w (u x) (v x) := h.trans flat.self_of_nhds.symm
      unfold Ratio at eq
      have hw : 1 + 3*w^2 ≠ 0 := by positivity
      have ee := (div_left_inj₀ hw).mp eq
      have hzero : (u t/v t-q)*(u t/v t-(2/3-q))=0 := by
        dsimp [q]
        linear_combination ee / 12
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

theorem affine (s : Flow w u v x)
    (fixed : ∀ᶠ t in 𝓝 x, u t = a * v t) :
    2*w*(1-3*a) + ((1+7*w)*a+w*(w-1)) * u x = 0 := by
  have eq := s.du.unique (HasDerivAt.congr_of_eventuallyEq (s.dv.const_mul a) fixed)
  have h := fixed.self_of_nhds
  have d : 1 - u x ≠ 0 := (sub_pos.mpr s.staticRegion).ne'
  have hw := s.pressure.ne'
  field_simp at eq
  rw [h] at eq ⊢
  apply mul_left_cancel₀ s.positive.ne'
  linear_combination eq

theorem fixedShape (flow : ∀ᶠ t in 𝓝 x, Flow w u v t)
    (flat : ∀ᶠ t in 𝓝 x, Ratio w (u t) (v t) = k) :
    u x = v x ∧ u x = 4*w/(1+6*w+w^2) ∧ k = (7 + 3*w^2 + 2*w)/(1+3*w^2) := by
  have s := flow.self_of_nhds
  have hw := s.pressure
  let a := u x / v x
  have fixed := freezeRatio s flat
  have lin : ∀ᶠ t in 𝓝 x, 2*w*(1-3*a) + ((1+7*w)*a+w*(w-1)) * u t = 0 := by
    filter_upwards [flow, eventually_eventually_nhds.mpr fixed] with t st ft
    exact affine st ft
  have h := lin.self_of_nhds
  have nonzero : (1+7*w)*a+w*(w-1) ≠ 0 := by
    intro e
    rw [e, zero_mul, add_zero] at h
    have H := (mul_eq_zero.mp h).resolve_left (by positivity)
    have A : a = 1/3 := by linarith
    rw [A] at e
    nlinarith [sq_nonneg w]
  have cons : ∀ᶠ t in 𝓝 x, u t = u x := by
    filter_upwards [lin] with t ht
    apply mul_left_cancel₀ nonzero
    linear_combination ht - h
  have der := s.du.unique (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const x (u x)) cons)
  have same := (sub_eq_zero.mp der).symm
  have one : a = 1 := by rw [show a = u x / v x from rfl, same,div_self s.positive.ne']
  rw [one] at h
  refine ⟨same, ?_, ?_⟩
  · apply (eq_div_iff (by positivity : 1+6*w+w^2 ≠ 0)).2
    linear_combination h
  · rw [← flat.self_of_nhds, Ratio, same,div_self s.positive.ne']
    ring

theorem identifyRadiation (flow : ∀ᶠ t in 𝓝 x, Flow w u v t)
    (six : ∀ᶠ t in 𝓝 x, Ratio w (u t) (v t) = 6) :
    w = 1/3 ∧ u x = 3/7 ∧ v x = 3/7 ∧ (u x+w*v x)/(2*(1-u x)) = 1/2 := by
  obtain ⟨huv,hu,h⟩ := fixedShape flow six
  have hw := flow.self_of_nhds.pressure
  have t := (eq_div_iff (by positivity : 1+3*w^2 ≠ 0)).mp h
  have H : (3*w-1)*(5*w+1) = 0 := by linear_combination t
  have W : w = 1/3 := by
    have := (mul_eq_zero.mp H).resolve_right (by positivity)
    linarith
  rw [W] at hu ⊢
  rw [← huv,hu]
  norm_num

end LinearFluidInvariant

#print axioms LinearFluidInvariant.fixedShape
#print axioms LinearFluidInvariant.identifyRadiation
