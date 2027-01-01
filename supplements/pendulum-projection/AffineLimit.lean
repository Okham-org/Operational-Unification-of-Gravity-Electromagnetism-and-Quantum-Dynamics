import Mathlib

/-! A fixed finite network of affine combinations and rotations on a
continuously varying unit-circle input. The output is read directly as
a real number, with no comparator, rounding, switch or phase exclusion. -/
namespace AffineLimit
noncomputable section

/-- Scalar wires. A planar transformation uses two such output wires. -/
inductive Wire where
  | horizontal
  | vertical
  | bias (c : ℝ)
  | mix (a b c : ℝ) (u v : Wire)

namespace Wire

def eval : Wire → ℝ → ℝ
  | horizontal, t => Real.cos t
  | vertical, t => Real.sin t
  | bias c, _ => c
  | mix a b c u v, t => a * u.eval t + b * v.eval t + c

def rotate (δ : ℝ) (u v : Wire) : Wire × Wire :=
  (mix (Real.cos δ) (-Real.sin δ) 0 u v, mix (Real.sin δ) (Real.cos δ) 0 u v)

def project (δ : ℝ) (u v : Wire) : Wire :=
  mix (Real.cos δ) (Real.sin δ) 0 u v

theorem rotation (δ t : ℝ) :
    (rotate δ horizontal vertical).1.eval t = Real.cos (t+δ) ∧
    (rotate δ horizontal vertical).2.eval t = Real.sin (t+δ) := by
  simp only [rotate, eval, Real.cos_add, Real.sin_add]
  constructor <;> ring

theorem projection (δ t : ℝ) :
    (project δ horizontal vertical).eval t = Real.cos (t-δ) := by
  simp only [project, eval, Real.cos_sub]
  ring

/-- Closure under arbitrary finite wiring of these operations. -/
theorem affine (w : Wire) :
    ∃ a b c : ℝ, ∀ t, w.eval t = a * Real.cos t + b * Real.sin t + c := by
  induction w with
  | horizontal => exact ⟨1,0,0,by simp [eval]⟩
  | vertical => exact ⟨0,1,0,by simp [eval]⟩
  | bias c => exact ⟨0,0,c,by simp [eval]⟩
  | mix a b c u v hu hv =>
    obtain ⟨x,y,z,h⟩ := hu
    obtain ⟨p,q,r,k⟩ := hv
    refine ⟨a*x+b*p, a*y+b*q, a*z+b*r+c, fun t => ?_⟩
    rw [eval, h, k]
    ring

theorem continuous_eval (w : Wire) : Continuous w.eval := by
  obtain ⟨a,b,c,h⟩ := w.affine
  rw [funext h]
  fun_prop

end Wire

def Binary (f : ℝ → ℝ) : Prop := ∀ t, f t = 0 ∨ f t = 1

/-- The obstruction holds even if continuous nonlinear operations are added. -/
theorem continuous_binary_constant {f : ℝ → ℝ} (hf : Continuous f) (hb : Binary f) :
    ∀ x y, f x = f y := by
  have impossible (u v : ℝ) (hu : f u = 0) (hv : f v = 1) : False := by
    obtain ⟨t,ht⟩ := intermediate_value_univ u v hf
      (show (1/2 : ℝ) ∈ Set.Icc (f u) (f v) by rw [hu,hv]; constructor <;> norm_num)
    rcases hb t with h|h <;> linarith
  intro x y
  rcases hb x with hx|hx <;> rcases hb y with hy|hy
  · exact hx.trans hy.symm
  · exact (impossible x y hx hy).elim
  · exact (impossible y x hy hx).elim
  · exact hx.trans hy.symm

theorem no_switch (w : Wire) (hb : Binary w.eval) :
    ∀ x y, w.eval x = w.eval y := continuous_binary_constant w.continuous_eval hb

/-- Even uniform approximation of a nonconstant binary target incurs
absolute error at least one half somewhere. No regularity of the target
is needed. The two displayed witnesses may be at arbitrary angles. -/
theorem error_floor {f target : ℝ → ℝ} (hf : Continuous f) (hb : Binary target)
    {x y : ℝ} (hx : target x = 0) (hy : target y = 1) :
    ∃ t, (1/2 : ℝ) ≤ |f t - target t| := by
  by_contra! h
  have hu := (abs_lt.mp (h x)).2
  have hv := (abs_lt.mp (h y)).1
  obtain ⟨t,ht⟩ := intermediate_value_univ x y hf
    (show (1/2 : ℝ) ∈ Set.Icc (f x) (f y) by constructor <;> linarith)
  have he := abs_lt.mp (h t)
  rcases hb t with ht'|ht' <;> linarith

theorem optimal_error {target : ℝ → ℝ} (hb : Binary target)
    {x y : ℝ} (hx : target x = 0) (hy : target y = 1) (ε : ℝ) :
    (∃ w : Wire, ∀ t, |w.eval t - target t| ≤ ε) ↔ 1/2 ≤ ε := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨t,h⟩ := error_floor w.continuous_eval hb hx hy
    exact h.trans (hw t)
  · intro h
    refine ⟨.bias (1/2), fun t => ?_⟩
    apply le_trans _ h
    rcases hb t with ht|ht <;> norm_num [Wire.eval, ht]

#print axioms Wire.rotation
#print axioms Wire.projection
#print axioms Wire.affine
#print axioms Wire.continuous_eval
#print axioms continuous_binary_constant
#print axioms no_switch
#print axioms error_floor
#print axioms optimal_error

end
end AffineLimit
