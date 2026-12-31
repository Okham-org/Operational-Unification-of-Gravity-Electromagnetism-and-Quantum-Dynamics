import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! Infinitesimal two-way signal experiment. V labels displacement controls.
No norm, topology on V, metric, spatial dimension or field equation is an input.
Q measures squared half-echo times in reference clock units. -/
noncomputable section
namespace EchoForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

structure Survey (Q : V → ℝ) : Prop where
  detected : ∀ x, x ≠ 0 → 0 < Q x
  line : ∀ x y, Continuous (fun t : ℝ => Q (t • x + y))
  test : ∀ x y, Q (x + y) + Q (x - y) = 2 * (Q x + Q y)

def pair (Q : V → ℝ) (x y : V) := (Q (x+y) - Q (x-y)) / 4

variable {Q : V → ℝ}

theorem zero (s : Survey Q) : Q 0 = 0 := by
  have h := s.test 0 0
  simp only [add_zero, sub_zero] at h
  linarith

theorem flip (s : Survey Q) (y : V) : Q (-y) = Q y := by
  have h := s.test 0 y
  rw [zero_add, zero_sub, zero s] at h
  linarith

theorem nonneg (s : Survey Q) (y : V) : 0 ≤ Q y := by
  by_cases h : y = 0
  · rw [h, zero s]
  · exact (s.detected y h).le

theorem symm (s : Survey Q) (x y : V) : pair Q x y = pair Q y x := by
  unfold pair
  rw [add_comm x y, ← flip s (x-y), neg_sub]

theorem diag (s : Survey Q) (x : V) : pair Q x x = Q x := by
  have h := s.test x x
  unfold pair
  rw [sub_self, zero s] at h ⊢
  linarith

theorem midpoint (s : Survey Q) (x z y : V) :
    pair Q (x+z) y + pair Q (x-z) y = 2 * pair Q x y := by
  have h := s.test (x+y) z
  have k := s.test (x-y) z
  rw [show x+y+z = x+z+y by abel, show x+y-z = x-z+y by abel] at h
  rw [show x-y+z = x+z-y by abel, show x-y-z = x-z-y by abel] at k
  unfold pair
  linarith

theorem add (s : Survey Q) (x z y : V) :
    pair Q (x+z) y = pair Q x y + pair Q z y := by
  have a := midpoint s x z y
  have b := midpoint s z x y
  have n : pair Q (z-x) y = -pair Q (x-z) y := by
    unfold pair
    rw [show z-x+y = -(x-z-y) by abel, show z-x-y = -(x-z+y) by abel,
      flip s, flip s]
    ring
  rw [add_comm z x, n] at b
  linarith

theorem scale (s : Survey Q) (t : ℝ) (x y : V) :
    pair Q (t • x) y = t * pair Q x y := by
  let f : ℝ →+ ℝ := {
    toFun := fun u => pair Q (u • x) y
    map_zero' := by simp [pair, flip s]
    map_add' := by intro a b; rw [add_smul, add s] }
  have hf : Continuous f := by
    change Continuous (fun u : ℝ => (Q (u • x + y) - Q (u • x - y)) / 4)
    simp_rw [sub_eq_add_neg]
    exact ((s.line x y).add (s.line x (-y)).neg).div_const _
  have h := map_real_smul f hf t 1
  simpa [f, smul_eq_mul] using h

/-- Symmetric bilinear optical form in squared clock units. -/
def optical (s : Survey Q) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (pair Q) (add s) (scale s)
    (fun x y z => by rw [symm s x, add s, symm s y, symm s z])
    (fun r x y => by rw [symm s x, scale s, symm s y]; rfl)

theorem represents (s : Survey Q) (x : V) : optical s x x = Q x := diag s x

theorem unique (s : Survey Q) (G : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hs : ∀ x y, G x y = G y x) (hd : ∀ x, G x x = Q x) : G = optical s := by
  ext x y
  change G x y = pair Q x y
  unfold pair
  simp only [← hd, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  rw [hs y x]
  ring

theorem necessary (G : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hd : ∀ x, G x x = Q x) (x y : V) :
    Q (x + y) + Q (x - y) = 2 * (Q x + Q y) := by
  simp only [← hd, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  ring

/-- Any quadratic interval with calibrated resting clock n, a possible time-space
cross term L, and the same two symmetric signal times must have this form. -/
theorem cone (s : Survey Q) (n : ℝ) (L S : V → ℝ)
    (front : ∀ v, S v + 2 * Real.sqrt (Q v) * L v - n^2 * Real.sqrt (Q v)^2 = 0)
    (back : ∀ v, S v - 2 * Real.sqrt (Q v) * L v - n^2 * Real.sqrt (Q v)^2 = 0)
    (lz : L 0 = 0) (v : V) :
    L v = 0 ∧ S v = n^2 * optical s v v := by
  have f := front v
  have b := back v
  rw [Real.sq_sqrt (nonneg s v)] at f b
  rw [represents]
  refine ⟨?_, by linarith⟩
  by_cases h : v = 0
  · exact h.symm ▸ lz
  · apply (mul_eq_zero.mp (show Real.sqrt (Q v) * L v = 0 by linarith)).resolve_left
    exact (Real.sqrt_pos.mpr (s.detected v h)).ne'

/-- The extra angular test is falsifiable even for continuous, reciprocal,
positive and homogeneous timings. Squared taxicab time fails it. -/
theorem rejection :
    let Q₁ : ℝ × ℝ → ℝ := fun x => (|x.1| + |x.2|)^2
    ¬ ∃ G : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ, ∀ x, G x x = Q₁ x := by
  rintro Q₁ ⟨G, h⟩
  have p := necessary G h (1,0) (0,1)
  norm_num [Q₁] at p

end EchoForm
