import Kinematics
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! Conditional motion, all finite dimensions. The independent physical
postulate is stationarity of the action proportional to minus elapsed
clock time. Only its local Euler-Lagrange equation at release is used.
The time variable on the path is the base reading, velocities use control
coordinates. The geometric interpretation is separate. -/
noncomputable section
namespace ClockRelease
open EchoForm Kinematics Filter
open scoped Topology

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem expand {Q : V → ℝ} (s : Survey Q) (v w : V) (u : ℝ) :
    Q (v + u • w) = Q v + u * (2 * optical s v w) + u^2 * Q w := by
  have b : optical s w v = optical s v w := symm s w v
  rw [← represents s (v + u • w)]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, b, represents]
  ring

/-- The measured squared echo at the displaced velocity. -/
theorem variation {Q : V → ℝ} (s : Survey Q) (v w : V) :
    HasDerivAt (fun u : ℝ => Q (v + u • w)) (2 * optical s v w) 0 := by
  simp_rw [expand s]
  have x := hasDerivAt_id' (0 : ℝ)
  have h := ((x.mul_const (2 * optical s v w)).const_add (Q v)).fun_add
    ((x.pow 2).mul_const (Q w))
  simpa [Pi.pow_def] using h

/-- Directional canonical momentum, with the positive mass divided out. -/
def momentum (n : ℝ) (Q : V → ℝ) (v w : V) :=
  deriv (fun u : ℝ => -rate n Q (v + u • w)) 0

theorem momentum_eq {Q : V → ℝ} (s : Survey Q) (n : ℝ) {v : V} (w : V)
    (inside : Q v < 1) :
    momentum n Q v w = n * optical s v w / Real.sqrt (1-Q v) := by
  have ne : 1 - Q (v + (0:ℝ) • w) ≠ 0 := by simpa using (sub_pos.mpr inside).ne'
  have d := ((((variation s v w).const_sub 1).sqrt ne).const_mul n).fun_neg
  unfold momentum rate
  rw [d.deriv, zero_smul, add_zero]
  ring

/-- The duality obtained from nondegenerate echo data determines exactly
one release vector for every given differential of the resting rate. -/
theorem duality {Q : V → ℝ} (s : Survey Q) : Function.Injective (optical s) := by
  intro a b eq
  by_contra h
  have e := s.detected (a-b) (sub_ne_zero.mpr h)
  rw [← represents s (a-b), map_sub (optical s), eq, sub_self, LinearMap.zero_apply] at e
  exact lt_irrefl _ e

theorem unique_release [FiniteDimensional ℝ V] {Q : V → ℝ} (s : Survey Q)
    {n : ℝ} (hn : 0 < n) (D : V →ₗ[ℝ] ℝ) :
    ∃! a : V, ∀ w, n * optical s a w = -D w := by
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Module.finrank_linearMap_self ℝ ℝ V).symm).mp (duality s)
  obtain ⟨a, ha⟩ := onto ((-n⁻¹) • D)
  have eq (w : V) : n * optical s a w = -D w := by
    rw [ha, LinearMap.smul_apply, smul_eq_mul]
    field_simp
  refine ⟨a, eq, fun b hb => duality s ?_⟩
  ext w
  exact mul_left_cancel₀ hn.ne' ((hb w).trans (eq w).symm)

/-- Components of any differentiable velocity path at rest.
There is no requirement that the surrounding echo form be constant. -/
theorem cross_deriv {ι : Type*} [Fintype ι] (e : ι → V)
    (v : ι → ℝ → ℝ) (a : ι → ℝ)
    (rest : ∀ i, v i 0 = 0) (acc : ∀ i, HasDerivAt (v i) (a i) 0)
    (B : ℝ → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (w : V)
    (reg : ∀ i, DifferentiableAt ℝ (fun t => B t (e i) w) 0) :
    HasDerivAt (fun t => B t (∑ i, v i t • e i) w)
      (B 0 (∑ i, a i • e i) w) 0 := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  apply HasDerivAt.fun_sum
  intro i _
  simpa [rest i] using (acc i).fun_mul (reg i).hasDerivAt

variable {Q : ℝ → V → ℝ} (s : ∀ t, Survey (Q t))
  {n : ℝ → ℝ} {v : ℝ → V} {a : V}

/-- 'cross' is the scalar chain rule for a velocity with derivative a
at rest. The previous lemma supplies it from component derivatives. -/
theorem change (dn : DifferentiableAt ℝ n 0) (rest : v 0 = 0)
    (dq : DifferentiableAt ℝ (fun t => Q t (v t)) 0) (w : V)
    (cross : HasDerivAt (fun t => optical (s t) (v t) w) (optical (s 0) a w) 0) :
    HasDerivAt (fun t => momentum (n t) (Q t) (v t) w)
      (n 0 * optical (s 0) a w) 0 := by
  have z : Q 0 (v 0) = 0 := by rw [rest, zero (s 0)]
  have near : ∀ᶠ t in 𝓝 (0:ℝ), Q t (v t) < 1 :=
    dq.continuousAt.eventually (gt_mem_nhds (by simpa only [z] using zero_lt_one))
  have ne : 1 - Q 0 (v 0) ≠ 0 := by simp [z]
  have d := (dn.hasDerivAt.fun_mul cross).fun_div
    ((dq.hasDerivAt.const_sub 1).sqrt ne) (by simp [z])
  apply HasDerivAt.congr_of_eventuallyEq _ (near.mono (fun t ht => momentum_eq (s t) (n t) w ht))
  exact d.congr_deriv (by rw [z, rest]; simp)

/-- At fixed zero velocity the spatial derivative is just minus the
directional derivative of the independently measured resting clock. -/
theorem position (A : ℝ → ℝ) {P : ℝ → V → ℝ} (h : ∀ u, Survey (P u))
    {d : ℝ} (da : HasDerivAt A d 0) :
    HasDerivAt (fun u => -rate (A u) (P u) 0) (-d) 0 := by
  simpa [rate, fun u => zero (h u)] using da.fun_neg

/-- Scalar Euler-Lagrange test in each direction w. A is the resting
clock surveyed along the spatial probe, P its echo data. -/
theorem release (dn : DifferentiableAt ℝ n 0) (rest : v 0 = 0)
    (dq : DifferentiableAt ℝ (fun t => Q t (v t)) 0) (w : V)
    (cross : HasDerivAt (fun t => optical (s t) (v t) w) (optical (s 0) a w) 0)
    (A : ℝ → ℝ) (P : ℝ → V → ℝ) (h : ∀ u, Survey (P u))
    {d : ℝ} (da : HasDerivAt A d 0) :
    (deriv (fun t => momentum (n t) (Q t) (v t) w) 0 =
      deriv (fun u => -rate (A u) (P u) 0) 0) ↔ n 0 * optical (s 0) a w = -d := by
  rw [(change s dn rest dq w cross).deriv, (position A h da).deriv]

end ClockRelease
