import Unified
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# When does mechanical calibration determine the weight of an excitation?

A change in inventory is a signed vector. Additivity models independent
combinations and reversal. S lists the reversible substitutions available
at fixed energy. Its real vector space structure assumes divisibility.
Neither these substitutions nor their costs follow from the three operational
postulates. The results are conditional on this experimental model.
-/

namespace WeightStudy
noncomputable section
open ClockStudy Filter Topology

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-! ## Work of a closed substitution cycle -/

/-- W is the difference of the two lifting works, referred to the base.
P is the remaining work of conversion, transport and reset. The signed
height h can vary on both sides of zero. No gain means that completing
a cycle cannot cost less than the zero-height cycle, normalized to zero. -/
def NoGain (S : Submodule ℝ V) (W P : V → ℝ → ℝ) : Prop :=
  ∀ s ∈ S, IsLocalMin (fun h => W s h + P s h) 0

/-- F is the support force difference. No gain fixes only the sum of
the force difference and the remaining work gradient. -/
theorem cycle_balance {S : Submodule ℝ V} {W P : V → ℝ → ℝ} {F D : V → ℝ}
    (cycle : NoGain S W P)
    (lift : ∀ s ∈ S, HasDerivAt (W s) (F s) 0)
    (other : ∀ s ∈ S, HasDerivAt (P s) (D s) 0) :
    ∀ s ∈ S, F s + D s = 0 := by
  intro s hs
  exact (cycle s hs).hasDerivAt_eq_zero ((lift s hs).add (other s hs))

/-- If the remaining work is unrestricted, it can mask any lifting law. -/
theorem compensating_work (S : Submodule ℝ V) (W : V → ℝ → ℝ) :
    NoGain S W (fun s h => -(W s h)) := by
  intro s _
  show ∀ᶠ h in 𝓝 (0 : ℝ), W s 0 + -W s 0 ≤ W s h + -W s h
  simp

/-- The extra physical condition on substitutions is zero first derivative
of the remaining work. Additivity of lifting responses is separate. -/
theorem neutral_of_cycle {S : Submodule ℝ V} {W P : V → ℝ → ℝ} {F : V →+ ℝ}
    (cycle : NoGain S W P)
    (lift : ∀ s ∈ S, HasDerivAt (W s) (F s) 0)
    (free : ∀ s ∈ S, HasDerivAt (P s) 0 0) :
    ∀ s ∈ S, F s = 0 := by
  simpa only [add_zero] using cycle_balance (F := F) (D := fun _ => 0) cycle lift free

omit [Module ℝ V] in
/-- Additivity of the support response follows if independent lifting
works add, without first assuming additivity of their derivatives. -/
theorem force_additive {W : V → ℝ → ℝ} {F : V → ℝ}
    (lift : ∀ s, HasDerivAt (W s) (F s) 0)
    (combine : ∀ x y h, W (x + y) h = W x h + W y h) :
    ∃ f : V →+ ℝ, ∀ s, f s = F s := by
  have add (x y : V) : F (x + y) = F x + F y := by
    have h := lift (x + y)
    rw [show W (x + y) = fun t => W x t + W y t from funext (combine x y)] at h
    exact h.unique ((lift x).add (lift y))
  have zero : F 0 = 0 := by
    have z := add 0 0
    rw [zero_add] at z
    linarith
  exact ⟨⟨⟨F,zero⟩,add⟩,fun _ => rfl⟩

/-- Every neutral additive law can itself be realized by additive lifting
works and closed, cost-free cycles on S. This includes the countermodels. -/
theorem cycle_realization {S : Submodule ℝ V} {F : V →+ ℝ}
    (neutral : ∀ s ∈ S, F s = 0) :
    ∃ W : V → ℝ → ℝ, NoGain S W (fun _ _ => 0) ∧
      (∀ s, HasDerivAt (W s) (F s) 0) ∧
      (∀ x y h, W (x + y) h = W x h + W y h) := by
  refine ⟨fun s h => F s * h, ?_, ?_, ?_⟩
  · intro s hs
    show ∀ᶠ h in 𝓝 (0 : ℝ), F s * 0 + 0 ≤ F s * h + 0
    simp [neutral s hs]
  · intro s
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (F s)
  · intro x y h
    simp only [map_add, add_mul]

/-! ## Calibration and identification -/

/-- A single mechanical standard a has measured force L. A one-sided local
bound is imposed only on scaled copies of a. -/
structure Calibrated (S : Submodule ℝ V) (a : V) (L : ℝ) (F : V →+ ℝ) : Prop where
  neutral : ∀ s ∈ S, F s = 0
  reading : F a = L
  bound : LocalCeiling (fun t : ℝ => F (t • a))

variable {S : Submodule ℝ V} {E : V →ₗ[ℝ] ℝ} {a x : V} {L : ℝ}

/-- The calibration line is real-linear without a regularity assumption
on the responses away from it. -/
theorem calibration_line {F : V →+ ℝ} (p : Calibrated S a L F) (t : ℝ) :
    F (t • a) = L*t := by
  have mag : Relational.Magnitude (fun u v : ℝ => u-v) (fun u : ℝ => F (u • a)) := by
    intro i j k l e
    change i - j = k - l at e
    rw [← map_sub, ← map_sub, ← sub_smul, ← sub_smul, e]
  simpa only [one_smul, p.reading] using JointStudy.slope mag p.bound (by simp) t

/-- The residual is the difference between the test change and the
energy-matched quantity of the independent reference. -/
def residual (E : V →ₗ[ℝ] ℝ) (a x : V) := x - (E x / E a) • a

theorem residual_energy (ha : E a ≠ 0) (x : V) : E (residual E a x) = 0 := by
  simp [residual, div_mul_cancel₀ _ ha]

theorem identified {F : V →+ ℝ} (p : Calibrated S a L F)
    (covered : residual E a x ∈ S) : F x = L * (E x / E a) := by
  have e := p.neutral _ covered
  rw [residual, map_sub, calibration_line p, sub_eq_zero] at e
  exact e

/-- Every real-linear response satisfying the substitution tests and the
single calibration is admissible. -/
theorem linear_calibrated {F : V →ₗ[ℝ] ℝ}
    (neutral : ∀ s ∈ S, F s = 0) (ref : F a = L) :
    Calibrated S a L F.toAddMonoidHom := by
  refine ⟨neutral, ref, ceiling_of_continuous ?_⟩
  change Continuous (fun t : ℝ => F (t • a))
  simp only [map_smul, smul_eq_mul]
  exact continuous_id.mul continuous_const

/-- The class being quantified over is nonempty for any reference
reading, even when all energy-neutral substitutions are available. -/
theorem compatible (preserve : S ≤ LinearMap.ker E) (ha : E a ≠ 0) (L : ℝ) :
    ∃ F : V →+ ℝ, Calibrated S a L F := by
  let F : V →ₗ[ℝ] ℝ := (L / E a) • E
  refine ⟨F.toAddMonoidHom, linear_calibrated ?_ ?_⟩
  · intro s hs
    have en : E s = 0 := preserve hs
    simp [F, en]
  · simp [F, div_mul_cancel₀ _ ha]

/-- A missing substitution leaves a separately conserved linear quantity
that vanishes on the reference but detects the target. -/
theorem separating_charge (preserve : S ≤ LinearMap.ker E) (ha : E a ≠ 0)
    (gap : residual E a x ∉ S) :
    ∃ Q : V →ₗ[ℝ] ℝ, (∀ s ∈ S, Q s = 0) ∧ Q a = 0 ∧ Q x ≠ 0 := by
  obtain ⟨f, ne, zero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem gap inferInstance
  let Q : V →ₗ[ℝ] ℝ := f - (f a / E a) • E
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro s hs
    have z : f s ∈ S.map f := ⟨s,hs,rfl⟩
    rw [zero, Submodule.mem_bot] at z
    have en : E s = 0 := preserve hs
    simp [Q,z,en]
  · simp [Q, div_mul_cancel₀ _ ha]
  · have eq : Q x = f (residual E a x) := by
      simp only [Q, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, residual,
        map_sub, map_smul]
      ring
    exact eq.symm ▸ ne

/-- Whenever the substitution is missing, every target value is possible,
even among real-linear forces. The same calibration and the same set of
available substitutions are used for each value. -/
theorem arbitrary_force (preserve : S ≤ LinearMap.ker E) (ha : E a ≠ 0)
    (gap : residual E a x ∉ S) (L y : ℝ) :
    ∃ F : V →ₗ[ℝ] ℝ, Calibrated S a L F.toAddMonoidHom ∧ F x = y := by
  obtain ⟨Q, neutral, ref, qx⟩ := separating_charge preserve ha gap
  let alpha := (y - (L / E a) * E x) / Q x
  let F : V →ₗ[ℝ] ℝ := (L / E a) • E + alpha • Q
  refine ⟨F, linear_calibrated ?_ ?_, ?_⟩
  · intro s hs
    have en : E s = 0 := preserve hs
    simp [F, en, neutral _ hs]
  · simp [F,ref, div_mul_cancel₀ _ ha]
  · simp only [F, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      alpha, div_mul_cancel₀ _ qx]
    ring

/-- A necessary and sufficient test for the force of one excitation. -/
theorem identification_iff (preserve : S ≤ LinearMap.ker E) (ha : E a ≠ 0) :
    (∀ F : V →+ ℝ, Calibrated S a L F → F x = L * (E x / E a)) ↔
      residual E a x ∈ S := by
  constructor
  · intro all
    by_contra gap
    obtain ⟨F, p, e⟩ := arbitrary_force preserve ha gap L (L * (E x / E a) + 1)
    have h : F x = L * (E x / E a) := all _ p
    linarith
  · exact fun cover _ p => identified p cover

/-- All forces are fixed by one reference precisely when every
energy-neutral difference belongs to the available substitution space. -/
theorem universal_iff (preserve : S ≤ LinearMap.ker E) (ha : E a ≠ 0) :
    (∀ F : V →+ ℝ, Calibrated S a L F → ∀ x, F x = L * (E x / E a)) ↔
      S = LinearMap.ker E := by
  constructor
  · intro all
    refine le_antisymm preserve ?_
    intro z hz
    have mem : residual E a z ∈ S := (identification_iff preserve ha).mp
      (fun F p => all F p z)
    have ze : E z = 0 := hz
    simpa [residual, ze] using mem
  · intro eq F p z
    apply identified p
    rw [eq]
    exact residual_energy ha z

/-- If the available substitutions preserve precisely E and a second
linear label Q, two changes are interchangeable after scaling the standard
exactly when the label also agrees. A nonzero label need not obstruct a
transition whose *change* in label is zero for a neutral standard. -/
theorem charge_test (ha : E a ≠ 0) (Q : V →ₗ[ℝ] ℝ) :
    (∀ F : V →+ ℝ, Calibrated (LinearMap.ker E ⊓ LinearMap.ker Q) a L F →
      F x = L * (E x / E a)) ↔ Q x = (E x / E a) * Q a := by
  rw [identification_iff (S := LinearMap.ker E ⊓ LinearMap.ker Q) inf_le_left ha,
    Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker,
    and_iff_right (residual_energy ha x)]
  rw [residual, map_sub, map_smul, smul_eq_mul, sub_eq_zero]

/-! ## Mechanical and spectroscopic consequences -/

/-- The calibration F(a) = g m uses the standard only. Rest energy is
an additional input for the standard and the transition. No force on the
transition enters the right side of the equivalence. -/
theorem weight_iff {c m dm g : ℝ} (hc : 0 < c) (hm : 0 < m)
    (preserve : S ≤ LinearMap.ker E)
    (standard : E a = m * c^2) (test : E x = dm * c^2) :
    (∀ F : V →+ ℝ, Calibrated S a (g*m) F → F x = g*dm) ↔
      x - (dm/m) • a ∈ S := by
  have ha : E a ≠ 0 := by rw [standard]; positivity
  have ratio : E x / E a = dm / m := by
    rw [standard, test, mul_div_mul_right _ _ (by positivity : c^2 ≠ 0)]
  have h := identification_iff (x := x) (L := g*m) preserve ha
  rw [residual, ratio, show g*m*(dm/m) = g*dm by field_simp] at h
  exact h

/-- An independent emission and transport experiment must justify the
first-order cycle identity F(x) = E(x) k. The equivalence is about what
is forced across all admissible forces, rather than a single measured k. -/
theorem gradient_iff {c m dm g : ℝ} (hc : 0 < c) (hm : 0 < m) (hd : 0 < dm)
    (preserve : S ≤ LinearMap.ker E)
    (standard : E a = m * c^2) (test : E x = dm * c^2) :
    (∀ F : V →+ ℝ, Calibrated S a (g*m) F →
      ∀ k : ℝ, F x = E x * k → k = g/c^2) ↔ x - (dm/m) • a ∈ S := by
  rw [← weight_iff (g := g) hc hm preserve standard test]
  have ne : E x ≠ 0 := by rw [test]; positivity
  have e : E x * (g/c^2) = g * dm := by rw [test]; field_simp
  constructor
  · intro h F p
    have k := h F p (F x / E x) (mul_div_cancel₀ _ ne).symm
    rw [← e, ← k, mul_div_cancel₀ _ ne]
  · intro h F p k cycle
    apply mul_left_cancel₀ ne
    rw [← cycle, h F p, e]

end
end WeightStudy
