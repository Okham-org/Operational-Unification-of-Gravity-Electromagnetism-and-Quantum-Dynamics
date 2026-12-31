import Envelope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace PathWorkStudy
open MinimumStudy EnvelopeStudy Filter Set MeasureTheory
open scoped Topology Interval

noncomputable section

variable {ι : Type} [Fintype ι]

/-- A local solution branch in the ambient space may cross the boundary.
Only points in the nonnegative orthant will be used to select minima. -/
def LocalBranches (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) : Prop :=
  ∀ E : ι → ℝ, (∀ i, 0 ≤ E i) →
    ∃ U : (ι → ℝ) → (ι → ℝ), DifferentiableAt ℝ U E ∧
      ∀ᶠ B in 𝓝 E, ∀ i, L (U B) i + B i * Real.exp (U B i) = 0

/-- Selection outside the physical load domain is immaterial. -/
def state (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (E : ι → ℝ) : ι → ℝ :=
  Classical.epsilon (fun u => ∀ v, action L E u ≤ action L E v)

def value (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (E : ι → ℝ) : ℝ :=
  action L E (state L E)

/-- Rate of reversible interaction work along a load path. -/
def marginal (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (E dE : ι → ℝ) : ℝ :=
  ∑ i, dE i * (Real.exp (state L E i) - 1)

def line (A B : ι → ℝ) (t : ℝ) := A + t • (B - A)

def work (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (A B : ι → ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, marginal L (line A B t) (B - A)

theorem attains (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (E : ι → ℝ)
    (positive : ∀ a : ι → ℝ, a ≠ 0 → 0 < ∑ i, a i * L a i)
    (loads : ∀ i, 0 ≤ E i) :
    ∀ v, action L E (state L E) ≤ action L E v :=
  Classical.epsilon_spec (global_minimum L E positive loads)

omit [Fintype ι] in
theorem line_nonnegative (A B : ι → ℝ) (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ∀ i, 0 ≤ line A B t i := by
  intro i
  simp only [line, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  linarith only [mul_nonneg (sub_nonneg.mpr ht.2) (ha i), mul_nonneg ht.1 (hb i)]

theorem line_derivative (A B : ι → ℝ) (t : ℝ) :
    HasDerivAt (line A B) (B - A) t := by
  have h := ((hasDerivAt_id' t).smul_const (B - A)).const_add A
  rw [one_smul] at h
  exact h

variable [DecidableEq ι]

theorem state_equilibrium (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (symm : ∀ a b : ι → ℝ, (∑ i, a i * L b i) = ∑ i, b i * L a i)
    (positive : ∀ a : ι → ℝ, a ≠ 0 → 0 < ∑ i, a i * L a i)
    (E : ι → ℝ) (loads : ∀ i, 0 ≤ E i) :
    ∀ i, L (state L E) i + E i * Real.exp (state L E i) = 0 :=
  equilibrium L E _ symm (attains L E positive loads)

theorem unloaded (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (symm : ∀ a b : ι → ℝ, (∑ i, a i * L b i) = ∑ i, b i * L a i)
    (positive : ∀ a : ι → ℝ, a ≠ 0 → 0 < ∑ i, a i * L a i) :
    state L 0 = 0 ∧ value L 0 = 0 := by
  have hn : ∀ i, 0 ≤ (0 : ι → ℝ) i := fun _ => le_rfl
  have eq := unique L 0 (state L 0) 0 symm positive hn
    (state_equilibrium L symm positive 0 hn) (by simp)
  exact ⟨eq, by simp [value, eq, action]⟩

/-- Even if the load curve touches a face, only minimizers on the closed
parameter interval are needed. The ambient branch proves the derivative there. -/
theorem along (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (symm : ∀ a b : ι → ℝ, (∑ i, a i * L b i) = ∑ i, b i * L a i)
    (positive : ∀ a : ι → ℝ, a ≠ 0 → 0 < ∑ i, a i * L a i)
    (branch : LocalBranches L) (E : ℝ → ι → ℝ)
    (loads : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, 0 ≤ E t i)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (dE : ι → ℝ) (hE : HasDerivAt E dE t) :
    ContinuousWithinAt (fun s => state L (E s)) (Icc 0 1) t ∧
    HasDerivWithinAt (fun s => value L (E s)) (marginal L (E t) dE) (Icc 0 1) t := by
  obtain ⟨U, hU, hsol⟩ := branch (E t) (loads t ht)
  have heq : (fun s => state L (E s)) =ᶠ[𝓝[Icc 0 1] t] (U ∘ E) := by
    have e := (hE.continuousAt.eventually hsol).filter_mono
      (nhdsWithin_le_nhds (s := Icc 0 1))
    have p : ∀ᶠ s in 𝓝[Icc 0 1] t, s ∈ Icc (0:ℝ) 1 :=
      eventually_mem_set.mpr self_mem_nhdsWithin
    exact (e.and p).mono fun s hs => unique L (E s) _ _ symm positive (loads s hs.2)
      (state_equilibrium L symm positive (E s) (loads s hs.2)) hs.1
  have hut := hU.hasFDerivAt.comp_hasDerivAt t hE
  have eq : state L (E t) = U (E t) := heq.eq_of_nhdsWithin ht
  refine ⟨hut.continuousAt.continuousWithinAt.congr_of_eventuallyEq heq eq, ?_⟩
  have hw := envelope L E (U ∘ E) t dE _ symm hsol.self_of_nhds hE hut
  unfold marginal
  rw [eq]
  apply hw.hasDerivWithinAt.congr_of_eventuallyEq
  · exact heq.eventually.mono fun s hs => congrArg (action L (E s)) hs
  · exact congrArg (action L (E t)) eq

/-- For every differentiable path with continuous velocity and nonnegative
loads on the closed interval, the integral is genuine and equals the change
in minimum value. Neither integrability nor a global branch is assumed. -/
theorem path (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (symm : ∀ a b : ι → ℝ, (∑ i, a i * L b i) = ∑ i, b i * L a i)
    (positive : ∀ a : ι → ℝ, a ≠ 0 → 0 < ∑ i, a i * L a i)
    (branch : LocalBranches L) (E dE : ℝ → ι → ℝ)
    (loads : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, 0 ≤ E t i)
    (derivative : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt E (dE t) t)
    (velocity : ContinuousOn dE (Icc 0 1)) :
    IntervalIntegrable (fun t => marginal L (E t) (dE t)) volume 0 1 ∧
    (∫ t in (0:ℝ)..1, marginal L (E t) (dE t)) = value L (E 1) - value L (E 0) := by
  have hp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :=
    along L symm positive branch E loads t ht (dE t) (derivative t ht)
  have st : ContinuousOn (fun s => state L (E s)) (Icc 0 1) := fun t ht => (hp t ht).1
  have hc : ContinuousOn (fun t => marginal L (E t) (dE t)) (Icc 0 1) := by
    unfold marginal
    refine continuousOn_finsetSum _ fun i _ => ?_
    have a := (continuous_apply i).comp_continuousOn velocity
    have b := Real.continuous_exp.comp_continuousOn ((continuous_apply i).comp_continuousOn st)
    exact a.mul (b.sub continuousOn_const)
  have hi : IntervalIntegrable (fun t => marginal L (E t) (dE t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le zero_le_one]
  refine ⟨hi, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun t => value L (E t)) zero_le_one ?_ ?_ hi⟩
  · exact fun t ht => (hp t ht).2.continuousWithinAt
  · exact fun t ht => (hp t ⟨ht.1.le, ht.2.le⟩).2.hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem segment (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (symm : ∀ a b : ι → ℝ, (∑ i, a i * L b i) = ∑ i, b i * L a i)
    (positive : ∀ a : ι → ℝ, a ≠ 0 → 0 < ∑ i, a i * L a i)
    (branch : LocalBranches L) (A B : ι → ℝ) (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i) :
    work L A B = value L B - value L A := by
  have h := (path L symm positive branch (line A B) (fun _ => B - A)
    (line_nonnegative A B ha hb) (fun t _ => line_derivative A B t) continuousOn_const).2
  have h0 : line A B 0 = A := by simp [line]
  have h1 : line A B 1 = B := by simp [line]
  rw [h1,h0] at h
  exact h

/-- Two arbitrary nonnegative increments, including overlapping supports.
The initial load may vanish at every site. -/
theorem rectangle (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (symm : ∀ a b : ι → ℝ, (∑ i, a i * L b i) = ∑ i, b i * L a i)
    (positive : ∀ a : ι → ℝ, a ≠ 0 → 0 < ∑ i, a i * L a i)
    (branch : LocalBranches L) (A B : ι → ℝ) (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i) :
    value L 0 = 0 ∧
    work L 0 A + work L A (A+B) = value L (A+B) ∧
    work L 0 B + work L B (A+B) = value L (A+B) := by
  have h0 := (unloaded L symm positive).2
  have hz : ∀ i, 0 ≤ (0 : ι → ℝ) i := fun _ => le_rfl
  have hsum : ∀ i, 0 ≤ (A+B) i := fun i => add_nonneg (ha i) (hb i)
  have step := segment L symm positive branch
  rw [step 0 A hz ha, step 0 B hz hb, step A (A+B) ha hsum, step B (A+B) hb hsum, h0]
  simp

end
end PathWorkStudy
