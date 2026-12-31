import Ritmo
import Modelos
import Principios.Records

/-!
# From operational balance to a testable curve

An arbitrary bounded response can be a share of a fixed total while
the observed progress and all ticks are held fixed. A predictive law
therefore requires additional information. For a family of rate laws
with a linear observation of rates, we give an exact criterion for a
single normalized vector field to be defined on the observed records.
-/
namespace PhysicalTests
noncomputable section
open DimensionModels Ritmo

abbrev Progress := Set.Icc (0 : ℝ) 1

def allocation (g : Progress → Progress) : Account Progress where
  step x y := x ≤ y
  energy _ := 1
  source x := 1 - (g x).val
  observer x := (g x).val
  memory x := x.val
  detected x y := x < y
  tick x y := x < y

theorem arbitrary_share (g : Progress → Progress) :
    Laws (allocation g) ∧ (allocation g).tick ⟨0, by simp⟩ ⟨1, by simp⟩ := by
  constructor
  · constructor
    · intro x y e
      change x < y at e
      exact ⟨e.le,rfl,fun h => e.ne (Subtype.ext h)⟩
    · exact fun _ => zero_lt_one
    · intro x
      exact ⟨sub_nonneg.mpr (g x).property.2, (g x).property.1, sub_add_cancel _ _⟩
    · exact fun _ _ _ => rfl
    · exact fun _ _ h => h
  · exact (zero_lt_one : (0 : ℝ) < 1)

def square (u : Progress) : Progress :=
  ⟨u.val^2, sq_nonneg _, by nlinarith [u.property.1,u.property.2]⟩

theorem no_common_response :
    ¬ ∃ L : ℝ → ℝ, ∀ g : Progress → Progress, Laws (allocation g) →
      ∀ x, (allocation g).observer x = L ((allocation g).memory x) := by
  rintro ⟨L,read⟩
  let x : Progress := ⟨1/2, by constructor <;> norm_num⟩
  have h := (read id (arbitrary_share id).1 x).trans
    (read square (arbitrary_share square).1 x).symm
  norm_num [allocation,square,x] at h

section Dynamics
variable {E J H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup J] [Module ℝ J]

/-- Channel rates are seen only through the specified balance map N.
A common rate in the observable space allows a residual flux in its kernel. -/
theorem flux_iff (N : J →ₗ[ℝ] E) (D : E →L[ℝ] ℝ) (v w : J)
    (hv : 0 < D (N v)) (hw : 0 < D (N w)) :
    relativo D (N v) = relativo D (N w) ↔
       ∃! c : ℝ, 0 < c ∧ w - c • v ∈ LinearMap.ker N := by
  rw [mismo_ritmo_relativo D hv hw]
  simp only [LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero]

/-- H can include a latent state, an experimental condition and a history.
A closed reduced field on the attained observations exists precisely when
each unresolved pair meets the flux test in the same orientation. -/
theorem reduced_field_iff (N : J →ₗ[ℝ] E) (D : S → E →L[ℝ] ℝ)
    (G : H → S) (v : H → J) (pos : ∀ h, 0 < D (G h) (N (v h))) :
    (∃! L : Set.range G → E, ∀ h, relativo (D (G h)) (N (v h)) =
      L (Set.rangeFactorization G h)) ↔
    ∀ x y, G x = G y → ∃! c : ℝ, 0 < c ∧ v y - c • v x ∈ LinearMap.ker N := by
  rw [Principios.rangeReadout_iff]
  constructor
  · intro test x y e
    have same := test x y e
    have px := pos x
    rw [e] at px same
    exact (flux_iff N (D (G y)) _ _ px (pos y)).mp same
  · intro test x y e
    have px := pos x
    rw [e] at px ⊢
    exact (flux_iff N (D (G y)) _ _ px (pos y)).mpr (test x y e)

end Dynamics

/-- Two forward branches with a common driver. -/
theorem branching (a b r : ℝ) (driver : r ≠ 0) :
    a * r / ((a+b) * r) = a / (a+b) := mul_div_mul_right _ _ driver

/-- A monotone product curve is incompatible with a sufficiently large
downward reversal when the progress values are taken as exact. -/
theorem reversal_bound {f : ℝ → ℝ} (mono : Monotone f) {x y u v ε : ℝ}
    (order : x ≤ y) (a : |f x - u| ≤ ε) (b : |f y - v| ≤ ε) :
    (u - v)/2 ≤ ε := by
  linarith only [(abs_le.mp a).1, (abs_le.mp b).2, mono order]

/-- A fixed fit of the ballistic equations has an exact algebraic
reduction. Fitting the reduced relation directly is a different estimator. -/
theorem trajectory (x x₀ y₀ u v a : ℝ) :
    y₀ + v * ((x-x₀)/u) + a * ((x-x₀)/u)^2 =
      y₀ + v/u * (x-x₀) + (a/u^2) * (x-x₀)^2 := by
  rw [div_pow]
  simp only [div_eq_mul_inv]
  ring

/-- A ratio cancels a common exposure. This concerns the estimator
and leaves its statistical uncertainty to the experimental model. -/
theorem exposure (u v t : ℝ) (pos : 0 < t) (den : u + v ≠ 0) :
    (u/t - v/t) / (u/t + v/t) = (u-v)/(u+v) := by
  rw [← sub_div, ← add_div]
  field_simp [pos.ne', den]

end
end PhysicalTests
