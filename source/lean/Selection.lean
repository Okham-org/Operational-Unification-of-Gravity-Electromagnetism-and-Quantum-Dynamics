import Higher

/-!
# The minimum ambient dimension for universal sign recovery

A model is tested with every real detector on its unit sphere. Restricting
to n ≥ 2 excludes the empty or zero-dimensional sphere. The minimum over
a class of models is distinct from the dimension of any given system.
-/

namespace SelectionStudy
open Relational HigherStudy FreedomStudy AxialVII
open scoped RealInnerProductSpace

abbrev Direction (n : ℕ) := Point (EuclideanSpace ℝ (Fin n))

def Recovers (n : ℕ) : Prop :=
  ∀ r : Direction n → ℝ, Magnitude displacement r ↔ Signed displacement r

def Angle (n : ℕ) : Prop :=
  ∀ (r : Direction n → ℝ) (q : Direction n),
    (∀ p, 0 ≤ r p ∧ r p ≤ 1) → Magnitude displacement r →
    r q = 1 → r (opposite q) = 0 → ∀ x, r x = (1 + ⟪q.val, x.val⟫) / 2

def eligible : Set ℕ := {n | 2 ≤ n ∧ Admits n ∧ Recovers n}

theorem detector_iff {n : ℕ} (h : 2 ≤ n) : Recovers n ↔ Angle n :=
  (signed_threshold h).trans (angular_threshold h).symm

theorem eligible_iff (n : ℕ) : n ∈ eligible ↔ 3 ≤ n := by
  constructor
  · rintro ⟨hn, _, r⟩
    exact (signed_threshold hn).mp r
  · intro hn
    have d : 2 ≤ n := by omega
    exact ⟨d, (spectrum_iff n).mpr (by omega), (signed_threshold d).mpr hn⟩

theorem least : IsLeast eligible 3 :=
  ⟨(eligible_iff 3).mpr le_rfl, fun n hn => (eligible_iff n).mp hn⟩

/-- This is an existence statement about a projection. None of the
comparison tests supplies a particular projection or response. -/
theorem projection_iff (n : ℕ) :
    n ∈ eligible ↔
      Admits n ∧ ∃ (m : ℕ) (P : E n →ₗ[ℝ] E m), Function.Surjective P ∧ responde m :=
  (eligible_iff n).trans (observed_axial_iff n).symm

/-- Minimality is a separate model-selection requirement. -/
theorem minimal_iff (n : ℕ) :
    IsLeast eligible n ↔ Admits n ∧ responde n := by
  rw [axial_iff]
  exact ⟨fun h => h.unique least, fun h => h.symm ▸ least⟩

theorem higher_example : 4 ∈ eligible ∧ Angle 4 ∧ ¬ responde 4 := by
  refine ⟨(eligible_iff 4).mpr (by decide), (angular_threshold (by decide : 2 ≤ 4)).mpr
    (by decide), fun h => ?_⟩
  have := seleccion h
  omega

end SelectionStudy
