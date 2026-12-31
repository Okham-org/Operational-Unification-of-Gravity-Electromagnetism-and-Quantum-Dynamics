import Unified
import Principios.Representation

/-!
# Principle VII on comparisons

The first record gives the site and the trial displacement. It must
determine a scalar contrast. The contrast is itself a second record.
It must support an autonomous update for each displacement of the site.
-/

namespace ComparisonStudy
noncomputable section
open Relational TransportStudy JointStudy UnifiedStudy Principios

variable {X D : Type*} {δ : X → X → D} {W : ℝ → X → ℝ}

abbrev Sample (X : Type*) := ℝ × X × X

def label (δ : X → X → D) (p : Sample X) := (p.1, δ p.2.1 p.2.2)
def contrast (W : ℝ → X → ℝ) (p : Sample X) := |W p.1 p.2.1 - W p.1 p.2.2|
def relocate (d : ℝ) (p : Sample X) : Sample X := (p.1 + d, p.2)

def Readable (δ : X → X → D) (W : ℝ → X → ℝ) : Prop :=
  ∃! L : Set.range (label δ) → ℝ, ∀ p,
    contrast W p = L (Set.rangeFactorization (label δ) p)

def Predictable (W : ℝ → X → ℝ) : Prop :=
  ∀ d : ℝ, ∃! U : Set.range (contrast W) → Set.range (contrast W), ∀ p,
    Set.rangeFactorization (contrast W) (relocate d p) =
      U (Set.rangeFactorization (contrast W) p)

theorem readable_iff : Readable δ W ↔ ∀ i, Magnitude δ (W i) := by
  rw [Readable, rangeReadout_iff]
  constructor
  · intro read i x y z w e
    exact read (i,x,y) (i,z,w) (Prod.ext rfl e)
  · rintro laws ⟨i,x,y⟩ ⟨j,z,w⟩ e
    have same : i = j := congrArg Prod.fst e
    subst j
    exact laws i x y z w (congrArg Prod.snd e)

/-- This equivalence has no calibration, bounds, geometry or clock model. -/
theorem principle_iff : Matches δ W ↔ Readable δ W ∧ Predictable W := by
  constructor
  · intro h
    refine ⟨readable_iff.mpr (at_site h), fun d => (representedStep_iff _ _).mpr ?_⟩
    rintro ⟨i,x,y⟩ ⟨j,z,w⟩ e
    exact h i j x y z w e d x y z w rfl rfl
  · rintro ⟨read, pred⟩ i j x y z w same d x' y' z' w' e f
    have inv := readable_iff.mp read
    rw [← inv (i+d) _ _ _ _ e, ← inv (j+d) _ _ _ _ f]
    exact (representedStep_iff _ _).mp (pred d) (i,x,y) (j,z,w) same

/-- On the experimental domain the two representation requirements are
jointly equivalent to the full prediction with two free coefficients. -/
theorem prediction_iff {M : Family} (c : Standards M) :
    (Readable delta M ∧ Predictable M) ↔
      ∃! params : ℝ × ℝ, Prediction M params.1 params.2 :=
  principle_iff.symm.trans (classification c)

/-- The update on an attained contrast has a uniquely determined value. -/
theorem update_formula {a : ℝ → X} (c : Reference δ W a)
    (law : Matches δ W) :
    ∃! k : ℝ, ∀ (d : ℝ) (p : Sample X),
      contrast W (relocate d p) = Real.exp (k*d) * contrast W p := by
  obtain ⟨_, k, s, _⟩ := (matches_iff c).mp law
  have formula (d : ℝ) (p : Sample X) :
      contrast W (relocate d p) = Real.exp (k*d) * contrast W p := by
    rcases p with ⟨i,x,y⟩
    change |W (i+d) x - W (i+d) y| = Real.exp (k*d) * |W i x - W i y|
    rw [scaled_interval s (i+d), scaled_interval s i, mul_add, Real.exp_add]
    ring
  refine ⟨k, formula, ?_⟩
  intro l other
  have e := (other 1 (0,a 1,a 0)).symm.trans (formula 1 (0,a 1,a 0))
  have one : contrast W (0,a 1,a 0) = 1 := by
    change |rate W a 0| = 1
    rw [c.unit, abs_one]
  rwa [one, mul_one, mul_one, mul_one, mul_one, Real.exp_eq_exp] at e

end
end ComparisonStudy
