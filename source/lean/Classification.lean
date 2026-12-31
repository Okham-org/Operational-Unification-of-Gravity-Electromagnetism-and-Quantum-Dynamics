import Uniform
import CenteredColumns

/-!
# An exact classification and a finite test

For the three-channel protocol, the dimension formula holds at every
nonnegative load exactly for a scaled identity plus a constant matrix.
A single equal-load configuration and one calibrated single-site load
per site suffice, with the calibration taken at zero load.
The diffusion sign can be imposed separately.
-/

namespace ClassificationStudy
noncomputable section
open Real ObstructionStudy RigidityStudy SingleLoadStudy CouplingStudy

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
variable (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))

def Uniform : Prop :=
  ∃ p r : ℝ, 0 < p ∧ r * Fintype.card ι < 1 ∧ L = p • coupled ι r

theorem sufficient (h : Uniform L) : LevelLaw L := by
  obtain ⟨p,r,hp,hc,rfl⟩ := h
  exact ScaleStudy.scaled_law hp hc

variable (sy : ∀ a b : ι → ℝ, (∑ i, a i * L b i) = ∑ i, b i * L a i)
variable (pos : ∀ w : ι → ℝ, w ≠ 0 → 0 < ∑ i, w i * L w i)
include sy pos

theorem from_tests (law : Checks L) : Uniform L := by
  obtain ⟨a,b,ne⟩ := exists_pair_ne ι
  obtain ⟨p,hp,hc,he⟩ := UniformStudy.reconstruct L sy pos law a b ne.symm
    (CenteredColumnsStudy.peak L sy pos law a b ne.symm)
    (CenteredColumnsStudy.flat L sy pos law)
  exact ⟨p,_,hp,hc,he⟩

theorem classification : LevelLaw L ↔ Uniform L :=
  ⟨fun h => from_tests L sy pos (required_tests L h), sufficient L⟩

theorem finite_test : LevelLaw L ↔ Checks L :=
  ⟨required_tests L, fun h => sufficient L (from_tests L sy pos h)⟩

theorem diffusive (off : Diffusive L) :
    LevelLaw L ↔ ∃ p r : ℝ, 0 < p ∧ 0 ≤ r ∧ r * Fintype.card ι < 1 ∧ L = p • coupled ι r := by
  constructor
  · intro h
    have chk := required_tests L h
    obtain ⟨a,b,ne⟩ := exists_pair_ne ι
    obtain ⟨p,hp,hc,he⟩ := UniformStudy.reconstruct L sy pos chk a b ne.symm
      (RigidityStudy.peak L sy pos chk off a b ne.symm)
      (CenteredColumnsStudy.flat L sy pos chk)
    exact ⟨p,_,hp,mul_nonneg (RigidityStudy.nonnegative L sy pos chk off a b)
      (grounded L sy pos chk a).le,hc,he⟩
  · rintro ⟨p,r,hp,_,hc,he⟩
    exact sufficient L ⟨p,r,hp,hc,he⟩

end
end ClassificationStudy
