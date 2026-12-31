import Coupling
import Transform

/-!
# Response of a uniformly coupled network

The shared part of the linearized field enters each response through a
single scalar. The two chosen perturbations induce an invertible linear
change of the three profile coordinates, common to every site.
-/

namespace InteractionStudy
noncomputable section
open Real Matrix PathWorkStudy GeometryStudy ReadingStudy CouplingStudy TransformStudy
open ResponseStudy

variable {ι : Type} [Fintype ι]

def scale (r : ℝ) (E : ι → ℝ) := exp (offset r (state (coupled ι r) E))

def displacement (r : ℝ) (E v : ι → ℝ) :=
  -(response (coupled ι r) E (state (coupled ι r) E) v)

def shared (r : ℝ) (E v : ι → ℝ) := offset r (displacement r E v)

theorem read_response (r : ℝ) (E v : ι → ℝ) (i : ι) :
    responseGram (coupled ι r) E v i = clocks (coupled ι r) E i * displacement r E v i := by
  rw [responseGram,KernelStudy.gram_apply,Pi.neg_apply,susceptibility_apply,
    displacement,Pi.neg_apply,mul_neg]
  rfl

theorem rate (r : ℝ) (E : ι → ℝ) (i : ι) :
    clocks (coupled ι r) E i = scale r E * exp (-level r E i) :=
  rate_factor r E i

variable [DecidableEq ι] {r : ℝ} (cap : r * Fintype.card ι < 1)
variable (E : ι → ℝ) (loads : ∀ i, 0 ≤ E i)
include cap loads

theorem motion (v : ι → ℝ) (i : ι) :
    displacement r E v i =
      (clocks (coupled ι r) E i * v i + shared r E v)/(1+level r E i) := by
  have den := nonnegative cap E loads i
  rw [eq_div_iff (by linarith : 1 + level r E i ≠ 0)]
  have he : hessian (coupled ι r) E (state (coupled ι r) E) (displacement r E v) =
      sourceDerivative (coupled ι r) E (state (coupled ι r) E) v := by
    rw [displacement, map_neg, linearized _ _ _ (CouplingStudy.positive cap) loads, neg_neg]
  have hi := congrFun he i
  rw [hessian_apply, coupled_apply, source_apply] at hi
  rw [level_eq cap E loads]
  unfold shared offset clocks rates
  linarith only [hi]

theorem fractional (i : ι) :
    displacement r E E i = (level r E i + shared r E E)/(1+level r E i) := by
  rw [motion cap E loads, mul_comm, level_eq cap E loads]
  rfl

/-- If the common response to a fractional change were one, every
local displacement would be one, contradicting positive grounding. -/
theorem nonsingular_shift : shared r E E ≠ 1 := by
  intro eq
  have h : displacement r E E = fun _ => 1 := by
    funext i
    have pos := nonnegative cap E loads i
    rw [fractional cap E loads,eq,add_comm (level r E i),div_self (by linarith)]
  unfold shared offset at eq
  rw [h] at eq
  have bad : r * (Fintype.card ι : ℝ) = 1 := by simpa using eq
  exact cap.ne bad

theorem profile_transform (i : ι) :
    signal (coupled ι r) E i =
      profile (level r E i) ᵥ* transform (scale r E) (shared r E (fun _ => 1)) (shared r E E) := by
  rw [TransformStudy.row _ _ _ _ (nonnegative cap E loads i)]
  simp only [signal,read_response,fractional cap E loads]
  rw [motion cap E loads (fun _ => 1),mul_one,rate]

theorem rates_classify (i j : ι) :
    clocks (coupled ι r) E i = clocks (coupled ι r) E j ↔ E i = E j := by
  rw [rate,rate,mul_right_inj' (show scale r E ≠ 0 from (exp_pos _).ne'), exp_injective.eq_iff, neg_inj]
  have hi := scaled_load cap E loads i
  have hj := scaled_load cap E loads j
  constructor
  · intro h
    rw [h] at hi
    exact hi.trans hj.symm
  · intro h
    have eq := hi.symm.trans (h.trans hj)
    have same := (div_left_inj₀ (exp_pos _).ne').mp eq
    rcases lt_trichotomy (level r E i) (level r E j) with lt | eq | gt
    · exact ((load_strict (nonnegative cap E loads i) lt).ne same).elim
    · exact eq
    · exact ((load_strict (nonnegative cap E loads j) gt).ne same.symm).elim

end
end InteractionStudy
