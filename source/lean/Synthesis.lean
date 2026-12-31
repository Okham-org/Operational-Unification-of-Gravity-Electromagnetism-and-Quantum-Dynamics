import Response
import PathWork
import Loop
import Alternative
import Mathlib.Tactic.FinCases

/-!
# Closing the two-site comparison

All assumptions of the local implicit-function theorem are discharged
for the prescribed exponential action. The matrix in the concrete example
is the inverse of the very same linear response used in LoopStudy.
-/
namespace SynthesisStudy
noncomputable section
open Real Set MeasureTheory MinimumStudy PathWorkStudy ResponseStudy
open scoped Interval Topology

section Finite
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (symm : ∀ a b : ι → ℝ, (∑ i, a i * L b i) = ∑ i, b i * L a i)
    (positive : ∀ a : ι → ℝ, a ≠ 0 → 0 < ∑ i, a i * L a i)

include symm positive

theorem independent (E dE : ℝ → ι → ℝ)
    (loads : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, 0 ≤ E t i)
    (derivative : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt E (dE t) t)
    (velocity : ContinuousOn dE (Icc 0 1)) :
    IntervalIntegrable (fun t => marginal L (E t) (dE t)) volume 0 1 ∧
    (∫ t in (0:ℝ)..1, marginal L (E t) (dE t)) = value L (E 1) - value L (E 0) :=
  PathWorkStudy.path L symm positive (branch L symm positive) E dE loads derivative velocity

theorem same_order (A B : ι → ℝ) (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i) :
    work L 0 A + work L A (A+B) = work L 0 B + work L B (A+B) := by
  obtain ⟨_,x,y⟩ := rectangle L symm positive (branch L symm positive) A B ha hb
  exact x.trans y.symm

/-- Symmetry for measured rates at interior loads, including the
identification of the local branch with the minimizing configuration. -/
theorem interchange (E : ι → ℝ) (pos : ∀ i, 0 < E i) :
    ∃ D : (ι → ℝ) →L[ℝ] (ι → ℝ),
      HasStrictFDerivAt (rates ∘ state L) D E ∧
      ∀ i j, D (Pi.single i 1) j = D (Pi.single j 1) i := by
  have loads (i : ι) := (pos i).le
  obtain ⟨U, _, eq, diff, symmetry⟩ := equilibrium_response L E (state L E)
    symm positive loads (state_equilibrium L symm positive E loads)
  have region : ∀ᶠ B in 𝓝 E, ∀ i, 0 ≤ B i := by
    apply Filter.eventually_all.mpr
    intro i
    exact (continuous_apply i).continuousAt.eventually (le_mem_nhds (pos i))
  have agree : rates ∘ state L =ᶠ[𝓝 E] rates ∘ U := by
    filter_upwards [eq, region] with B he hn
    exact congrArg rates (EnvelopeStudy.unique L B _ _ symm positive hn
      (state_equilibrium L symm positive B hn) he)
  refine ⟨_,diff.congr_of_eventuallyEq agree.symm,?_⟩
  intro i j
  simpa [Pi.single_apply] using symmetry (Pi.single j 1) (Pi.single i 1)

end Finite

abbrev Pair := Fin 2 → ℝ

/-- Unit diagonal and off-diagonal 1/2 for the linear Green matrix K. -/
def green (w : Pair) (i : Fin 2) := if i=0 then w 0+w 1/2 else w 0/2+w 1

def stiffness : Pair →ₗ[ℝ] Pair where
  toFun w i := if i=0 then (4*w 0-2*w 1)/3 else (4*w 1-2*w 0)/3
  map_add' v w := by
    funext i
    simp only [Pi.add_apply]
    split <;> ring
  map_smul' t v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split <;> ring

theorem inverse (w : Pair) : stiffness (green w) = w := by
  funext i
  fin_cases i <;> norm_num [green, stiffness] <;> ring

theorem symmetric_pair (v w : Pair) :
    (∑ i, v i * stiffness w i) = ∑ i, w i * stiffness v i := by
  norm_num [stiffness, Fin.sum_univ_two]
  ring

theorem positive_pair (w : Pair) (ne : w ≠ 0) : 0 < ∑ i, w i * stiffness w i := by
  have h : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
    by_contra! hz
    exact ne (by funext i; fin_cases i <;> simp [hz])
  norm_num [stiffness, Fin.sum_univ_two]
  rcases h with h | h
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (w 1), sq_nonneg (w 0 - w 1)]
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (w 0), sq_nonneg (w 0 - w 1)]

def left : Pair := Pi.single 0 LoopStudy.a
def right : Pair := Pi.single 1 LoopStudy.b

theorem compare_orders :
    LoopStudy.path (1/2) LoopStudy.a LoopStudy.b -
      LoopStudy.path (1/2) LoopStudy.b LoopStudy.a = 3/32 ∧
    work stiffness 0 left + work stiffness left (left + right) -
      (work stiffness 0 right + work stiffness right (left + right)) = 0 := by
  have h : 0 < log 2 := log_pos (by norm_num)
  refine ⟨LoopStudy.exact_gap, sub_eq_zero.mpr
    (same_order stiffness symmetric_pair positive_pair left right ?_ ?_)⟩
  · intro i
    simp only [left, Pi.single_apply, LoopStudy.a]
    split <;> linarith
  · intro i
    simp only [right, Pi.single_apply, LoopStudy.b]
    split <;> linarith

/-- A one-site observation at fixed unit stiffness. Half rate is
attained in the exponential model at exactly two times log two. -/
theorem half_rate (E : ℝ) :
    (∃ x : ℝ, x + E * exp x = 0 ∧ exp x = 1/2) ↔ E = 2 * log 2 := by
  have h : exp (-log 2) = 1/2 := by
    rw [exp_neg, exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  constructor
  · rintro ⟨x, eq, val⟩
    have where_x := exp_injective (val.trans h.symm)
    rw [val, where_x] at eq
    linarith
  · rintro rfl
    exact ⟨-log 2, by rw [h]; ring, h⟩

theorem half_rate_separation :
    2 * log 2 < AlternativeStudy.load ∧
    AlternativeStudy.rate AlternativeStudy.site = 1/2 ∧
    (∀ v, AlternativeStudy.action AlternativeStudy.site AlternativeStudy.load ≤
          AlternativeStudy.action v AlternativeStudy.load) ∧
    ¬ ∃ x : ℝ, x + AlternativeStudy.load * exp x = 0 ∧ exp x = 1/2 := by
  have h : (2 : ℝ) < exp (15/16) := by
    rw [show (15:ℝ)/16 = 15/32 + 15/32 by norm_num, exp_add]
    nlinarith [add_one_le_exp (15/32 : ℝ)]
  have l := (log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 2)).mpr h
  have a : 2 * log 2 < AlternativeStudy.load := by unfold AlternativeStudy.load; linarith
  exact ⟨a, AlternativeStudy.rate_at_site.1,
    (AlternativeStudy.unique_global_minimum _).mpr rfl, fun q => a.ne' ((half_rate _).mp q)⟩

end
end SynthesisStudy
