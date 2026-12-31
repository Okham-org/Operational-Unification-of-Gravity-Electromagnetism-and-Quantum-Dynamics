import Horizontal
import PhaseCalibration

/- Ideal collective overlap and finite angular resolution. Fractions of
   turns, not radians, are used throughout the sampling argument. -/
noncomputable section
namespace PhaseSampling
open scoped InnerProductSpace
open SpinPhase

variable {N M B : ℕ} {s η : ℝ}

theorem collective (hs : 0 ≤ s) (hu : s ≤ 1) (N : ℕ) :
    (⟪Horizontal.w s 0, Horizontal.w s 1⟫_ℂ)^N =
      phase (-(N:ℝ)*(s*(2*Real.pi))) := by
  rw [Horizontal.overlap hs hu,PhaseCalibration.product]

def unitPhase (t : ℝ) := phase (t*(2*Real.pi))

theorem same {x y : ℝ} :
    unitPhase x = unitPhase y ↔ ∃ z : ℤ, x-y = (z:ℝ) := by
  rw [unitPhase,unitPhase,closed_iff,← sub_mul]
  simp only [mul_left_inj' (show 2*Real.pi ≠ 0 by positivity)]

theorem unwrap {x y : ℝ} (hx : |x| < 1/2) (hy : |y| < 1/2)
    (e : unitPhase x = unitPhase y) : x = y := by
  obtain ⟨z,h⟩ := same.mp e
  have a : (-1:ℝ) < (z:ℝ) := by linarith [(abs_lt.mp hx).1,(abs_lt.mp hy).2]
  have b : (z:ℝ) < 1 := by linarith [(abs_lt.mp hx).2,(abs_lt.mp hy).1]
  have u : (-1:ℤ) < z := by exact_mod_cast a
  have v : z < (1:ℤ) := by exact_mod_cast b
  rw [show z = 0 by omega,Int.cast_zero] at h
  exact sub_eq_zero.mp h

/-- Each e j is a phase error at a vertex. Adjacent errors cancel except
    at the endpoints. d j is the principal signed increment in turns. -/
theorem finite_scan (hm : 0 < M) (cap : N ≤ B)
    (margin : (B:ℝ)/M + 2*η < 1/2)
    (e d : ℕ → ℝ) (err : ∀ j ≤ M, |e j| ≤ η)
    (obs : ∀ j < M, |d j| < 1/2 ∧
        unitPhase (d j) = unitPhase (-(N:ℝ)/M + (e (j+1) - e j))) :
    |(∑ j ∈ Finset.range M, d j) + N| ≤ 2*η ∧
    ∀ n : ℕ, |(∑ j ∈ Finset.range M, d j) + n| < 1/2 ↔ n = N := by
  have step : (N:ℝ)/M ≤ (B:ℝ)/M :=
    div_le_div_of_nonneg_right (by exact_mod_cast cap) (by positivity)
  have nn : 0 ≤ (N:ℝ)/M := by positivity
  have val (j : ℕ) (hj : j ∈ Finset.range M) :
      d j = -(N:ℝ)/M + (e (j+1) - e j) := by
    have le := Finset.mem_range.mp hj
    have a := abs_le.mp (err j le.le)
    have b := abs_le.mp (err (j+1) le)
    apply unwrap (obs j le).1 _ (obs j le).2
    rw [neg_div,abs_lt]
    constructor <;> linarith
  have total : (∑ j ∈ Finset.range M, d j) + N = e M - e 0 := by
    rw [Finset.sum_congr rfl val,Finset.sum_add_distrib,Finset.sum_range_sub,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    field_simp
    ring
  have bound : |(∑ j ∈ Finset.range M, d j) + N| ≤ 2*η := by
    rw [total,abs_le]
    have a := abs_le.mp (err 0 (Nat.zero_le _))
    have b := abs_le.mp (err M le_rfl)
    constructor <;> linarith
  have close : |(∑ j ∈ Finset.range M, d j) + N| < 1/2 := by linarith
  refine ⟨bound,fun n => ⟨fun h => ?_,fun hn => hn.symm ▸ close⟩⟩
  have z := unwrap h close (same.mpr ⟨(n:ℤ)-N,by push_cast; ring⟩)
  exact_mod_cast add_left_cancel z

end PhaseSampling
