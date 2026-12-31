import Eta
import Abel
import Radial
import Reflection
import Path

open Filter Finset Okham.Eta
open scoped Topology ComplexConjugate

noncomputable section
namespace Okham.Octahedron

def Closes (s : ℂ) : Prop :=
  Tendsto (fun k : ℕ => ∑ i ∈ range k, arm s i) atTop (𝓝 0)

/-- En la franja, el cierre del recorrido ordinario equivale a un cero de zeta. -/
theorem closes_iff {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1) :
    Closes s ↔ riemannZeta s = 0 := by
  refine ⟨?_, partial_tendsto_zero h₀ h₁⟩
  intro hc
  have hn : s ≠ 1 := by rintro rfl; simp at h₁
  have hp := tendsto_nhds_unique (partial_tendsto_zeta h₀ hn) hc
  refine (mul_eq_zero.mp hp).resolve_left ?_
  intro h
  have hnorm := congrArg (fun x : ℂ => ‖x‖) (sub_eq_zero.mp h)
  have he : ‖(2 : ℂ) ^ (1 - s)‖ = (2 : ℝ) ^ (1 - s.re) := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 2) (1 - s)
  change ‖(1 : ℂ)‖ = ‖(2 : ℂ) ^ (1 - s)‖ at hnorm
  rw [norm_one, he] at hnorm
  exact (ne_of_lt (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) (sub_pos.mpr h₁))) hnorm

theorem reflected_closure {s : ℂ} (hs : s ∈ stripZeros) : Closes (1 - conj s) := by
  obtain ⟨ha,hb,hc⟩ := mirror_stripZero hs
  exact partial_tendsto_zero ha hb hc

/-- La implicación global buscada para radios medidos es exactamente la proposición de Mathlib. -/
theorem measured_closure_iff_RH :
    (∀ s : ℂ, 0 < s.re → s.re < 1 → Closes s →
      ∀ m n : ℕ, 0 < m → m < n → residual s m n = 0) ↔ RiemannHypothesis := by
  rw [← strip_iff_RH]
  constructor
  · intro h s hs
    rcases hs with ⟨ha,hb,hc⟩
    simpa only [residual_eq s (by decide : 0 < 1) (by decide : 1 < 2)] using
      h s ha hb ((closes_iff ha hb).2 hc) 1 2 (by decide) (by decide)
  · intro h s ha hb hc m n hm hmn
    rw [residual_eq s hm hmn]
    exact h s ⟨ha,hb,(closes_iff ha hb).1 hc⟩

theorem flat_of_closed_path {s : ℂ} (γ : Path s (1 - conj s))
    (hstrip : ∀ t, 0 < (γ t).re ∧ (γ t).re < 1) (hc : ∀ t, Closes (γ t))
    {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    residual s m n = 0 := by
  apply (zero_measured_iff s hm hmn).2
  exact Okham.critical_of_zeta_zero_path γ
    (fun t => (closes_iff (hstrip t).1 (hstrip t).2).1 (hc t))

/-- Dos radios difieren por una potencia real. La fase se conserva. -/
theorem arm_shift (s : ℂ) (d : ℝ) (i : ℕ) :
    arm (s + (d : ℂ)) i = (↑(((i:ℝ) + 1) ^ (-d)) : ℂ) * arm s i := by
  have hn : (i : ℂ) + 1 ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) i]
  rw [arm, arm, neg_add, Complex.cpow_add _ _ hn, Complex.ofReal_cpow (by positivity)]
  push_cast
  ring

theorem reflected_arm (s : ℂ) (i : ℕ) :
    (arm (1 - conj s) i).re = ((i:ℝ) + 1) ^ (-z s.re) * (arm s i).re := by
  have h : 1 - conj s = s + (z s.re : ℂ) := by
    apply Complex.ext <;> simp [z]
    ring
  rw [h, arm_shift]
  simp [Complex.mul_re]

theorem real_closure {s : ℂ} (hc : Closes s) :
    Tendsto (fun k : ℕ => ∑ i ∈ range k, (arm s i).re) atTop (𝓝 0) := by
  have hh := (Complex.continuous_re.tendsto (0 : ℂ)).comp hc
  simpa only [Function.comp_def, Complex.re_sum, Complex.zero_re] using hh

/-- Un cierre con altura positiva requeriría una excursión hacia la izquierda. -/
theorem excursion {s : ℂ} (hs : s ∈ stripZeros) (hpos : 0 < z s.re) :
    ∃ k : ℕ, 1 ≤ k ∧ (∑ i ∈ range (k+1), arm s i).re < -(2 ^ (z s.re) - 1) := by
  have ha := real_closure (s := s) (partial_tendsto_zero hs.1 hs.2.1 hs.2.2)
  have hb := real_closure (reflected_closure hs)
  simp_rw [reflected_arm] at hb
  simp_rw [Complex.re_sum]
  exact OKHAM.dual_excursion _ _ hpos (by simp [arm]) ha hb

/-- Reordenar la pareja reflejada sitúa la excursión en el nodo de altura positiva. -/
theorem obstruction {s : ℂ} (hs : s ∈ stripZeros) (hn : z s.re ≠ 0) :
    ∃ w ∈ stripZeros, observed w = observed s ∧ z w.re = |z s.re| ∧
      ∃ k : ℕ, 1 ≤ k ∧ (∑ i ∈ range (k+1), arm w i).re < -(2 ^ |z s.re| - 1) := by
  rcases lt_or_gt_of_ne hn with h | h
  · have hh : z (1 - conj s).re = |z s.re| := (mirror_data s).2.trans (abs_of_neg h).symm
    have hpos := abs_pos.mpr hn
    rw [← hh] at hpos
    have k := excursion (mirror_stripZero hs) hpos
    rw [hh] at k
    exact ⟨_, mirror_stripZero hs, (mirror_data s).1, hh, k⟩
  · rw [abs_of_pos h]
    exact ⟨s, hs, rfl, rfl, excursion hs h⟩

#print axioms closes_iff
#print axioms reflected_closure
#print axioms measured_closure_iff_RH
#print axioms flat_of_closed_path
#print axioms arm_shift
#print axioms reflected_arm
#print axioms real_closure
#print axioms excursion
#print axioms obstruction

end Okham.Octahedron
