import Geometry

/-!
# Reflexión de los ceros y ambigüedad de la proyección

Se obtiene la simetría de la función zeta a partir de resultados de Mathlib.
La inyectividad al proyectar los ceros implica la hipótesis de Riemann y viceversa.
-/

noncomputable section

namespace Okham.Octahedron

open scoped ComplexConjugate

/-- El cociente por el factor gamma permite reflejar un cero de zeta
cuando dicho factor es distinto de cero. -/
theorem one_sub_zero {s : ℂ} (h₀ : s ≠ 0) (h₁ : s ≠ 1)
    (hγ : Complex.Gammaℝ s ≠ 0) (hs : riemannZeta s = 0) :
    riemannZeta (1 - s) = 0 := by
  rw [riemannZeta_def_of_ne_zero h₀] at hs
  have hc : completedRiemannZeta s = 0 := (div_eq_zero_iff.mp hs).resolve_right hγ
  rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr h₁.symm),
      completedRiemannZeta_one_sub, hc, zero_div]

/-- Las exclusiones aritméticas de Mathlib implican la pertenencia a la franja abierta. -/
theorem zero_in_strip {s : ℂ} (hs : riemannZeta s = 0)
    (ht : ¬ ∃ n : ℕ, s = -2 * (n + 1)) : 0 < s.re ∧ s.re < 1 := by
  have h₁ : s.re < 1 := lt_of_not_ge (fun h => riemannZeta_ne_zero_of_one_le_re h hs)
  have hn : s ≠ 1 := by
    intro h
    simp [h] at h₁
  have h₀ : s ≠ 0 := by
    intro h
    norm_num [h, riemannZeta_zero] at hs
  have hγ : Complex.Gammaℝ s ≠ 0 := by
    intro hc
    obtain ⟨n, he⟩ := Complex.Gammaℝ_eq_zero_iff.mp hc
    cases n with
    | zero => exact h₀ (by simpa using he)
    | succ k =>
      exact ht ⟨k, by simpa only [Nat.cast_succ, neg_mul] using he⟩
  have hr := one_sub_zero h₀ hn hγ hs
  refine ⟨?_, h₁⟩
  by_contra! h
  have hge : 1 ≤ (1 - s).re := by
    rw [Complex.sub_re, Complex.one_re]
    linarith
  exact riemannZeta_ne_zero_of_one_le_re hge hr

/-- En la franja, un cero y su reflejo vertical tienen exactamente el mismo tiempo. -/
theorem reflect_zero {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1)
    (hs : riemannZeta s = 0) : riemannZeta (1 - conj s) = 0 := by
  have hn₀ : s ≠ 0 := by intro h; simp [h] at h₀
  have hn₁ : s ≠ 1 := by intro h; simp [h] at h₁
  have hr := one_sub_zero hn₀ hn₁ (Complex.Gammaℝ_ne_zero_of_re_pos h₀) hs
  simpa only [riemannZeta_conj, map_sub, map_one, map_zero] using
    (show riemannZeta (conj (1 - s)) = 0 from by rw [riemannZeta_conj, hr, map_zero])

/-- Ceros de la franja crítica abierta. -/
def stripZeros : Set ℂ := {s | 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0}

/-- Retenemos el tiempo al olvidar la tercera componente espacial. -/
def observed (s : ℂ) : (ℝ × ℝ) × ℝ := (project (node s.re), s.im)

theorem mirror_data (s : ℂ) :
    observed (1 - conj s) = observed s ∧ z (1 - conj s).re = -z s.re := by
  simp [observed, node, project, reflect_q, reflect_z]

theorem mirror_stripZero {s : ℂ} (h : s ∈ stripZeros) : 1 - conj s ∈ stripZeros := by
  rcases h with ⟨h₀, h₁, hs⟩
  refine ⟨?_, ?_, reflect_zero h₀ h₁ hs⟩ <;>
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re] <;> linarith

theorem strip_iff_RH :
    (∀ s ∈ stripZeros, z s.re = 0) ↔ RiemannHypothesis := by
  rw [← zeroHeight_iff_RH]
  constructor
  · intro h s hs ht _
    exact h s ⟨(zero_in_strip hs ht).1, (zero_in_strip hs ht).2, hs⟩
  · intro h s hm
    rcases hm with ⟨h₀, h₁, hs⟩
    refine h s hs ?_ ?_
    · rintro ⟨n, rfl⟩
      norm_num [Complex.mul_re] at h₀
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · intro he
      simp [he] at h₁

/-- La información perdida consiste exactamente en la distinción entre dos
ceros reflejados a igual tiempo. La inyectividad sigue siendo una hipótesis. -/
theorem projection_injective_iff_RH : Set.InjOn observed stripZeros ↔ RiemannHypothesis := by
  rw [← strip_iff_RH]
  constructor
  · intro hinj s hs
    have hm : 1 - conj s = s := hinj (mirror_stripZero hs) hs (mirror_data s).1
    have he := (mirror_data s).2
    rw [hm] at he
    linarith
  · intro hz s hs t ht he
    apply Complex.ext
    · exact ((z_eq_zero_iff _).mp (hz s hs)).trans ((z_eq_zero_iff _).mp (hz t ht)).symm
    · exact congrArg Prod.snd he

#print axioms one_sub_zero
#print axioms zero_in_strip
#print axioms reflect_zero
#print axioms mirror_data
#print axioms mirror_stripZero
#print axioms strip_iff_RH
#print axioms projection_injective_iff_RH

end Okham.Octahedron
