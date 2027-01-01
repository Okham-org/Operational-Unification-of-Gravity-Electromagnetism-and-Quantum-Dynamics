import CubeProduct

/-! Wrapped dyadic observations do not give a finite upper bound on
the derivative prefactor at fixed positive real part. This concerns
the truncation certificate, not the size of the actual remainder. -/
noncomputable section
namespace ArmCube
open Real ArmFeedback

def dyadicShift (s : ℂ) (k : ℤ) : ℂ :=
  ⟨s.re, s.im + (k:ℝ) * (2 * π / Real.log 2)⟩

theorem alias_two (s : ℂ) (k : ℤ) :
    point (dyadicShift s k) 2 = point s 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : -(dyadicShift s k).im * Real.log 2 =
      -s.im * Real.log 2 - (k:ℝ) * (2 * π) := by
    change -(s.im + (k:ℝ) * (2 * π / Real.log 2)) * Real.log 2 = _
    field_simp
    ring
  unfold point
  rw [Nat.cast_ofNat, he]
  simp only [unit, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
  rfl

/-- All dyadic points are powers of the same wrapped observation. -/
theorem alias_dyadic (s : ℂ) (k : ℤ) (j : ℕ) :
    point (dyadicShift s k) (2^j) = point s (2^j) := by
  rw [point_pow _ (by decide : 1 ≤ (2:ℕ)), alias_two,
    point_pow _ (by decide : 1 ≤ (2:ℕ))]

theorem alias_unbounded {s : ℂ} (hs : 0 < s.re) (B : ℝ) :
    ∃ k : ℤ, s.im < (dyadicShift s k).im ∧
      (∀ j : ℕ, point (dyadicShift s k) (2^j) = point s (2^j)) ∧
      B < ‖dyadicShift s k‖ / (2*s.re) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : 0 < 2 * π / Real.log 2 := by positivity
  obtain ⟨k, hk⟩ := exists_int_gt ((max s.im (B * (2*s.re)) - s.im) / (2 * π / Real.log 2))
  have hm : max s.im (B * (2*s.re)) < (dyadicShift s k).im := by
    exact (sub_lt_iff_lt_add'.mp ((div_lt_iff₀ hp).mp hk))
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hm
  exact ⟨k, h₁, alias_dyadic s k, (lt_div_iff₀ (by positivity : 0 < 2*s.re)).mpr
    (h₂.trans_le (Complex.im_le_norm _))⟩

/-- A proposed real-valued bound can use the exact real part and even
the whole infinite sequence of dyadic points. It still fails on some
input that has exactly the same observations as the original input. -/
theorem no_dyadic_bound {s : ℂ} (hs : 0 < s.re)
    (bound : ℝ → (ℕ → Pair × ℝ) → ℝ) :
    ∃ w : ℂ, w.re = s.re ∧ s.im < w.im ∧
      (∀ j : ℕ, point w (2^j) = point s (2^j)) ∧
      bound w.re (fun j => point w (2^j)) < ‖w‖ / (2*w.re) := by
  obtain ⟨k, hi, h, hB⟩ := alias_unbounded hs (bound s.re (fun j => point s (2^j)))
  refine ⟨dyadicShift s k, rfl, hi, h, ?_⟩
  rw [funext h]
  exact hB

#print axioms alias_two
#print axioms alias_dyadic
#print axioms alias_unbounded
#print axioms no_dyadic_bound
end ArmCube
