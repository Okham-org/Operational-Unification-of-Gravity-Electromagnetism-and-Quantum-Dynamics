import Sensor

/-! Conservative bounds from upper readings at the second and last odd arms.
The phase bound refers to the unwrapped angle, including whole turns. -/
noncomputable section
namespace ArmPlan
open ArmCube Okham.Eta

/-- An upper height strictly below one gives a positive lower bound on
the real part in units of log 2, without taking a logarithm of noisy data. -/
theorem probe_gap {s : ℂ} {H : ℝ} (hh : (point s 2).2 ≤ H) :
    1-H ≤ s.re * Real.log 2 := by
  have hh' : (2:ℝ)^(-s.re) ≤ H := by simpa only [point, Nat.cast_ofNat] using hh
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (2:ℝ)^(-s.re))
  rw [Real.log_rpow (by norm_num : (0:ℝ) < 2)] at h
  linarith

theorem probe_factor {s : ℂ} {H P : ℝ} (hs : 0 < s.re)
    (hh : (point s 2).2 ≤ H) (hH : H < 1) (hp : |phase s| ≤ P) :
    ‖s‖ / (2*s.re) ≤ (1 + P/(1-H))/2 := by
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [phase, abs_mul, abs_neg, abs_of_pos hlog] at hp
  have ratio : |s.im| / s.re ≤ P / (1-H) := by
    apply (div_le_div_iff₀ hs (sub_pos.mpr hH)).mpr
    calc
      _ ≤ |s.im| * (s.re * Real.log 2) :=
        mul_le_mul_of_nonneg_left (probe_gap hh) (abs_nonneg _)
      _ = |s.im| * Real.log 2 * s.re := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hp hs.le
  have hn := Complex.norm_le_abs_re_add_abs_im s
  rw [abs_of_pos hs] at hn
  calc
    _ ≤ (s.re + |s.im|) / (2*s.re) := div_le_div_of_nonneg_right hn (by positivity)
    _ = (1 + |s.im| / s.re) / 2 := by field_simp
    _ ≤ _ := by linarith

theorem probe_tail {s : ℂ} {N : ℕ} {H P L : ℝ} (hs : 0 < s.re) (hn : 1 ≤ N)
    (hh : (point s 2).2 ≤ H) (hH : H < 1) (hp : |phase s| ≤ P)
    (hl : (point s (2*N-1)).2 ≤ L) :
    tailRadius s N ≤ ((1 + P/(1-H))/2)*L := by
  have ht := (on_boundary hs (by omega : 1 ≤ 2*N-1)).2.1
  have hb := probe_factor hs hh hH hp
  rw [← sensed s hn, factor, recover]
  exact mul_le_mul hb hl ht.le ((div_nonneg (norm_nonneg _) (by positivity)).trans hb)

/-- With symmetric error bars, the upper pilot reading itself certifies
Re(s) > 0. No independence or cancellation of the errors is required. -/
theorem probe_measured {s : ℂ} {N : ℕ} {h p l δh δp δl : ℝ} (hn : 1 ≤ N)
    (hh : |(point s 2).2 - h| ≤ δh) (hH : h + δh < 1)
    (hp : |phase s - p| ≤ δp) (hl : |(point s (2*N-1)).2 - l| ≤ δl) :
    0 < s.re ∧ tailRadius s N ≤ ((1 + (|p|+δp)/(1-(h+δh)))/2)*(l+δl) := by
  have hh' : (point s 2).2 ≤ h + δh := by linarith [(abs_le.mp hh).2]
  have hl' : (point s (2*N-1)).2 ≤ l + δl := by linarith [(abs_le.mp hl).2]
  have hp' : |phase s| ≤ |p| + δp := by
    calc
      _ = |p + (phase s - p)| := by rw [add_sub_cancel]
      _ ≤ |p| + |phase s - p| := abs_add_le _ _
      _ ≤ _ := add_le_add le_rfl hp
  have hpos : 0 < s.re * Real.log 2 := (sub_pos.mpr hH).trans_le (probe_gap hh')
  have hs : 0 < s.re := pos_of_mul_pos_left hpos
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  exact ⟨hs,probe_tail hs hn hh' hH hp' hl'⟩

#print axioms probe_measured
#print axioms probe_gap
#print axioms probe_factor
#print axioms probe_tail
end ArmPlan
