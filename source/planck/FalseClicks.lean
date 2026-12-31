import PhaseResolution

/-! A nuisance parameter for the decision rule "at least one click".
Independent backgrounds are allowed under both hypotheses. -/
noncomputable section
namespace FalseClicks
open PhaseResolution

def background (d : ℝ) (n : ℕ) := 1 - (1-d)^n
def observed (d θ : ℝ) (n : ℕ) := 1 - ((1-d)*(1-dark θ))^n

theorem reference_rate (d : ℝ) (n : ℕ) : observed d 0 n = background d n := by
  simp [observed,background,reference]

variable {d α p θ κ E ℓ h c γ : ℝ} {n : ℕ}

theorem ceiling (hd : 0 ≤ d) (hu : d ≤ 1) (ctrl : background d n ≤ α) :
    (n:ℝ)*d*(1-α) ≤ α := by
  have aux : (1-d)^n * (1+(n:ℝ)*d) ≤ 1 := by
    calc
      _ ≤ (1-d)^n * (1+d)^n :=
        mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith) n)
          (pow_nonneg (sub_nonneg.mpr hu) n)
      _ = ((1-d)*(1+d))^n := (mul_pow ..).symm
      _ ≤ 1 := pow_le_one₀ (mul_nonneg (by linarith) (by linarith))
        (by nlinarith [sq_nonneg d])
  unfold background at ctrl
  linarith [mul_le_mul_of_nonneg_right ctrl (by positivity : 0 ≤ 1+(n:ℝ)*d)]

theorem contrast (ctrl : background d n ≤ α) (hit : p ≤ observed d θ n) :
    p-α ≤ (1-α)*repeated n θ := by
  unfold observed at hit
  rw [mul_pow] at hit
  unfold background at ctrl
  unfold repeated
  linarith [mul_le_mul_of_nonneg_right ctrl
    (pow_nonneg (sub_nonneg.mpr (probability θ).2) n)]

theorem floor (hk : 0 < κ) (he : 0 < E) (hl : 0 < ℓ) (hh : 0 < h) (hc : 0 < c)
    (cap : E ≤ γ*ℓ) (hd : 0 ≤ d) (hu : d ≤ 1) (ha : α ≤ 1)
    (ctrl : background d n ≤ α) (hit : p ≤ observed d (phase κ E ℓ h c) n) :
    4*(p-α)*d*(h*c)^2 ≤ α*κ^2*γ^2*ℓ^4 := by
  have x := mul_le_mul_of_nonneg_right (contrast ctrl hit) (by positivity : 0 ≤ 4*d*(h*c)^2)
  have y := mul_le_mul_of_nonneg_right (resource_cost n hk he hl hh hc cap
    (le_refl (repeated n (phase κ E ℓ h c)))).1 (show 0 ≤ d*(1-α) from
      mul_nonneg hd (sub_nonneg.mpr ha))
  have z := mul_le_mul_of_nonneg_right (ceiling hd hu ctrl)
    (by positivity : 0 ≤ κ^2*γ^2*ℓ^4)
  linarith only [x,y,z]

end FalseClicks
