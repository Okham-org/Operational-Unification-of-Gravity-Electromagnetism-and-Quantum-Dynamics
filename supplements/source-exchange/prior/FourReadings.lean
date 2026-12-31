import ThreeRoutes

/-! A finite mixed-input diagnostic. The affine drift is fixed during the
four measurements. The two diagonal identifications are extra inputs. -/
noncomputable section
namespace FourReadings
open CommonWork ThreeRoutes

def model (a b c d e f x y : ℝ) := work a b c x y + d*x + e*y + f

def diff (W : ℝ → ℝ → ℝ) (u v h : ℝ) :=
  swap W u u h - swap W v v h

theorem signal (a b c d e f u v h : ℝ) :
    diff (model a b c d e f) u v h = 2*h*(u-v)*(a-c) := by
  unfold diff swap model work
  ring

theorem iff_agree (D : Design) {k : ℝ} (ok : Allowed D k)
    {s : PlateSource.Trial} (prepared : Prepared D ok s)
    {a b c d e f u v h α : ℝ} (nz : h ≠ 0) (sep : u ≠ v) (cal : α ≠ 0)
    (field : gain D = α*a) (source : k = α*c) :
    diff (model a b c d e f) u v h = 0 ↔ PlateLink.agreement s (trial D ok) := by
  rw [signal, mul_eq_zero, or_iff_right (mul_ne_zero
      (mul_ne_zero two_ne_zero nz) (sub_ne_zero.mpr sep)), sub_eq_zero,
      agreed D ok prepared]
  exact ⟨fun h => field.trans ((congrArg (α*·) h).trans source.symm),
    fun h => mul_left_cancel₀ cal (field.symm.trans (h.trans source))⟩

theorem perturb {W M : ℝ → ℝ → ℝ} {u v h ε : ℝ}
    (p : |M (u+h) u - W (u+h) u| ≤ ε) (q : |M u (u+h) - W u (u+h)| ≤ ε)
    (r : |M (v+h) v - W (v+h) v| ≤ ε) (s : |M v (v+h) - W v (v+h)| ≤ ε) :
    |diff M u v h - diff W u v h| ≤ 4*ε := by
  rw [abs_le] at *
  unfold diff swap
  constructor <;> linarith

theorem tolerance {M : ℝ → ℝ → ℝ} {a b c d e f u v h α ε δ : ℝ}
    (nz : h ≠ 0) (sep : u ≠ v)
    (noise : |diff M u v h - diff (model a b c d e f) u v h| ≤ 4*ε)
    (reading : |diff M u v h| ≤ δ) :
    |α*a-α*c| ≤ |α| * (δ+4*ε)/(2* |h| * |u-v|) := by
  have pos := abs_pos.mpr (sub_ne_zero.mpr sep)
  have ph := abs_pos.mpr nz
  have upper : |diff (model a b c d e f) u v h| ≤ δ+4*ε := by
    rw [abs_le] at *
    constructor <;> linarith
  rw [signal,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at upper
  rw [le_div_iff₀ (by positivity),← mul_sub,abs_mul]
  convert mul_le_mul_of_nonneg_left upper (abs_nonneg α) using 1
  ring

/-- At h=1, u=1, v=2 a cubic correction hides different pure quadratic
coefficients. The same correction is visible when v changes to 3. -/
theorem beyond_quadratic :
    let W := fun x y : ℝ => x^2 + 10*y^2 + x^3 * (3/2)
    diff W 1 2 1 = 0 ∧ diff W 1 3 1 ≠ 0 := by
  norm_num [diff,swap]

end FourReadings
