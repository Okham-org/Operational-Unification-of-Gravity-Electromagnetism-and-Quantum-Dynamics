import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Test a common real coefficient on calibrated differences. Which measurements
may be paired and how their baseline is selected are physical inputs. In the
error model, the x-coordinates are exact and the y-intervals are the complete
constraints imposed on k. Shared systematic errors may impose more constraints.
-/
noncomputable section
namespace CommonGain

variable {ι : Type*} {x y δ : ι → ℝ} {r : ι} {k : ℝ}

theorem gain_at (hr : x r ≠ 0) (h : y r = k * x r) : k = y r / x r :=
  (eq_div_iff hr).mpr h.symm

/-- All other x-coordinates, including zero, are allowed. -/
theorem unique_iff (hr : x r ≠ 0) :
    (∃! k : ℝ, ∀ i, y i = k * x i) ↔ ∀ i, x r * y i = x i * y r := by
  constructor
  · rintro ⟨k, hk, _⟩ i
    rw [hk i, hk r]
    ring
  · intro hm
    refine ⟨y r / x r, ?_, fun _ hk => gain_at hr (hk r)⟩
    intro i
    rw [div_mul_eq_mul_div, eq_div_iff hr, mul_comm, hm i, mul_comm]

/-- The predicted candidate uses only the reference pair and the new x-coordinate. -/
theorem held_out_iff {xr yr xj candidate : ℝ} (hr : xr ≠ 0) :
    (∃ k : ℝ, yr = k * xr ∧ candidate = k * xj) ↔ candidate = xj * yr / xr := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [hg, eq_div_iff hr]
    ring
  · intro h
    refine ⟨yr / xr, (div_mul_cancel₀ yr hr).symm, ?_⟩
    rw [h, div_mul_eq_mul_div, mul_comm xj]

/-- Raw readings indexed by i, with a common affine offset eliminated at o. -/
theorem baseline_iff (o : ι) (hr : x r - x o ≠ 0) :
    (∃! k : ℝ, ∀ i, y i - y o = k * (x i - x o)) ↔
      ∀ i, (x r - x o) * (y i - y o) = (x i - x o) * (y r - y o) :=
  unique_iff (x := fun i => x i - x o) (y := fun i => y i - y o) (r := r) hr

theorem error_bound {xi xj yi yj di dj : ℝ} (hi : 0 < xi) (hj : 0 < xj)
    (ei : |yi - k * xi| ≤ di) (ej : |yj - k * xj| ≤ dj) :
    |xi*yj - xj*yi| ≤ xi*dj + xj*di := by
  have E : xi*yj - xj*yi = xi*(yj - k*xj) - xj*(yi - k*xi) := by ring
  rw [E]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, abs_of_pos hi, abs_of_pos hj]
  exact add_le_add (mul_le_mul_of_nonneg_left ej hi.le)
    (mul_le_mul_of_nonneg_left ei hj.le)

theorem incompatible {i j : ι} (hi : 0 < x i) (hj : 0 < x j)
    (bad : x i*δ j + x j*δ i < |x i*y j - x j*y i|) :
    ¬ ∃ k : ℝ, ∀ m, |y m - k * x m| ≤ δ m := by
  rintro ⟨g, hg⟩
  exact bad.not_ge (error_bound hi hj (hg i) (hg j))

/-- If all coordinates are positive, testing every pair is also sufficient.
This follows from the intersection property of real intervals. -/
theorem box_iff (r : ι) (hx : ∀ i, 0 < x i) :
    (∃ k : ℝ, ∀ i, |y i - k * x i| ≤ δ i) ↔
      ∀ i j, |x i*y j - x j*y i| ≤ x i*δ j + x j*δ i := by
  constructor
  · rintro ⟨g, hg⟩ i j
    exact error_bound (hx i) (hx j) (hg i) (hg j)
  · intro all
    let L (i : ι) := (y i - δ i) / x i
    let U (i : ι) := (y i + δ i) / x i
    have order (i j : ι) : L i ≤ U j := by
      apply (div_le_div_iff₀ (hx i) (hx j)).mpr
      linarith [(abs_le.mp (all i j)).1]
    have upper (j : ι) : U j ∈ upperBounds (Set.range L) := by
      rintro _ ⟨i, rfl⟩
      exact order i j
    let g := sSup (Set.range L)
    refine ⟨g, fun i => ?_⟩
    have lo : L i ≤ g := le_csSup ⟨U r, upper r⟩ (Set.mem_range_self i)
    have hi : g ≤ U i := csSup_le ⟨L r, Set.mem_range_self r⟩ (upper i)
    have a := (div_le_iff₀ (hx i)).mp lo
    have b := (le_div_iff₀ (hx i)).mp hi
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end CommonGain
