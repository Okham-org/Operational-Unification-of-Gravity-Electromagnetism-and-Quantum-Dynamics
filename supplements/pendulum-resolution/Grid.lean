import CubeScale

/-! Rounding the square coordinates of a signal. All bounds below concern
the exact decoding and summation of perturbed inputs. The error in any
floating-point implementation of these operations is a separate quantity. -/
noncomputable section
namespace ArmCube
open ArmFeedback ArmSquare Finset

/-- On one face a coordinate stays fixed at +1 or -1. The error allowance q
applies separately to the other coordinate and to the height. -/
def Rounded (q : ℝ) (u v : Pair × ℝ) : Prop :=
  |u.2 - v.2| ≤ q ∧
  ((|u.1.1| = 1 ∧ u.1.1 = v.1.1 ∧ |u.1.2 - v.1.2| ≤ q) ∨
   (|u.1.2| = 1 ∧ u.1.2 = v.1.2 ∧ |u.1.1 - v.1.1| ≤ q))

def plane (x : Pair) : ℂ := ⟨x.1,x.2⟩

theorem unit_chord {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (a b : ℝ) :
    ‖a • x - b • y‖^2 = (a-b)^2 + (a*b)*‖x-y‖^2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, hx, hy, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
  ring

theorem recover_ray {x : Pair} (hx : 1 ≤ ‖plane x‖) :
    ‖plane (circle x)‖ = 1 ∧ ‖plane x‖ • plane (circle x) = plane x := by
  have hn : ‖plane x‖ ≠ 0 := (zero_lt_one.trans_le hx).ne'
  have eq : plane (circle x) = ‖plane x‖⁻¹ • plane x := by
    have rr : ‖plane x‖ = radial x := by
      simp [plane, Complex.norm_def, Complex.normSq_apply, radial, pow_two]
    rw [rr]
    apply Complex.ext <;> simp [plane, circle]
  rw [eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ hn, smul_inv_smul₀ hn]
  exact ⟨rfl,rfl⟩

/-- Euclidean normalization is nonexpanding outside the open unit disk. -/
theorem ray_bound {x y : Pair} (hx : 1 ≤ ‖plane x‖) (hy : 1 ≤ ‖plane y‖) :
    ‖plane (circle x) - plane (circle y)‖ ≤ ‖plane x - plane y‖ := by
  obtain ⟨ux,rx⟩ := recover_ray hx
  obtain ⟨uy,ry⟩ := recover_ray hy
  have eq := unit_chord ux uy ‖plane x‖ ‖plane y‖
  rw [rx,ry] at eq
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [eq]
  exact le_add_of_nonneg_of_le (sq_nonneg _) (le_mul_of_one_le_left (sq_nonneg _)
    (one_le_mul_of_one_le_of_one_le hx hy))

theorem Rounded.plane_bounds {q : ℝ} {u v : Pair × ℝ} (h : Rounded q u v) :
    1 ≤ ‖plane u.1‖ ∧ 1 ≤ ‖plane v.1‖ ∧ ‖plane u.1 - plane v.1‖ ≤ q := by
  rcases h.2 with ⟨hx,ex,ey⟩ | ⟨hy,ey,ex⟩
  · have eq : ‖plane u.1 - plane v.1‖ = |u.1.2-v.1.2| := by
      simp [Complex.norm_def, Complex.normSq_apply, plane, ex, ← pow_two, Real.sqrt_sq_eq_abs]
    exact ⟨hx ▸ (show |u.1.1| ≤ ‖plane u.1‖ from Complex.abs_re_le_norm _),
      (ex ▸ hx : |v.1.1| = 1) ▸ (show |v.1.1| ≤ ‖plane v.1‖ from Complex.abs_re_le_norm _),
      eq.le.trans ey⟩
  · have eq : ‖plane u.1 - plane v.1‖ = |u.1.1-v.1.1| := by
      simp [Complex.norm_def, Complex.normSq_apply, plane, ey, ← pow_two, Real.sqrt_sq_eq_abs]
    exact ⟨hy ▸ (show |u.1.2| ≤ ‖plane u.1‖ from Complex.abs_im_le_norm _),
      (ey ▸ hy : |v.1.2| = 1) ▸ (show |v.1.2| ≤ ‖plane v.1‖ from Complex.abs_im_le_norm _),
      eq.le.trans ex⟩

theorem decode_eq_smul (u : Pair × ℝ) : decode u = u.2 • plane (circle u.1) := by
  apply Complex.ext <;> simp [decode,plane]

theorem decode_grid {q : ℝ} {u v : Pair × ℝ} (hu : u.2 ∈ Set.Icc (0:ℝ) 1)
    (h : Rounded q u v) : ‖decode u - decode v‖ ≤ 2*q := by
  obtain ⟨hx,hy,hd⟩ := h.plane_bounds
  have hc := (ray_bound hx hy).trans hd
  let x := plane (circle u.1)
  let y := plane (circle v.1)
  rw [decode_eq_smul, decode_eq_smul]
  change ‖u.2 • x - v.2 • y‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (u.2 • y) _).trans ?_
  rw [← smul_sub, ← sub_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hu.1, show ‖y‖ = 1 from (recover_ray hy).1, mul_one, two_mul]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hu.2).trans hc) h.1

/-- Nearest dyadic grid point. Mathlib rounds exact halfway cases toward +∞. -/
def snapCoord (b : ℕ) (x : ℝ) : ℝ :=
  (round (x*(2:ℝ)^b) : ℝ) * ((2:ℝ)^b)⁻¹

def snap (b : ℕ) (u : Pair × ℝ) : Pair × ℝ :=
  ((snapCoord b u.1.1, snapCoord b u.1.2), snapCoord b u.2)

theorem snapCoord_error (b : ℕ) (x : ℝ) :
    |x - snapCoord b x| ≤ ((2:ℝ)^b)⁻¹/2 := by
  have hp : 0 < (2:ℝ)^b := by positivity
  have eq : x - snapCoord b x =
      (x*(2:ℝ)^b - (round (x*(2:ℝ)^b) : ℝ)) * ((2:ℝ)^b)⁻¹ := by
    rw [snapCoord, sub_mul, mul_inv_cancel_right₀ hp.ne']
  rw [eq, abs_mul, abs_of_pos (inv_pos.mpr hp)]
  exact (mul_le_mul_of_nonneg_right (abs_sub_round _) (inv_pos.mpr hp).le).trans (by
    linarith)

theorem snapCoord_fixed (b : ℕ) {x : ℝ} (hx : |x| = 1) : x = snapCoord b x := by
  have hp : 0 < (2:ℝ)^b := by positivity
  obtain ⟨k,hk⟩ : ∃ k : ℤ, x*(2:ℝ)^b = (k:ℝ) := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hx with hx | hx
    · exact ⟨(2:ℤ)^b, by simp [hx]⟩
    · exact ⟨-((2:ℤ)^b), by simp [hx]⟩
  rw [snapCoord, hk, round_intCast, ← hk, mul_inv_cancel_right₀ hp.ne']

theorem snap_rounded (b : ℕ) {u : Pair × ℝ} (hu : ArmSquare.box u.1 = 1) :
    Rounded (((2:ℝ)^b)⁻¹/2) u (snap b u) := by
  refine ⟨snapCoord_error b _, ?_⟩
  unfold ArmSquare.box at hu
  rcases le_total |u.1.1| |u.1.2| with h | h
  · rw [max_eq_right h] at hu
    exact Or.inr ⟨hu, snapCoord_fixed b hu, snapCoord_error b _⟩
  · rw [max_eq_left h] at hu
    exact Or.inl ⟨hu, snapCoord_fixed b hu, snapCoord_error b _⟩

theorem snap_point (b : ℕ) {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : 1 ≤ n) :
    ‖decode (point s n) - decode (snap b (point s n))‖ ≤ ((2:ℝ)^b)⁻¹ := by
  obtain ⟨hu,hh⟩ := on_boundary hs hn
  exact (decode_grid ⟨hh.1.le, hh.2⟩ (snap_rounded b hu)).trans (by linarith)

#print axioms unit_chord
#print axioms recover_ray
#print axioms ray_bound
#print axioms Rounded.plane_bounds
#print axioms decode_eq_smul
#print axioms decode_grid
#print axioms snapCoord_error
#print axioms snapCoord_fixed
#print axioms snap_rounded
#print axioms snap_point
end ArmCube
