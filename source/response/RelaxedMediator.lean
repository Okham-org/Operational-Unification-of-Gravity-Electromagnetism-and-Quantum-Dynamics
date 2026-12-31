import PacketResponse

/-!
Adding packets at a fixed internal state and minimizing over that state
are different operations. The cost at fixed z is affine in the aggregate
load q. The equilibrium equation (1 + q) z = q has a unique solution for
q ≥ 0, but its coefficient depends on q. All comparisons below are between
minima. No dynamics or dissipation law for the relaxation is assumed.
-/

noncomputable section
namespace RelaxedMediator
open PacketResponse

def F (q z : ℝ) := q + (1 + q) * z^2 / 2 - q*z
def rate (z : ℝ) := 1 + z^2 / 2 - z
def equilibrium (q : ℝ) := q / (1 + q)
def U (q : ℝ) := q - q^2 / (2 * (1 + q))
def N (q : ℝ) := 1/2 + 1 / (2 * (1 + q)^2)

theorem fixed_cost (q x z : ℝ) : F (q+x) z - F q z = x * rate z := by
  unfold F rate
  ring

theorem separated (q x y z : ℝ) :
    F (q+x+y) z = F q z + x * rate z + y * rate z ∧
    pair (fun t => F t z) q x y = 0 := by
  unfold pair F rate
  constructor <;> ring

variable {q x y t : ℝ}

theorem square_completion (hq : 0 ≤ q) (z : ℝ) :
    F q z - U q = (1 + q) * (z - equilibrium q)^2 / 2 := by
  unfold F U equilibrium
  field_simp
  ring

theorem minimum (hq : 0 ≤ q) (z : ℝ) :
    U q ≤ F q z ∧ (F q z = U q ↔ z = equilibrium q) := by
  have pos : 0 < 1 + q := by linarith
  constructor
  · rw [← sub_nonneg, square_completion hq]
    positivity
  · rw [← sub_eq_zero, square_completion hq]
    simp [pos.ne', sub_eq_zero]

theorem unique_equilibrium (hq : 0 ≤ q) :
    ∃! z : ℝ, ∀ w, F q z ≤ F q w := by
  have eq := (minimum hq (equilibrium q)).2.mpr rfl
  refine ⟨equilibrium q, fun w => eq.le.trans (minimum hq w).1, ?_⟩
  intro z hz
  exact (minimum hq z).2.mp (le_antisymm ((hz _).trans eq.le) (minimum hq z).1)

/-- The marginal cost of the relaxed system is the fixed-state rate
evaluated at the equilibrium of the initial load. -/
theorem envelope (hq : 0 ≤ q) :
    HasDerivAt U (N q) q ∧ N q = rate (equilibrium q) := by
  have d := hasDerivAt_id' q
  have pos : 0 < 2 * (1 + q) := by positivity
  constructor
  · convert d.fun_sub ((d.fun_pow 2).div ((d.const_add 1).const_mul 2) pos.ne') using 1
    · rfl
    unfold N
    field_simp
    ring
  · unfold N rate equilibrium
    field_simp
    ring

theorem calibrated {H : ℝ} (h : 0 < H) : Calibration U N H := by
  refine ⟨h, ?_, fun _ hq => (envelope hq.1).1⟩
  intro q hq
  have lo := hq.1
  unfold N
  positivity

theorem decreasing (hq : 0 ≤ q) (ht : q < t) : N t < N q := by
  unfold N
  apply add_lt_add_right
  exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)

/-- A factorization into two positive terms makes the sign of the
effective interaction and its change under a further load explicit. -/
def weight (q x y : ℝ) :=
  1 / ((1 + q) * (1 + (q+x)) * (1 + (q+x+y)))

theorem interaction (hq : 0 ≤ q) (hx : 0 < x) (hy : 0 < y) :
    pair U q x y = -(x*y/2) * (weight q x y + weight q y x) := by
  unfold pair U weight
  rw [show q+y+x = q+x+y by ring]
  field_simp
  ring

theorem weight_decreases (hq : 0 ≤ q) (ht : q < t) (hx : 0 < x) (hy : 0 < y) :
    weight t x y < weight q x y := by
  unfold weight
  apply one_div_lt_one_div_of_lt (by positivity)
  have p := hq.trans_lt ht
  gcongr

/-- Each positive pair has a negative interaction. Every additional
positive background packet strictly weakens its magnitude. -/
theorem third_positive (hq : 0 ≤ q) (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    0 < pair U (q+t) x y - pair U q x y ∧ pair U (q+t) x y < 0 := by
  have gt := lt_add_of_pos_right q ht
  have neg := neg_lt_zero.mpr (show 0 < x*y/2 by positivity)
  rw [interaction (hq.trans gt.le) hx hy, interaction hq hx hy]
  constructor
  · exact sub_pos.mpr (mul_lt_mul_of_neg_left
      (add_lt_add (weight_decreases hq gt hx hy) (weight_decreases hq gt hy hx)) neg)
  · exact mul_neg_of_neg_of_pos neg (by unfold weight; positivity)

theorem unit_contrast :
    pair U 1 1 1 - pair U 0 1 1 = 1/8 ∧ third U 1 = 1/8 := by
  norm_num [pair, third, U]

theorem not_pairwise {H : ℝ} (h : 0 < H) : ¬ PacketResponse.Pairwise U H := by
  intro p
  have pos : 0 < H/3 := by positivity
  have diff := (third_positive le_rfl pos pos pos).1
  rw [zero_add, p _ _ _ pos.le pos.le pos.le (by linarith), sub_self] at diff
  exact lt_irrefl _ diff

end RelaxedMediator
