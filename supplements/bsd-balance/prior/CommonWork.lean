import Mathlib.Tactic

/-!
A conditional test for two independently calibrated energy channels.
The full signed domain represents reversible deviations. A lower bound on
the nonnegative quadrant only would not justify the rigidity argument.
-/

namespace CommonWork

def ByTotal (W : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y, W x y = W (x + y) 0

def gap (W : ℝ → ℝ → ℝ) (x y h : ℝ) : ℝ :=
  W (x + 2*h) y + W x (y + 2*h) - 2*W (x + h) (y + h)

/-- The three measurements have the same total. Constant and affine
    backgrounds disappear in the residual, without fitting their slopes. -/
theorem affine_cancel (W : ℝ → ℝ → ℝ) (u v w x y h : ℝ) :
    gap (fun a b => W a b + u*a + v*b + w) x y h = gap W x y h := by
  unfold gap
  ring

theorem total_gap {W : ℝ → ℝ → ℝ} (t : ByTotal W) (x y h : ℝ) : gap W x y h = 0 := by
  unfold gap
  rw [t (x+2*h) y, t x (y+2*h), t (x+h) (y+h),
      show x+2*h+y=x+h+(y+h) by ring, show x+(y+2*h)=x+h+(y+h) by ring]
  ring

/-- A nonzero increment would eventually violate the global floor. -/
theorem bounded_line (f : ℝ → ℝ) (m : ℝ) (floor : ∀ t, m ≤ f t)
    (mid : ∀ u v, f (u+v) + f (u-v) = 2*f u) (t : ℝ) : f t = f 0 := by
  have grow (s : ℝ) (n : ℕ) : f (n*s) = f 0 + (n : ℝ)*(f s - f 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have dbl := mid ((n : ℝ)*s) ((n : ℝ)*s)
      have even := mid ((n : ℝ)*s+s) ((n : ℝ)*s-s)
      have single := mid s s
      rw [show (n : ℝ)*s+s+((n : ℝ)*s-s) = (n : ℝ)*s+(n : ℝ)*s by ring,
          show (n : ℝ)*s+s-((n : ℝ)*s-s) = s+s by ring] at even
      rw [sub_self] at dbl single
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith only [even, dbl, single, ih]
  have low (s : ℝ) : f 0 ≤ f s := by
    by_contra! h
    obtain ⟨n, hn⟩ := exists_nat_gt ((f 0 - m) / (f 0 - f s))
    have large := (div_lt_iff₀ (sub_pos.mpr h)).mp hn
    have d := floor (n*s)
    rw [grow] at d
    linarith
  have atZero := mid 0 t
  rw [zero_add, zero_sub] at atZero
  linarith [low t, low (-t)]

/-- No polynomial, continuity or derivative hypothesis on W. -/
theorem bounded_iff (W : ℝ → ℝ → ℝ) (m : ℝ) (floor : ∀ x y, m ≤ W x y) :
    ByTotal W ↔ ∀ x y h, gap W x y h = 0 := by
  refine ⟨fun t => total_gap t, ?_⟩
  intro vanish x y
  let f (u : ℝ) := W (x+u) (y-u)
  have mid (u v : ℝ) : f (u+v) + f (u-v) = 2*f u := by
    have eq := vanish (x+u-v) (y-u-v) v
    unfold gap at eq
    rw [show x+u-v+2*v = x+(u+v) by ring, show y-u-v = y-(u+v) by ring,
        show x+u-v = x+(u-v) by ring, show y-(u+v)+2*v = y-(u-v) by ring,
        show x+(u-v)+v=x+u by ring, show y-(u+v)+v=y-u by ring] at eq
    exact sub_eq_zero.mp eq
  have eq := bounded_line f m (fun u => floor _ _) mid y
  simpa [f] using eq.symm

/-- One measured split suffices if the second difference at this step
    is stationary and work scales homogeneously on signed loads. -/
theorem one_split (W : ℝ → ℝ → ℝ) (m : ℝ) (floor : ∀ x y, m ≤ W x y)
    (hom : ∀ t x y, W (t*x) (t*y) = t^2 * W x y)
    (x y h : ℝ) (step : h ≠ 0)
    (stationary : ∀ u v, gap W u v h = gap W x y h) :
    gap W x y h = 0 ↔ ByTotal W := by
  refine ⟨?_, fun t => total_gap t x y h⟩
  intro z
  apply (bounded_iff W m floor).mpr
  intro a b r
  by_cases zero : r = 0
  · simp [gap, zero]; ring
  let t := r/h
  have nz : t ≠ 0 := div_ne_zero zero step
  have eq := (stationary (a/t) (b/t)).trans z
  have scale : gap W a b r = t^2 * gap W (a/t) (b/t) h := by
    have red (u : ℝ) : t*(u/t) = u := mul_div_cancel₀ _ nz
    have sc : t*h = r := div_mul_cancel₀ _ step
    unfold gap
    rw [mul_sub, mul_add, mul_left_comm (t^2) 2,
        ← hom, ← hom, ← hom, mul_add, mul_add, mul_add, mul_add,
        red, red, sc, mul_left_comm t 2, sc]
  rw [scale,eq,mul_zero]

def work (a b c x y : ℝ) : ℝ := a*x^2 + 2*b*x*y + c*y^2

theorem work_gap (a b c x y h : ℝ) :
    gap (work a b c) x y h = 2*h^2*(a-2*b+c) := by
  unfold gap work
  ring

theorem by_total_iff (a b c : ℝ) : ByTotal (work a b c) ↔ a=b ∧ b=c := by
  constructor
  · intro ht
    have d := ht 0 1
    have e := ht 1 1
    unfold work at d e
    constructor <;> linarith
  · rintro ⟨rfl,rfl⟩ x y
    unfold work
    ring

theorem split_test (a b c x y h : ℝ) (step : h ≠ 0)
    (floor : ∀ u v, 0 ≤ work a b c u v) :
    gap (work a b c) x y h = 0 ↔ a=b ∧ b=c := by
  have hom (t u v : ℝ) : work a b c (t*u) (t*v) = t^2 * work a b c u v := by
    unfold work
    ring
  exact (one_split _ 0 floor hom x y h step
    (by intro u v; rw [work_gap, work_gap])).trans (by_total_iff a b c)

/-- A quantitative version using a positive semidefinite response.
    The gap is measured at constant total. The prefactor can be
    calibrated along the common-mode direction. -/
theorem stability (a b c x y h ε : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (det : b^2 ≤ a*c) (bound : gap (work a b c) x y h ≤ ε) :
    2*h^2*(a-c)^2 ≤ (a+2*b+c)*ε := by
  have pos : 0 ≤ a+2*b+c := by
    by_contra! hneg
    have k : 0 < (-(a+2*b+c))*(a+c-2*b) :=
      mul_pos (by linarith) (by linarith)
    nlinarith [sq_nonneg (a-c)]
  rw [work_gap] at bound
  have aux : (a-c)^2 ≤ (a+2*b+c)*(a-2*b+c) := by nlinarith
  calc
    _ ≤ 2*h^2*((a+2*b+c)*(a-2*b+c)) :=
      mul_le_mul_of_nonneg_left aux (by positivity)
    _ = (a+2*b+c)*(2*h^2*(a-2*b+c)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left bound pos

def swap (W : ℝ → ℝ → ℝ) (x y h : ℝ) : ℝ := W (x+h) y - W x (y+h)

/-- A second protocol with two positive backgrounds. No positivity
    on signed loads is needed. The affine response must first be removed. -/
theorem two_exchanges (a b c u h : ℝ) (hu : 0 < u) (hh : 0 < h) :
    (swap (work a b c) u 0 h = 0 ∧ swap (work a b c) 0 u h = 0) ↔
      a=b ∧ b=c := by
  constructor
  · rintro ⟨d,e⟩
    unfold swap work at d e
    have ac : a-c = 0 := by
      apply (mul_eq_zero.mp (show 2*h*(u+h)*(a-c)=0 by linarith)).resolve_left
      positivity
    have ab : a-b = 0 := by
      rw [← sub_eq_zero.mp ac] at d
      apply (mul_eq_zero.mp (show 2*h*u*(a-b)=0 by linarith)).resolve_left
      positivity
    constructor <;> linarith
  · rintro ⟨rfl,rfl⟩
    unfold swap work
    constructor <;> ring

def interaction (W : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  W x y - W x 0 - W 0 y + W 0 0

/-- Reciprocal interaction, positive response and different pure costs. -/
theorem reciprocal_insufficient :
    let W := work 1 1 2
    (∀ x y, interaction W x y = interaction W y x) ∧ (∀ x y, 0 ≤ W x y) ∧ W 1 0 ≠ W 0 1 := by
  dsimp
  refine ⟨?_, ?_, by norm_num [work]⟩
  · intro x y
    unfold interaction work
    ring
  · intro x y
    unfold work
    nlinarith [sq_nonneg (x+y), sq_nonneg y]

/-- Channel-exchange symmetry alone equalizes the diagonals but
    leaves the cross coefficient free. -/
theorem symmetry_insufficient :
    (∀ x y, work 1 0 1 x y = work 1 0 1 y x) ∧ ¬ ByTotal (work 1 0 1) := by
  constructor
  · intro x y
    unfold work
    ring
  · rw [by_total_iff]
    norm_num

/-- The nonnegative quadrant does not test the floor on signed deviations. -/
theorem quadrant_insufficient :
    (∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ work 1 2 3 x y) ∧
    (∀ x y h, gap (work 1 2 3) x y h = 0) ∧
    work 1 2 3 1 0 ≠ work 1 2 3 0 1 := by
  refine ⟨?_, ?_, by norm_num [work]⟩
  · intro x y hx hy
    unfold work
    positivity
  · intro x y h
    rw [work_gap]
    ring

/-- Only the independent external identifications of the two diagonal
    coefficients tie this work model to the field and source. -/
theorem coupling {a b c x y h α field clock : ℝ}
    (step : h ≠ 0) (floor : ∀ u v, 0 ≤ work a b c u v)
    (vanish : gap (work a b c) x y h = 0)
    (field_id : field = α*a) (clock_id : clock = α*c) :
    field = clock := by
  obtain ⟨ab,bc⟩ := (split_test a b c x y h step floor).mp vanish
  rw [field_id, clock_id, ab, bc]

/-- Diagnostic from paper §§17.36–17.36.2. The external normalizations
    can be tested independently. Their physical validity is not proved.
    The signed transfer e is measured without using an assumed coupling. -/
theorem flux_clock {a b c x y h α speed χ ℓ J ε D r δ e : ℝ}
    (step : h ≠ 0) (floor : ∀ u v, 0 ≤ work a b c u v)
    (vanish : gap (work a b c) x y h = 0)
    (speed_pos : 0 < speed) (dielectric : 0 < ε) (flux : 0 < D) (transfer : e ≠ 0)
    (field_id : speed^2*χ*ℓ^2*J / (8*Real.pi*ε*D^2) = α*a)
    (clock_id : speed^4*r*δ / e = α*c) :
    8*Real.pi*ε*speed^2*r*δ*D^2 = e*χ*ℓ^2*J := by
  have eq := coupling step floor vanish field_id clock_id
  have d : 8*Real.pi*ε*D^2 ≠ 0 := by positivity
  have cross := (div_eq_div_iff d transfer).mp eq
  apply mul_left_cancel₀ (show speed^2 ≠ 0 by positivity)
  linarith

end CommonWork
