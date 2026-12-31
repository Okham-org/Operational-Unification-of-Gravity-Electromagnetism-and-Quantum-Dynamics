import Contrast
import Excursions
import Redshift
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.Real.Irrational

/-!
# Recovering orientation on the real line

Translation invariance of the size of differences is the only symmetry
imposed on the readings. The output is scalar. The passage to signed
differences uses division of translations by two, without any continuity
or monotonicity assumption.
-/

namespace ClockStudy

open Relational ExcursionStudy RedshiftStudy RelojInterno
noncomputable section

/-- The square of any transformation preserving the comparisons preserves
the signed differences of the readings. The map need not be invertible. -/
theorem twice_signed {X D : Type*} {δ : X → X → D} {f : X → ℝ}
    (h : Magnitude δ f) (T : X → X) (preserve : ∀ a b, δ a b = δ (T a) (T b))
    (x y : X) : f x - f y = f (T (T x)) - f (T (T y)) := by
  have mag (a b : X) := h a b (T a) (T b) (preserve a b)
  by_cases zero : f (T x) - f (T y) = 0
  · have a := mag x y
    have b := mag (T x) (T y)
    rw [zero, abs_zero, abs_eq_zero] at a
    rw [zero, abs_zero, eq_comm, abs_eq_zero] at b
    exact a.trans b.symm
  have sq (a b : X) : (f a - f b)^2 = (f (T a) - f (T b))^2 := by
    rcases abs_eq_abs.mp (mag a b) with e | e
    · rw [e]
    · rw [e, neg_sq]
  apply mul_left_cancel₀ zero
  linarith only [sq x (T x), sq x (T y), sq y (T x), sq y (T y)]

/-- On the full real line take the square root of the translation taking
x to z. This recovers orientation without assuming oriented observations. -/
theorem real_signed {f : ℝ → ℝ} (h : Magnitude (fun x y : ℝ => x - y) f) :
    Signed (fun x y : ℝ => x - y) f := by
  intro x y z w eq
  let T (a : ℝ) := a + (z - x)/2
  have t := twice_signed h T (by intro a b; unfold T; ring) x y
  have h₁ : T (T x) = z := by unfold T; ring
  have h₂ : T (T y) = w := by unfold T; linarith
  rwa [h₁, h₂] at t

theorem real_iff {f : ℝ → ℝ} :
    Magnitude (fun x y : ℝ => x - y) f ↔ Stationary f := by
  constructor
  · intro h x y z
    exact real_signed h _ _ _ _ (by ring)
  · intro h
    apply signed_magnitude
    intro x y z w eq
    have t := h x y (z-x)
    rwa [show x + (z-x) = z by ring, show y + (z-x) = w by linarith, eq_comm] at t

/-- The two-element group with displacement given by exclusive or.
Translating by its nonidentity element reverses the signed difference. -/
theorem parity_obstruction :
    ∃ f : Bool → ℝ, Magnitude Bool.xor f ∧ ¬ Signed Bool.xor f := by
  refine ⟨fun x => if x then 1 else 0, ?_, ?_⟩
  · intro x y z w
    cases x <;> cases y <;> cases z <;> cases w <;> norm_num
  · intro h
    have e := h true false false true rfl
    norm_num at e

/-- A one-sided bound on one nonempty open interval. -/
def LocalCeiling (f : ℝ → ℝ) : Prop :=
  ∃ a r M : ℝ, 0 < r ∧ ∀ x, |x - a| < r → f x ≤ M

theorem ceiling_of_continuous {f : ℝ → ℝ} (hf : Continuous f) : LocalCeiling f := by
  obtain ⟨r, hr, h⟩ := Metric.continuous_iff.mp hf 0 1 one_pos
  refine ⟨0, r, f 0 + 1, hr, ?_⟩
  intro x hx
  have b := h x (by rwa [Real.dist_eq])
  rw [Real.dist_eq] at b
  linarith only [le_abs_self (f x - f 0), b]

/-- Reflection about the centre of the interval bounds the additive part
on both sides. Integer dilation then gives an epsilon-delta estimate. -/
theorem continuous_of_ceiling {f : ℝ → ℝ}
    (h : Magnitude (fun x y : ℝ => x - y) f) (b : LocalCeiling f) : Continuous f := by
  obtain ⟨a, r, M, hr, bound⟩ := b
  obtain ⟨d, hd⟩ := additive_record (real_iff.mp h)
  have small (x : ℝ) (hx : |x| < r) : |d x| ≤ M - f a := by
    have right := bound (a+x) (by rwa [add_sub_cancel_left])
    have left := bound (a-x) (by rwa [show a - x - a = -x by ring, abs_neg])
    have add := map_add d a x
    have sub := map_sub d a x
    rw [hd, hd] at add sub
    rw [abs_le]
    constructor <;> linarith only [right, left, add, sub]
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt ((|M - f a| + 1) / ε)
  have npos : (0 : ℝ) < n := lt_trans (by positivity) hn
  refine ⟨r / n, div_pos hr npos, ?_⟩
  intro y hy
  rw [Real.dist_eq] at hy ⊢
  have t : |(n • (y - x) : ℝ)| < r := by
    rw [nsmul_eq_mul, abs_mul, abs_of_pos npos, mul_comm]
    exact (lt_div_iff₀ npos).mp hy
  have k := small _ t
  rw [map_nsmul, nsmul_eq_mul, map_sub, hd, hd, abs_mul, abs_of_pos npos,
    sub_sub_sub_cancel_right] at k
  apply lt_of_mul_lt_mul_left _ npos.le
  linarith only [(div_lt_iff₀ hε).mp hn, le_abs_self (M - f a), k]

theorem regular_iff {f : ℝ → ℝ} :
    (Magnitude (fun x y : ℝ => x - y) f ∧ LocalCeiling f) ↔
      Stationary f ∧ Continuous f :=
  ⟨fun ⟨h, b⟩ => ⟨real_iff.mp h, continuous_of_ceiling h b⟩,
    fun ⟨h, c⟩ => ⟨real_iff.mpr h, ceiling_of_continuous c⟩⟩

/-- This classification concerns the specified halving trajectory. -/
theorem clock_iff (L : ℝ → ℝ) :
    (Magnitude (fun x y : ℝ => x - y) (L ∘ memoryAt) ∧ LocalCeiling (L ∘ memoryAt)) ↔
      ∃ a b : ℝ, ∀ m ∈ Set.Ioo (0 : ℝ) 1, L m = a * C m + b :=
  regular_iff.trans (clock_rigidity L)

theorem calibrated_iff (L : ℝ → ℝ) (origin : L (1 / 2) = 0) (unit : L (2 / 3) = 1) :
    (Magnitude (fun x y : ℝ => x - y) (L ∘ memoryAt) ∧ LocalCeiling (L ∘ memoryAt)) ↔
      ∀ m ∈ Set.Ioo (0 : ℝ) 1, L m = C m :=
  regular_iff.trans (calibrated_clock L origin unit)

/-- Monotonicity of the reading along the trajectory suffices for the bound. -/
theorem ordered_clock (L : ℝ → ℝ) (origin : L (1 / 2) = 0) (unit : L (2 / 3) = 1)
    (h : Magnitude (fun x y : ℝ => x - y) (L ∘ memoryAt))
    (ord : Monotone (L ∘ memoryAt)) :
    ∀ m ∈ Set.Ioo (0 : ℝ) 1, L m = C m := by
  apply (calibrated_iff L origin unit).mp
  refine ⟨h, 0, 1, (L ∘ memoryAt) 1, one_pos, ?_⟩
  intro x hx
  rw [sub_zero] at hx
  exact ord ((le_abs_self x).trans hx.le)

theorem raw_not_invariant : ¬ Magnitude (fun x y : ℝ => x - y) memoryAt :=
  fun h => raw_not_stationary (real_iff.mp h)

/-- Two-point calibration and invariance alone allow a rational-valued
clock. A rational linear functional fixing 1 cannot fix sqrt 2. -/
theorem calibration_insufficient :
    ∃ L : ℝ → ℝ, L (1 / 2) = 0 ∧ L (2 / 3) = 1 ∧
      Magnitude (fun x y : ℝ => x - y) (L ∘ memoryAt) ∧
      ¬ LocalCeiling (L ∘ memoryAt) ∧
      L (memoryAt (Real.sqrt 2)) ≠ C (memoryAt (Real.sqrt 2)) := by
  obtain ⟨d, hd⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  let L (m : ℝ) : ℝ := d (C m)
  have read (t : ℝ) : L (memoryAt t) = (d t : ℝ) := by
    unfold L
    rw [clock_at]
  have origin : L (1 / 2) = 0 := by
    rw [← show memoryAt 0 = 1 / 2 by norm_num [memoryAt, Determinista.reading, Determinista.path], read]
    simp
  have unit : L (2 / 3) = 1 := by
    rw [← show memoryAt 1 = 2 / 3 by norm_num [memoryAt, Determinista.reading, Determinista.path], read, hd]
    norm_num
  have mag : Magnitude (fun x y : ℝ => x - y) (L ∘ memoryAt) := by
    apply signed_magnitude
    intro x y z w eq
    simp only [Function.comp_apply, read, ← Rat.cast_sub, ← map_sub, eq]
  have neq : L (memoryAt (Real.sqrt 2)) ≠ C (memoryAt (Real.sqrt 2)) := by
    rw [read, clock_at]
    exact (irrational_sqrt_two.ne_rat _).symm
  exact ⟨L, origin, unit, mag, fun b =>
    neq ((calibrated_iff L origin unit).mp ⟨mag, b⟩ _ (memory_mem _)), neq⟩

/-- For positive rates the unsigned log contrast is equivalent to an
oriented ratio depending only on the displacement. -/
theorem ratio_iff {R : ℝ → ℝ} (pos : ∀ t, 0 < R t) :
    Magnitude (fun x y : ℝ => x - y) (Real.log ∘ R) ↔
      ∀ x y d : ℝ, R (x + d) / R x = R (y + d) / R y := by
  constructor
  · intro h x y d
    apply Real.log_injOn_pos (div_pos (pos _) (pos _)) (div_pos (pos _) (pos _))
    change Real.log (R (x + d) / R x) = Real.log (R (y + d) / R y)
    rw [Real.log_div (pos _).ne' (pos _).ne', Real.log_div (pos _).ne' (pos _).ne']
    exact real_signed h (x+d) x (y+d) y (by ring)
  · intro h
    apply real_iff.mpr
    intro x y d
    have e := congrArg Real.log (h x y d)
    rw [Real.log_div (pos _).ne' (pos _).ne', Real.log_div (pos _).ne' (pos _).ne'] at e
    simp only [Function.comp_apply]
    linarith only [e]

/-- A normalized positive rate with a locally bounded log contrast follows
an exponential law. No differentiability or prescribed slope is assumed. -/
theorem rate_rigidity {R : ℝ → ℝ} (pos : ∀ t, 0 < R t) (ref : R 0 = 1)
    (h : Magnitude (fun x y : ℝ => x - y) (Real.log ∘ R))
    (b : LocalCeiling (Real.log ∘ R)) :
    ∃ k : ℝ, ∀ t, R t = Real.exp (k * t) := by
  obtain ⟨a, c, e⟩ := stationary_affine (real_iff.mp h) (continuous_of_ceiling h b)
  have ec := e 0
  rw [Function.comp_apply, ref, Real.log_one, mul_zero, zero_add] at ec
  refine ⟨a, fun t => ?_⟩
  have et := e t
  rw [Function.comp_apply, ← ec, add_zero] at et
  rw [← et, Real.exp_log (pos t)]

/-- On the previously defined schedules the logarithmic comparison
selects the homogeneous subclass. -/
theorem schedule_iff (p : Schedule) :
    Magnitude (fun x y : ℝ => x - y) (Real.log ∘ ratio p) ↔ homogeneous p :=
  ratio_iff (R := ratio p) (by rw [ratio_eq]; exact p.positive)

/-- Calibration by the measured derivative identifies the exponent. -/
theorem redshift (p : Schedule) {k : ℝ}
    (h : Magnitude (fun x y : ℝ => x - y) (Real.log ∘ ratio p))
    (slope : HasDerivAt (ratio p) k 0) (t : ℝ) :
    ratio p t = Real.exp (k * t) :=
  exponential_of_homogeneous p slope ((schedule_iff p).mp h) t

end
end ClockStudy
