import Modelos
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Two clock laws on a common energy ledger. x is energy in units of a
fixed positive budget. The instrument always reads N. A model selects
which changes are allowed by prescribing a clock profile up to scale.
Neither a metric nor a mechanism for transporting a probe is assumed.
-/

namespace ClockCountermodels
open DimensionModels
noncomputable section

def inside (x : ℝ) : Prop := 0 ≤ x ∧ x < 1 / 2

structure State where
  x : ℝ
  N : ℝ
  range : inside x
  positive : 0 < N

structure Profile (F : ℝ → ℝ) : Prop where
  pos : ∀ x, inside x → 0 < F x
  anti : ∀ x y, inside x → inside y → x < y → F y < F x

def step (F : ℝ → ℝ) (s t : State) : Prop := F s.x / s.N = F t.x / t.N

def account (F : ℝ → ℝ) : Account State where
  step := step F
  energy _ := 1
  source s := 1 - s.x
  observer s := s.x
  memory s := s.N
  detected s t := step F s t ∧ s.N ≠ t.N
  tick s t := step F s t ∧ s.x < t.x

theorem operational {F : ℝ → ℝ} (p : Profile F) : Laws (account F) := by
  constructor
  · exact fun _ _ h => ⟨h.1, rfl, h.2⟩
  · exact fun _ => zero_lt_one
  · intro s
    exact ⟨sub_nonneg.mpr (by linarith [s.range.2]), s.range.1, sub_add_cancel _ _⟩
  · exact fun _ _ _ => rfl
  · intro s t tick
    refine ⟨tick.1, ?_⟩
    intro eq
    have h : F s.x / s.N = F t.x / t.N := tick.1
    rw [eq] at h
    exact (div_lt_div_of_pos_right (p.anti _ _ s.range t.range tick.2) t.positive).ne' h

theorem step_compose {F : ℝ → ℝ} {a b c : State} (h : step F a b) (k : step F b c) :
    step F a c := Eq.trans h k

def ratio (a b : State) := b.N / a.N

theorem clock_compose (a b c : State) : ratio a b * ratio b c = ratio a c := by
  have ha := a.positive
  have hb := b.positive
  unfold ratio
  field_simp

def scale (a : State) {k : ℝ} (hk : 0 < k) : State :=
  ⟨a.x, k * a.N, a.range, mul_pos hk a.positive⟩

theorem scale_invariant {k : ℝ} (hk : 0 < k) (F : ℝ → ℝ) (a b : State) :
    ratio (scale a hk) (scale b hk) = ratio a b ∧
    (step F (scale a hk) (scale b hk) ↔ step F a b) := by
  have ha := a.positive
  have hb := b.positive
  simp only [ratio, scale, step]
  constructor <;> field_simp

/-- Conditional redshift convention: a test packet retains N times its
local energy. This is a conversion between local readings, not an
assumption about the source's change in x. -/
def localEnergy (a b : State) (u : ℝ) := u / ratio a b

theorem redshift (a b c : State) (u : ℝ) {k : ℝ} (hk : 0 < k) :
    b.N * localEnergy a b u = a.N * u ∧
    localEnergy b c (localEnergy a b u) = localEnergy a c u ∧
    localEnergy (scale a hk) (scale b hk) u = localEnergy a b u := by
  have ha := a.positive
  have hb := b.positive
  unfold localEnergy
  refine ⟨?_, ?_, ?_⟩
  · unfold ratio
    field_simp
  · rw [div_div, clock_compose a b c]
  · rw [(scale_invariant hk id a b).1]

def direct (x : ℝ) := 1 - x
def root (x : ℝ) := Real.sqrt (1 - 2 * x)

theorem direct_profile : Profile direct := by
  constructor
  · intro x hx
    unfold direct
    linarith [hx.2]
  · intro x y _ _ h
    exact sub_lt_sub_left h _

theorem root_profile : Profile root := by
  constructor
  · intro x hx
    exact Real.sqrt_pos.mpr (by linarith [hx.2])
  · intro x y _ hy h
    exact Real.sqrt_lt_sqrt (by linarith [hy.2]) (by linarith)

theorem both_laws : Laws (account direct) ∧ Laws (account root) :=
  ⟨operational direct_profile, operational root_profile⟩

/-- The unconstrained analytic extensions agree in value and derivative
at the zero-energy end of the admitted interval. -/
theorem same_weak_limit :
    direct 0 = 1 ∧ root 0 = 1 ∧
    HasDerivAt direct (-1) 0 ∧ HasDerivAt root (-1) 0 := by
  refine ⟨by norm_num [direct], by norm_num [root], (hasDerivAt_id' 0).const_sub 1, ?_⟩
  have h := (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_sub 1).sqrt (by norm_num)
  norm_num at h
  exact h

theorem square_root {x : ℝ} (hx : inside x) : root x ^ 2 = 1 - 2 * x :=
  Real.sq_sqrt (by linarith [hx.2])

/-- Exact discrepancy on the entire shared interval. -/
theorem difference {x : ℝ} (hx : inside x) :
    direct x - root x = x ^ 2 / (direct x + root x) := by
  have pos := add_pos (direct_profile.pos x hx) (root_profile.pos x hx)
  apply (eq_div_iff pos.ne').mpr
  rw [mul_comm, ← sq_sub_sq, square_root hx]
  unfold direct
  ring

def affine (F : ℝ → ℝ) : Prop := ∃ a b : ℝ, ∀ x, inside x → F x = a + b * x

theorem affine_choices : affine direct ∧ affine (fun x => root x ^ 2) := by
  constructor
  · exact ⟨1, -1, fun x _ => by unfold direct; ring⟩
  · exact ⟨1, -2, fun x hx => by change root x ^ 2 = _; rw [square_root hx]; ring⟩

theorem other_choices_fail : ¬ affine (fun x => direct x ^ 2) ∧ ¬ affine root := by
  constructor
  · rintro ⟨a, b, h⟩
    have u := h 0 (by norm_num [inside])
    have v := h (1/8) (by norm_num [inside])
    have w := h (1/4) (by norm_num [inside])
    unfold direct at u v w
    linarith only [u, v, w]
  · rintro ⟨a, b, h⟩
    have u := h 0 (by norm_num [inside])
    have v := h (7/32) (by norm_num [inside])
    have w := h (3/8) (by norm_num [inside])
    have r : root (7/32) = 3/4 :=
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    have s : root (3/8) = 1/2 :=
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [same_weak_limit.2.1] at u
    rw [r] at v
    rw [s] at w
    linarith only [u, v, w]

/-- The same initial reading and energy transfer produce distinct terminal
ratios. Both are detected ticks and neither law accepts the other endpoint. -/
theorem distinct_ticks :
    let a : State := ⟨0, 1, by norm_num [inside], by norm_num⟩
    let b : State := ⟨3/8, 5/8, by norm_num [inside], by norm_num⟩
    let c : State := ⟨3/8, 1/2, by norm_num [inside], by norm_num⟩
    (account direct).tick a b ∧ (account root).tick a c ∧
    ¬ step direct a c ∧ ¬ step root a b ∧ ratio a b = 5/8 ∧ ratio a c = 1/2 := by
  intro a b c
  have s : root (3/8) = 1/2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num [a, b, c, account, step, ratio, direct, same_weak_limit.2.1, s]

end
end ClockCountermodels
