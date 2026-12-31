import Modelos
import ExchangeRefinement
import Mathlib.Tactic.FieldSimp

/-! Operational countermodels, composition, and the share received by a fresh block.
A capacity is an additive nonnegative weight, not an upper bound on energy. -/
noncomputable section
namespace Selection
open Set Refinement DimensionModels

def mix (a x q : ℝ) : ℝ := a*x + (1-a)*q

theorem composition (a b x q : ℝ) :
    mix b (mix a x q) q = mix (a*b) x q := by unfold mix; ring

theorem fixed_iff (a x q : ℝ) :
    mix a x q = x ↔ a=1 ∨ x=q := by
  have e : mix a x q - x = (a-1)*(x-q) := by unfold mix; ring
  rw [← sub_eq_zero, e, mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem changed_and_stable {a x q : ℝ}
    (move : mix a x q ≠ x) (stable : mix a (mix a x q) q = mix a x q) :
    a = 0 := by
  have na : a ≠ 1 := fun e => move ((fixed_iff _ _ _).mpr (.inl e))
  have nx : x ≠ q := fun e => move ((fixed_iff _ _ _).mpr (.inr e))
  have eq := ((fixed_iff _ _ _).mp stable).resolve_left na
  have prod : a*(x-q)=0 := by unfold mix at eq; linarith
  exact (mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr nx)

variable {B C : ℝ} {f : ℝ → ℝ → ℝ}

theorem mixture (hb : 0 < B) (hc : 0 < C) (h : Rule B C f)
    {x c : ℝ} (hx : x ∈ Icc 0 B) (hw : c ∈ Icc 0 C) :
    f x c = mix (f B 0 / B) x (B*c/C) := by
  rw [(coefficient hb hc h).2 _ hx _ hw]
  unfold mix
  ring

/-- Only one changed, stable block is needed, provided the same rule applies. -/
theorem stable_all (hb : 0 < B) (hc : 0 < C) (h : Rule B C f)
    {x c : ℝ} (hx : x ∈ Icc 0 B) (hw : c ∈ Icc 0 C)
    (hy : f x c ∈ Icc 0 B) (move : f x c ≠ x) (stable : f (f x c) c = f x c) :
    ∀ z ∈ Icc 0 B, ∀ d ∈ Icc 0 C, f z d = B*d/C := by
  have e := mixture hb hc h hx hw
  rw [mixture hb hc h hy hw,e] at stable
  rw [e] at move
  have ha := changed_and_stable move stable
  intro z hz d hd
  rw [mixture hb hc h hz hd,ha]
  simp [mix]

/-- A zero-initial-energy receiver of weight c inside a fresh region of weight D.
The region receives Q. No global retention coefficient must be supplied. -/
theorem fresh (hb : 0 < B) (hc : 0 < C) (h : Rule B C f)
    {D c Q : ℝ} (hd : 0 < D) (hD : D ≤ C) (hw : c ∈ Icc 0 D)
    (budget : f 0 D = Q) : f 0 c = Q*c/D := by
  have ax := (axes hb.le hc.le h).2
  have e : C * f 0 c = c * f 0 C :=
    proportional ax (show c ∈ Icc 0 C from ⟨hw.1,hw.2.trans hD⟩)
  have e' : C * f 0 D = D * f 0 C :=
    proportional ax (show D ∈ Icc 0 C from ⟨hd.le,hD⟩)
  rw [budget] at e'
  apply (eq_div_iff hd.ne').mpr
  apply mul_left_cancel₀ hc.ne'
  linear_combination D * e - c * e'

/-- Outside equilibrium one measured block identifies the coefficient. -/
theorem calibrate {a x y q : ℝ} (hz : x ≠ q) (e : y = mix a x q) :
    a = (y-q)/(x-q) := by
  rw [eq_div_iff (sub_ne_zero.mpr hz),e]
  unfold mix
  ring

/-- A literal implementation of the three operational conditions from Modelos. -/
def observation (y : ℝ) : Account Bool where
  step i j := i = false ∧ j = true
  detected i j := i = false ∧ j = true
  tick i j := i = false ∧ j = true
  energy _ := 1
  source i := if i then y else 1
  observer i := if i then 1-y else 0
  memory i := if i then 1 else 0

theorem legal {y : ℝ} (hy : y ∈ Icc 0 1) : Laws (observation y) := by
  constructor
  · rintro _ _ ⟨rfl,rfl⟩
    simp [observation]
  · intro; norm_num [observation]
  · intro i
    cases i
    · norm_num [observation]
    · simp [observation,hy.1,sub_nonneg.mpr hy.2]
  · intro i j _; rfl
  · exact fun _ _ h => h

theorem family {a : ℝ} (ha : a ∈ Icc 0 1) :
    Rule 1 1 (fun x c => mix a x c) ∧ Laws (observation (mix a 1 (1/2))) := by
  constructor
  · apply sufficient (a:=a) (by norm_num) (by norm_num)
    exact ⟨ha,fun x _ c _ => by simp [mix]⟩
  · apply legal
    unfold mix
    constructor <;> linarith [ha.1,ha.2]

theorem two_models :
    Rule 1 1 (fun x c => mix 0 x c) ∧
    Rule 1 1 (fun x c => mix (1/2) x c) ∧
    Laws (observation (1/2)) ∧ Laws (observation (3/4)) ∧
    mix 0 1 (1/2) = 1/2 ∧ mix (1/2) 1 (1/2) = 3/4 ∧
    (observation (1/2)).memory true = (observation (3/4)).memory true ∧
    (observation (1/2)).source true ≠ (observation (3/4)).source true := by
  refine ⟨(family (a:=0) (by constructor <;> norm_num)).1,
    (family (a:=1/2) (by constructor <;> norm_num)).1,
    legal (by constructor <;> norm_num), legal (by constructor <;> norm_num), ?_⟩
  norm_num [mix,observation]

end Selection
