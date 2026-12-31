import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
Quadratic heights on additive groups. All inputs are internal to this side.
Applying this calculation to a given curve requires its point group, a free
integral basis modulo torsion, and the normalization of its real height.
The period, local multiplicities and torsion order require separate input.
-/

noncomputable section
namespace ArithmeticSide

variable {G : Type*} [AddCommGroup G] {h : G → ℝ}

/-- The extra composition law used on this side. -/
def Parallel (h : G → ℝ) : Prop :=
  ∀ x y, h (x + y) + h (x - y) = 2 * h x + 2 * h y

def cross (h : G → ℝ) (x y : G) : ℝ := (h (x + y) - h x - h y) / 2

def mixed (h : G → ℝ) (q x y : G) : ℝ :=
  h (q + x + y) - h (q + x) - h (q + y) + h q

theorem symmetry (h : G → ℝ) (x y : G) : cross h x y = cross h y x := by
  unfold cross
  rw [add_comm x y]
  ring

theorem at_origin (hz : h 0 = 0) (x : G) : cross h 0 x = 0 := by
  simp [cross, hz]

theorem midpoint (hp : Parallel h) (x y z : G) :
    cross h (x + y) z + cross h (x - y) z = 2 * cross h x z := by
  have p := hp (x + z) y
  rw [show x + z + y = x + y + z by abel,
      show x + z - y = x - y + z by abel] at p
  unfold cross
  linarith [hp x y]

theorem add_left (hz : h 0 = 0) (hp : Parallel h) (x y z : G) :
    cross h (x + y) z = cross h x z + cross h y z := by
  have a := midpoint hp x y z
  have b := midpoint hp y x z
  have c := midpoint hp 0 (x - y) z
  rw [add_comm y x] at b
  rw [zero_add, zero_sub, neg_sub, at_origin hz] at c
  linarith

theorem add_right (hz : h 0 = 0) (hp : Parallel h) (x y z : G) :
    cross h x (y + z) = cross h x y + cross h x z := by
  rw [symmetry, add_left hz hp, symmetry h y x, symmetry h z x]

theorem diagonal (hz : h 0 = 0) (hp : Parallel h) (x : G) : cross h x x = h x := by
  have p := hp x x
  rw [sub_self, hz] at p
  unfold cross
  linarith

theorem mixed_constant (hz : h 0 = 0) (hp : Parallel h) (q x y : G) :
    mixed h q x y = 2 * cross h x y := by
  have a := add_left hz hp q x y
  unfold mixed
  unfold cross at *
  linarith

/-- Precisely what the background-independence test recovers.
    An evenness assumption removes a possible additive term. -/
theorem parallel_iff (hz : h 0 = 0) (he : ∀ x, h (-x) = h x) :
    Parallel h ↔ ∀ q x y, mixed h q x y = mixed h 0 x y := by
  constructor
  · intro hp q x y
    rw [mixed_constant hz hp, mixed_constant hz hp]
  · intro test x y
    have d := test x y (-y)
    unfold mixed at d
    rw [add_neg_cancel_right, zero_add, zero_add, add_neg_cancel, hz, he] at d
    rw [sub_eq_add_neg]
    linarith

theorem integer_left (hz : h 0 = 0) (hp : Parallel h) (x y : G) (m : ℤ) :
    cross h (m • x) y = (m : ℝ) * cross h x y := by
  let f : G →+ ℝ := ⟨⟨fun z => cross h z y, at_origin hz y⟩, fun u v => add_left hz hp u v y⟩
  have a := map_zsmul f m x
  rw [zsmul_eq_mul] at a
  exact a

theorem integer_right (hz : h 0 = 0) (hp : Parallel h) (x y : G) (n : ℤ) :
    cross h x (n • y) = (n : ℝ) * cross h x y := by
  rw [symmetry, integer_left hz hp, symmetry h y x]

/-- The two-generator form is derived, including negative multiples. -/
theorem quadratic (hz : h 0 = 0) (hp : Parallel h) (P Q : G) (m n : ℤ) :
    h (m • P + n • Q) = h P * (m : ℝ)^2 + 2 * cross h P Q * m * n + h Q * (n : ℝ)^2 := by
  rw [← diagonal hz hp (m • P + n • Q), add_left hz hp,
      add_right hz hp, add_right hz hp]
  simp only [integer_left hz hp, integer_right hz hp, diagonal hz hp, symmetry h Q P]
  ring

def gram (h : G → ℝ) (P Q : G) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cross h P P, cross h P Q; cross h Q P, cross h Q Q]

theorem regulator (hz : h 0 = 0) (hp : Parallel h) (P Q : G) :
    (gram h P Q).det = h P * h Q - (h P + h Q - h (P - Q))^2 / 4 := by
  have p := hp P Q
  simp [gram, Matrix.det_fin_two,
    diagonal hz hp, symmetry h Q P]
  unfold cross
  rw [show h (P + Q) = 2 * h P + 2 * h Q - h (P - Q) by linarith]
  ring

/-- Only the factor computable without the Tate--Shafarevich group.
    The two points must be a full basis to interpret this determinant
    as the regulator of the whole free part. -/
def knownFactor (h : G → ℝ) (P Q : G) (period : ℝ) (localProduct torsion : ℕ) :=
  period * (gram h P Q).det * localProduct / (torsion : ℝ)^2

theorem unit_factors (hz : h 0 = 0) (hp : Parallel h) (P Q : G) (period : ℝ) :
    knownFactor h P Q period 1 1 =
      period * (h P * h Q - (h P + h Q - h (P - Q))^2 / 4) := by
  simp [knownFactor, regulator hz hp]

/-- The extra law leaves the height scale open. -/
theorem rescale (hz : h 0 = 0) (hp : Parallel h) (P Q : G) (t : ℝ) :
    (fun z => t * h z) 0 = 0 ∧ Parallel (fun z => t * h z) ∧
    (gram (fun z => t * h z) P Q).det = t^2 * (gram h P Q).det := by
  have zero : t * h 0 = 0 := by simp [hz]
  have plan : Parallel (fun z => t * h z) := by
    intro x y
    rw [← mul_add, hp]
    ring
  refine ⟨zero, plan, ?_⟩
  rw [regulator (h := fun z => t * h z) zero plan, regulator hz hp]
  ring

theorem from_interaction (hz : h 0 = 0) (he : ∀ x, h (-x) = h x)
    (test : ∀ q x y, mixed h q x y = mixed h 0 x y) (P Q : G) (period : ℝ) :
    (∀ m n : ℤ, h (m • P + n • Q) =
       h P * (m : ℝ)^2 + mixed h 0 P Q * m * n + h Q * (n : ℝ)^2) ∧
    knownFactor h P Q period 1 1 =
       period * (h P * h Q - (h P + h Q - h (P - Q))^2 / 4) := by
  have hp := (parallel_iff hz he).mpr test
  refine ⟨?_, unit_factors hz hp P Q period⟩
  intro m n
  rw [mixed_constant hz hp, quadratic hz hp]

/-- Positivity away from zero and a stationary mixed interaction still
    allow a linear term. The integer example has no assigned curve. -/
theorem linear_term :
    ∃ f : ℤ → ℝ, f 0 = 0 ∧ (∀ n, n ≠ 0 → 0 < f n) ∧
      (∀ q x y, mixed f q x y = mixed f 0 x y) ∧ ¬ Parallel f := by
  let f : ℤ → ℝ := fun n => (n : ℝ)^2 + (n : ℝ) / 2
  refine ⟨f, by norm_num [f], ?_, ?_, ?_⟩
  · intro n hn
    dsimp [f]
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · have h₁ : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      nlinarith
    · have h₁ : (0 : ℝ) < n := by exact_mod_cast hpos
      nlinarith
  · intro q x y
    simp [mixed, f]
    ring
  · intro hp
    have := hp 0 1
    norm_num [f] at this

end ArithmeticSide
